import TelMoves

/-!
# A verified splitting and cancellation test

At each row of each template, either retain the entire sum over cuts or
peel off the first or last cut.  Moves normalize the resulting expressions.
Coefficients on identical expressions are added modulo the odd girth.
All three choices, and every move, preserve the formal value; an inaccurate
script therefore cannot give a false positive.
-/

open Finset
namespace Shortest.Tel
open Tile

abbrev Arm := ℕ × Word × Word × Word × Word
abbrev Single := ℕ × Word × Word
abbrev Raw := ℕ × Tile
abbrev Piece := ℕ × Bool × Tile
abbrev Script := Option Bool × List Move × List Move

variable {g : ℕ} {D : Wedge → ZMod g}

def rawVal (D : Wedge → ZMod g) (N : ℕ) (p : Raw) :=
  (p.1 : ZMod g) * val D (N+1) p.2

def pieceVal (D : Wedge → ZMod g) (N : ℕ) (p : Piece) :=
  (p.1 : ZMod g) * val D (if p.2.1 then N+1 else N) p.2.2

def issue (p : Raw) (s : Script) : List Piece :=
  match p, s with
  | (w,t), (none,u,_) => [(w,true,applyMoves u t)]
  | (w,one x a), (some _,u,_) => [(w,true,applyMoves u (one x a))]
  | (w,two x a y b), (some true,u,v) =>
    [(w,false,applyMoves u (two x (x++a) y b)), (w,true,applyMoves v (one y (b++a)))]
  | (w,two x a y b), (some false,u,v) =>
    [(w,false,applyMoves u (two x a y (y++b))), (w,true,applyMoves v (one x (a++b)))]

def run : List Raw → List Script → List Piece
  | [], _ => []
  | p::ps, [] => (p.1,true,p.2) :: run ps []
  | p::ps, s::ss => issue p s ++ run ps ss

theorem issue_sound (H : Inv D) (N : ℕ) (p : Raw) (s : Script) :
    ((issue p s).map (pieceVal D N)).sum = rawVal D N p := by
  rcases s with ⟨_|_|u,u',v⟩
  all_goals rcases p with ⟨w,⟨x,a⟩ | ⟨x,a,y,b⟩⟩
  all_goals simp only [issue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    pieceVal,rawVal,ite_true,Bool.false_eq_true,ite_false,moves_val H,add_zero]
  all_goals first
    | rw [← mul_add,← split_left H]
    | rw [← mul_add,← split_right]

theorem run_sound (H : Inv D) (N : ℕ) (ps : List Raw) (ss : List Script) :
    ((run ps ss).map (pieceVal D N)).sum = (ps.map (rawVal D N)).sum := by
  induction ps generalizing ss with
  | nil => simp [run]
  | cons p ps ih =>
    cases ss with
    | nil =>
      simp only [run,List.map_cons,List.sum_cons,ih]
      rfl
    | cons s ss =>
      rw [run,List.map_append,List.sum_append,ih,issue_sound H]
      simp only [List.map_cons,List.sum_cons]

def zero (g : ℕ) : ℕ → List Piece → Bool
  | 0, xs => xs.isEmpty
  | _+1, [] => true
  | n+1, p::ps =>
    let yes := ps.filter (fun q => decide (q.2 = p.2))
    let no := ps.filter (fun q => decide (¬q.2 = p.2))
    ((p.1+(yes.map Prod.fst).sum) % g == 0) && zero g n no

private theorem const_sum (D : Wedge → ZMod g) (N : ℕ) (p : Piece) (l : List Piece)
    (hp : ∀ q ∈ l, q.2 = p.2) : (l.map (pieceVal D N)).sum =
    ((l.map Prod.fst).sum : ℕ) * val D (if p.2.1 then N+1 else N) p.2.2 := by
  induction l with
  | nil => simp
  | cons q l ih =>
    have eq := hp q (by simp)
    have hh : ∀ r ∈ l, r.2 = p.2 := fun r h => hp r (List.mem_cons_of_mem _ h)
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih hh]
    simp only [pieceVal,eq,Nat.cast_add,add_mul]

theorem zero_sound {fuel : ℕ} {ps : List Piece} (D : Wedge → ZMod g) (N : ℕ)
    (h : zero g fuel ps = true) : (ps.map (pieceVal D N)).sum = 0 := by
  induction fuel generalizing ps with
  | zero =>
    cases ps with
    | nil => rfl
    | cons => contradiction
  | succ n ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      let yes := ps.filter (fun q => decide (q.2 = p.2))
      let no := ps.filter (fun q => decide (¬q.2 = p.2))
      have hy : ∀ q ∈ yes, q.2 = p.2 :=
        fun q hq => of_decide_eq_true (List.mem_filter.mp hq).2
      have h' : (p.1+(yes.map Prod.fst).sum) % g = 0 ∧ zero g n no = true :=
        ⟨eq_of_beq (Bool.and_eq_true _ _ |>.mp h).1,(Bool.and_eq_true _ _ |>.mp h).2⟩
      have eq : (yes.map (pieceVal D N)).sum + (no.map (pieceVal D N)).sum =
          (ps.map (pieceVal D N)).sum :=
        List.sum_map_filter_add_sum_map_filter_not (fun q : Piece => q.2=p.2) _ ps
      rw [List.map_cons,List.sum_cons,← eq,ih h'.2,add_zero,const_sum D N p yes hy]
      rw [pieceVal,← add_mul,← Nat.cast_add,← ZMod.natCast_mod,h'.1,Nat.cast_zero,zero_mul]

theorem certify (H : Inv D) (N fuel : ℕ) (ps : List Raw) (ss : List Script)
    (h : zero g fuel (run ps ss) = true) : (ps.map (rawVal D N)).sum = 0 := by
  rw [← run_sound H N ps ss]
  exact zero_sound D N h


def twoRows (g : ℕ) (p : Arm) : List Raw :=
  let (w,x,a,y,b) := p
  (List.range g).map fun j =>
    (w,two (proj g j x) (proj g j a) (proj g j y) (proj g j b))

def oneRows (g : ℕ) (p : Single) : List Raw :=
  let (w,x,a) := p
  (List.range g).map fun j => (w,one (proj g j x) (proj g j a))

def deck (g : ℕ) (A : List Arm) (B : List Single) : List Raw :=
  A.flatMap (twoRows g) ++ B.flatMap (oneRows g)

private theorem twoRows_eq (D : Wedge → ZMod g) (N : ℕ) (w : ℕ) (x a y b : Word) :
    ((twoRows g (w,x,a,y,b)).map (rawVal D N)).sum =
      w * ∑ m ∈ range (N+1+1), score D (word x a y b m (N+1-m)) := by
  simp only [twoRows,rawVal,val,List.map_map,Function.comp_def]
  rw [List.sum_map_mul_left,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,sum_comm]
  simp only [score,word,proj,List.map_append,rep_map]

private theorem oneRows_eq (D : Wedge → ZMod g) (N : ℕ) (w : ℕ) (x a : Word) :
    ((oneRows g (w,x,a)).map (rawVal D N)).sum =
      w * score D (rep x (N+1) ++ a) := by
  simp only [oneRows,rawVal,val,List.map_map,Function.comp_def]
  rw [List.sum_map_mul_left,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  simp only [score,proj,List.map_append,rep_map]

theorem tally (D : Wedge → ZMod g) (N : ℕ) (A : List Arm) (B : List Single)
    (v : ZMod g)
    (ha : ∀ w x a y b, (w,x,a,y,b) ∈ A → ∀ m t, m+t=N+1 → score D (word x a y b m t) = v)
    (hb : ∀ w x a, (w,x,a) ∈ B → score D (rep x (N+1) ++ a) = v) :
    ((deck g A B).map (rawVal D N)).sum =
      (((A.map Prod.fst).sum : ℕ) : ZMod g) * ((N+1+1) • v) +
       (((B.map Prod.fst).sum : ℕ) : ZMod g) * v := by
  rw [deck,List.map_append,List.sum_append]
  congr 1
  · clear hb
    induction A with
    | nil => simp
    | cons p A ih =>
      rcases p with ⟨w,x,a,y,b⟩
      have h := ih (fun w x a y b h => ha w x a y b (List.mem_cons_of_mem _ h))
      rw [List.flatMap_cons,List.map_append,List.sum_append,h,twoRows_eq]
      have eq : (∑ m ∈ range (N+1+1), score D (word x a y b m (N+1-m))) =
          (N+1+1) • v := by
        rw [← card_range (N+1+1),← sum_const]
        apply sum_congr (by rw [card_range])
        intro m hm
        rw [mem_range] at hm
        exact ha w x a y b (by simp) _ _ (by omega)
      rw [eq,List.map_cons,List.sum_cons,Nat.cast_add,add_mul]
  · clear ha
    induction B with
    | nil => simp
    | cons p B ih =>
      rcases p with ⟨w,x,a⟩
      have h := ih (fun w x a h => hb w x a (List.mem_cons_of_mem _ h))
      rw [List.flatMap_cons,List.map_append,List.sum_append,h,oneRows_eq,
        hb w x a (by simp),List.map_cons,List.sum_cons,Nat.cast_add,add_mul]

#print axioms tally

#print axioms certify
end Shortest.Tel

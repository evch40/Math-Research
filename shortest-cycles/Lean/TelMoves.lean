import TelBase

/-!
# Sliding a seam in a cyclic word

The period count is unrestricted. A two-period tile is the *sum* over
all possible cuts, so exchanging the periods requires reversing the index
in that finite sum.
-/

open Finset
namespace Shortest.Tel

inductive Tile
  | one (x a : Wedge)
  | two (x a y b : Wedge)
  deriving DecidableEq

open Tile
variable {g : ℕ} {D : Wedge → ZMod g}

def val (D : Wedge → ZMod g) (N : ℕ) : Tile → ZMod g
  | one x a => D (rep x N ++ a)
  | two x a y b => ∑ m ∈ range (N+1), D (word x a y b m (N-m))

theorem rep_snoc {α : Type*} (x : List α) (m : ℕ) :
    rep x (m+1) = rep x m ++ x := by
  induction m with
  | zero => simp [rep]
  | succ m ih =>
    calc
      _ = x ++ rep x (m+1) := rfl
      _ = x ++ (rep x m ++ x) := by rw [ih]
      _ = _ := by rw [← List.append_assoc]; rfl

theorem rep_rev {α : Type*} (x : List α) (m : ℕ) :
    (rep x m).reverse = rep x.reverse m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [rep_snoc,List.reverse_append,ih]; rfl

theorem rep_map {α β : Type*} (f : α → β) (x : List α) (m : ℕ) :
    (rep x m).map f = rep (x.map f) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [rep,List.map_append,ih]

private theorem rep_move {α : Type*} (c : α) (t a : List α) (m : ℕ) :
    rep (c::t) m ++ (c::a) = c :: (rep (t++[c]) m ++ a) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [rep,List.append_assoc,ih,List.cons_append,List.nil_append]

inductive Move
  | endSwap
  | reflect
  | exchange
  | slide

def step : Move → Tile → Tile
  | .endSwap, one x a => one (x.map swap) (a.map swap)
  | .endSwap, two x a y b => two (x.map swap) (a.map swap) (y.map swap) (b.map swap)
  | .reflect, one x a => one x.reverse a.reverse
  | .reflect, two x a y b => two x.reverse b.reverse y.reverse a.reverse
  | .exchange, one x a => one x a
  | .exchange, two x a y b => two y b x a
  | .slide, one (c::x) (d::a) =>
    if c=d then one (x++[c]) (a++[d]) else one (c::x) (d::a)
  | .slide, two (c::x) (d::a) y b =>
    if c=d then two (x++[c]) a y (b++[d]) else two (c::x) (d::a) y b
  | .slide, t => t

theorem step_val (H : Inv D) (N : ℕ) (t : Tile) (s : Move) :
    val D N t = val D N (step s t) := by
  cases s with
  | endSwap =>
    cases t with
    | one x a =>
      simp only [val,step]
      rw [← H.flip (rep x N ++ a),List.map_append,rep_map]
    | two x a y b =>
      simp only [step,val]
      apply sum_congr rfl
      intro m _
      rw [← H.flip (word x a y b m (N-m))]
      simp only [word,List.map_append,rep_map]
  | reflect =>
    cases t with
    | one x a =>
      simp only [val,step]
      rw [← H.rev (rep x N ++ a),List.reverse_append,rep_rev,H.rot]
    | two x a y b =>
      simp only [step,val]
      apply sum_congr rfl
      intro m _
      rw [← H.rev (word x a y b m (N-m))]
      simp only [word,List.reverse_append,rep_rev]
      simp only [List.append_assoc]
      rw [H.rot (rep x.reverse m)]
      simp only [List.append_assoc]
  | exchange =>
    cases t with
    | one x a => rfl
    | two x a y b =>
      simp only [step,val]
      refine sum_bij' (fun m _ => N-m) (fun m _ => N-m) ?_ ?_ ?_ ?_ ?_
      · intro m _; rw [mem_range]; omega
      · intro m _; rw [mem_range]; omega
      · intro m hm; rw [mem_range] at hm; omega
      · intro m hm; rw [mem_range] at hm; omega
      intro m hm
      rw [mem_range] at hm
      rw [show N-(N-m)=m by omega]
      simpa only [List.append_assoc,word] using
        H.rot (rep x m ++ a) (rep y (N-m) ++ b)
  | slide =>
    cases t with
    | one x a =>
      cases x with
      | nil => rfl
      | cons c x =>
        cases a with
        | nil => rfl
        | cons d a =>
          by_cases e : c=d
          · subst d
            simp only [step,ite_eq_left,val,rep_move]
            simpa only [List.singleton_append,List.append_assoc] using
              H.rot [c] (rep (x++[c]) N ++ a)
          · simp only [step,ite_eq_right e]
    | two x a y b =>
      cases x with
      | nil => rfl
      | cons c x =>
        cases a with
        | nil => rfl
        | cons d a =>
          by_cases e : c=d
          · subst d
            simp only [step,ite_eq_left,val]
            apply sum_congr rfl
            intro m _
            simp only [word,rep_move,List.cons_append]
            simpa only [List.singleton_append,List.append_assoc] using
              H.rot [c] (rep (x++[c]) m ++ a ++ rep y (N-m) ++ b)
          · simp only [step,ite_eq_right e]

def applyMoves : List Move → Tile → Tile
  | [], t => t
  | s::ss, t => applyMoves ss (step s t)

theorem moves_val (H : Inv D) (N : ℕ) (ss : List Move) (t : Tile) :
    val D N (applyMoves ss t) = val D N t := by
  induction ss generalizing t with
  | nil => rfl
  | cons s ss ih => rw [applyMoves,ih,← step_val H]

theorem split_left (H : Inv D) (N : ℕ) (x a y b : Wedge) :
    val D (N+1) (two x a y b) =
      val D N (two x (x++a) y b) + val D (N+1) (one y (b++a)) := by
  simp only [val]
  rw [sum_range_succ']
  congr 1
  · refine sum_congr rfl ?_
    intro m _
    rw [Nat.succ_sub_succ_eq_sub]
    simp only [word,rep_snoc,List.append_assoc]
  · simpa only [word,rep,Nat.sub_zero,List.nil_append,List.append_assoc] using
      H.rot a (rep y (N+1) ++ b)

theorem split_right (D : Wedge → ZMod g) (N : ℕ) (x a y b : Wedge) :
    val D (N+1) (two x a y b) =
      val D N (two x a y (y++b)) + val D (N+1) (one x (a++b)) := by
  simp only [val]
  rw [sum_range_succ]
  congr 1
  · refine sum_congr rfl ?_
    intro m hm
    rw [mem_range] at hm
    rw [show N+1-m=N-m+1 by omega]
    simp only [word,rep_snoc,List.append_assoc]
  · simp only [word,Nat.sub_self,rep,List.append_nil,List.append_assoc]

#print axioms moves_val
#print axioms split_left
#print axioms split_right
end Shortest.Tel

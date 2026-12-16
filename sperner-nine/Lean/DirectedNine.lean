import Std

/-!
The alternating directed nine-cycle. Earlier codewords must point to
later ones in at least one position; the reverse is not required.

No SAT certificate is assumed. The only finite data are the concrete
ordered lists below. The large code is built by list concatenation,
not by inspecting the trillions of ordered pairs.
-/

namespace DirectedNine

abbrev Word := List Nat

def edge (a b : Nat) : Bool :=
  (a == 0 && (b == 1 || b == 8)) ||
  (a == 1 && b == 2) ||
  (a == 3 && (b == 2 || b == 4)) ||
  (a == 5 && (b == 4 || b == 6)) ||
  (a == 7 && (b == 6 || b == 8))

def hit : Word → Word → Bool
  | a::x, b::y => edge a b || hit x y
  | _, _ => false

def Hits (x y : Word) : Prop := hit x y = true
def Valid (d : Nat) (x : Word) : Prop := x.length = d ∧ ∀ a ∈ x, a < 9
def Code (d : Nat) (L : List Word) : Prop :=
  (∀ w ∈ L, Valid d w) ∧ L.Pairwise Hits

def prod (W V : List Word) : List Word :=
  W.flatMap fun w => V.map fun v => w ++ v

variable {a b u v : Word} {j k : Nat} {W V : List Word}

theorem Hits.left (h : Hits a b) (u v : Word) : Hits (a ++ u) (b ++ v) := by
  induction a generalizing b with
  | nil => simp [Hits, hit] at h
  | cons x a ih =>
    cases b with
    | nil => simp [Hits, hit] at h
    | cons y b =>
      simp only [Hits, hit, Bool.or_eq_true] at h
      simp only [List.cons_append, Hits, hit, Bool.or_eq_true]
      exact h.imp_right fun h' => ih h'

theorem Hits.right (h : Hits a b) (huv : u.length = v.length) :
    Hits (u ++ a) (v ++ b) := by
  induction u generalizing v with
  | nil =>
    have hv : v = [] := List.length_eq_zero_iff.mp huv.symm
    simpa [hv] using h
  | cons x u ih =>
    cases v with
    | nil => simp at huv
    | cons y v =>
      have h' : u.length = v.length := by simpa using huv
      simp only [List.cons_append, Hits, hit, Bool.or_eq_true]
      exact Or.inr (ih h')

theorem Valid.append (hu : Valid j u) (hv : Valid k v) : Valid (j+k) (u ++ v) :=
  ⟨by rw [List.length_append, hu.1, hv.1],
   List.forall_mem_append.mpr ⟨hu.2, hv.2⟩⟩

theorem Code.tail (h : Code j (a::W)) : Code j W :=
  ⟨fun w hw => h.1 w (List.mem_cons_of_mem _ hw), (List.pairwise_cons.mp h.2).2⟩

theorem Code.head (h : Code j (a::W)) : Valid j a := h.1 a (by simp)

theorem Code.hits (h : Code j (a::W)) : ∀ w ∈ W, Hits a w :=
  (List.pairwise_cons.mp h.2).1

theorem one (ha : Valid j a) : Code j [a] :=
  ⟨by simpa using ha, List.pairwise_singleton _ _⟩

theorem Code.cons (h : Code j W) (ha : Valid j a) (hh : ∀ x ∈ W, Hits a x) :
    Code j (a::W) :=
  ⟨by simp only [List.forall_mem_cons]; exact ⟨ha, h.1⟩, List.pairwise_cons.mpr ⟨hh,h.2⟩⟩

theorem Code.append (h : Code j W) (g : Code j V)
    (hh : ∀ x ∈ W, ∀ y ∈ V, Hits x y) : Code j (W ++ V) :=
  ⟨List.forall_mem_append.mpr ⟨h.1, g.1⟩, List.pairwise_append.mpr ⟨h.2, g.2, hh⟩⟩

theorem cases_prod {w : Word} (hw : w ∈ prod W V) :
    ∃ u ∈ W, ∃ v ∈ V, w = u ++ v := by
  obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  exact ⟨u,hu,v,hv,rfl⟩

theorem prod_code {d e : Nat} {W V : List Word} (hW : Code d W) (hV : Code e V) :
    Code (d+e) (prod W V) := by
  induction W with
  | nil => simp [prod, Code]
  | cons w W ih =>
    change Code (d+e) (V.map (fun v => w ++ v) ++ prod W V)
    apply Code.append _ (ih hW.tail)
    · intro x hx y hy
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      obtain ⟨p,hp,q,_,rfl⟩ := cases_prod hy
      exact (hW.hits p hp).left _ _
    · constructor
      · intro x hx
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
        exact hW.head.append (hV.1 v hv)
      · apply List.pairwise_map.mpr
        exact hV.2.imp (fun hh => Hits.right hh rfl)

theorem prod_length (W V : List Word) : (prod W V).length = W.length * V.length := by
  induction W with
  | nil => simp [prod]
  | cons w W ih =>
    change (V.map (fun v => w ++ v) ++ prod W V).length = _
    rw [List.length_append, List.length_map, ih, List.length_cons, Nat.add_mul, Nat.one_mul,
        Nat.add_comm]

theorem code_prefix (hu : Valid j u) (h : Code k W) :
    Code (j+k) (W.map (fun v => u ++ v)) := by
  simpa [prod] using prod_code (one hu) h

/- A lexicographic array of directed edges. -/
def box : Word → List Word
  | [] => [[]]
  | a::u => (box u).map (a :: ·) ++ (box u).map ((a+1) :: ·)

theorem put (hu : Code k W) {x : Nat} (hx : x < 9) :
    Code (k+1) (W.map (x :: ·)) := by
  rw [Nat.add_comm]
  exact code_prefix (u := [x]) ⟨rfl,by simpa using hx⟩ hu

theorem box_code (u : Word)
    (hu : ∀ x ∈ u, x+1 < 9 ∧ edge x (x+1) = true) :
    Code u.length (box u) := by
  induction u with
  | nil => exact one (a := []) ⟨rfl, by simp⟩
  | cons a u ih =>
    obtain ⟨ha,h⟩ := List.forall_mem_cons.mp hu
    rw [List.length_cons, box]
    apply Code.append (put (ih h) (Nat.lt_of_succ_lt ha.1)) (put (ih h) ha.1)
    intro x hx y hy
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hy
    simp [Hits, hit, ha.2]

theorem box_length (u : Word) : (box u).length = 2^u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [box, List.length_append, List.length_map, List.length_map,
        List.length_cons, Nat.pow_succ, Nat.mul_two, ih]

theorem box_split (u : Word) : box u = u :: (box u).tail := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [box, ih]; rfl

theorem box_tail (u : Word) :
    (∀ x ∈ u, x+1 < 9 ∧ edge x (x+1) = true) →
    Code u.length (box u).tail ∧ (box u).tail.length + 1 = 2^u.length ∧
    ∀ x ∈ (box u).tail, Hits u x := by
  intro hu
  have h := box_code u hu
  have m := box_length u
  rw [box_split u] at h m
  exact ⟨h.tail,m,h.hits⟩

def h : Word := [7,7,7,7,7,3,7,7,7,7,5]
def r : Word := [7,7,7,7,7,5]
def s : Word := [7,7,7,7]
def t : Word := [7]
def l : Word := [7,7,7,7,7,1,7,7,7,7,5]

def middle : List Word :=
  [
  [7,7,7,7,7,5,8,7,7,7,7],
  [7,7,7,7,7,5,7,8,7,7,7],
  [7,7,7,7,7,5,1,5,6,7,7],
  [7,7,7,7,7,5,3,5,3,8,7],
  [7,7,7,7,7,5,1,5,3,3,6],
  [7,7,7,7,7,5,8,6,7,7,7],
  [7,7,7,7,7,5,2,3,8,5,7],
  [7,7,7,7,7,5,7,4,8,7,7],
  [7,7,7,7,7,5,2,3,1,6,7],
  [7,7,7,7,7,5,7,4,3,8,7],
  [7,7,7,7,7,5,7,1,2,6,7],
  [7,7,7,7,7,5,2,5,3,1,6],
  [7,7,7,7,7,5,7,6,5,3,8],
  [7,7,7,7,7,5,5,3,4,1,6],
  [7,7,7,7,7,5,5,3,1,2,6],
  [7,7,7,7,7,5,8,4,6,7,7],
  [7,7,7,7,7,5,6,4,3,8,7],
  [7,7,7,7,7,5,6,1,2,6,7],
  [7,7,7,7,7,5,1,2,4,6,7],
  [7,7,7,7,7,5,8,4,5,3,6],
  [7,7,7,7,7,5,6,3,4,3,8],
  [7,7,7,7,7,5,1,2,4,3,6],
  [7,7,7,7,7,5,6,5,3,2,8],
  [7,7,7,7,7,5,3,4,1,4,6],
  [7,7,7,7,7,5,3,1,2,2,6],
  [7,7,7,7,7,5,2,2,4,8,7],
  [7,7,7,7,7,5,2,4,6,5,8],
  [7,7,7,7,7,5,4,6,3,4,8],
  [7,7,7,7,7,5,4,1,4,4,6],
  [7,7,7,7,7,5,1,2,2,4,6],
  [7,7,7,7,7,5,2,2,4,6,8],
  [8,5,5,5,5,5,7,7,7,7,3],
  [3,6,5,5,5,5,7,7,7,7,1],
  [5,3,6,5,5,5,7,7,7,7,1],
  [3,5,5,6,5,5,7,7,7,7,1],
  [5,3,5,5,6,5,7,7,7,7,1],
  [7,5,3,5,3,4,7,7,7,7,1],
  [4,6,5,5,5,5,7,7,7,7,1],
  [6,3,6,5,5,5,7,7,7,7,1],
  [3,4,6,5,5,5,7,7,7,7,1],
  [4,7,5,6,5,7,7,7,7,7,1],
  [3,6,3,6,5,5,7,7,7,7,1],
  [1,3,4,6,5,5,7,7,7,7,1],
  [6,3,3,5,6,5,7,7,7,7,1],
  [3,4,5,3,6,5,7,7,7,7,1],
  [3,3,4,5,6,5,7,7,7,7,1],
  [3,5,3,4,6,5,7,7,7,7,1],
  [8,7,5,5,5,6,7,7,7,7,3],
  [5,6,3,5,3,4,7,7,7,7,1],
  [5,1,4,5,5,4,7,7,7,7,3],
  [1,7,5,6,5,6,7,7,7,7,3],
  [5,1,3,5,4,4,7,7,7,7,3],
  [4,4,6,5,5,5,7,7,7,7,1],
  [2,6,5,6,5,7,7,7,7,7,1],
  [2,3,4,6,5,7,7,7,7,7,1],
  [3,2,4,6,5,5,7,7,7,7,1],
  [4,4,3,5,6,5,7,7,7,7,1],
  [4,3,4,5,6,5,7,7,7,7,1],
  [3,4,4,3,6,5,7,7,7,7,1],
  [4,3,3,4,6,7,7,7,7,7,1],
  [3,4,3,4,6,5,7,7,7,7,1],
  [3,3,4,4,6,5,7,7,7,7,1],
  [6,8,5,5,5,6,7,7,7,7,3],
  [6,3,6,5,3,6,7,7,7,7,1],
  [3,2,4,3,3,4,7,7,7,7,1],
  [2,7,7,6,5,8,7,7,7,7,3],
  [3,8,5,4,5,6,7,7,7,7,3],
  [5,1,6,4,5,6,7,7,7,7,3],
  [6,1,5,3,4,6,7,7,7,7,3],
  [1,2,5,3,4,4,7,7,7,7,3],
  [3,1,4,3,4,4,7,7,7,7,3],
  [5,3,1,4,6,6,7,7,7,7,3],
  [4,2,6,6,5,5,7,7,7,7,1],
  [2,4,4,3,6,5,7,7,7,7,1],
  [2,4,3,4,6,5,7,7,7,7,1],
  [4,3,4,4,6,5,7,7,7,7,1],
  [3,4,4,4,6,5,7,7,7,7,1],
  [4,4,6,3,3,6,7,7,7,7,1],
  [4,8,7,4,5,6,7,7,7,7,3],
  [6,1,6,4,5,6,7,7,7,7,3],
  [1,2,6,4,5,4,7,7,7,7,3],
  [2,2,7,1,4,4,7,7,7,7,3],
  [4,1,6,3,4,6,7,7,7,7,3],
  [3,2,6,1,4,4,7,7,7,7,3],
  [6,3,1,2,4,6,7,7,7,7,3],
  [3,2,1,2,4,4,7,7,7,7,3],
  [5,1,2,2,4,4,7,7,7,7,3],
  [8,7,7,7,7,5,7,7,7,7,2],
  [5,8,7,7,7,5,7,7,7,7,2],
  [7,5,8,7,7,5,7,7,7,7,2],
  [7,7,5,8,7,5,7,7,7,7,2],
  [7,7,5,3,8,5,7,7,7,7,2],
  [5,7,7,3,1,4,7,7,7,7,2],
  [4,4,4,2,6,7,7,7,7,7,1],
  [2,2,8,4,5,6,7,7,7,7,3],
  [2,2,8,3,4,6,7,7,7,7,3],
  [4,4,1,2,6,6,7,7,7,7,3],
  [6,1,2,2,4,6,7,7,7,7,3],
  [1,2,2,2,6,6,7,7,7,7,3],
  [6,8,7,7,7,7,7,7,7,7,2],
  [8,5,6,7,7,7,7,7,7,7,2],
  [5,6,8,7,7,7,7,7,7,7,2],
  [6,7,5,8,7,5,7,7,7,7,2],
  [5,8,5,6,5,7,7,7,7,7,2],
  [5,5,6,8,7,5,7,7,7,7,2],
  [6,7,7,5,8,7,7,7,7,7,2],
  [3,8,5,3,6,7,7,7,7,7,2],
  [5,3,6,5,8,7,7,7,7,7,2],
  [5,3,1,4,6,7,7,7,7,7,2],
  [6,7,5,3,1,6,7,7,7,7,2],
  [3,8,5,5,3,6,7,7,7,7,2],
  [5,5,6,3,1,6,7,7,7,7,2],
  [7,5,3,4,1,6,7,7,7,7,4],
  [1,5,5,3,2,6,7,7,7,7,4],
  [2,2,2,2,6,8,7,7,7,7,3],
  [4,6,8,7,7,7,7,7,7,7,2],
  [4,6,5,8,7,7,7,7,7,7,2],
  [6,3,6,8,7,7,7,7,7,7,2],
  [3,4,6,8,7,7,7,7,7,7,2],
  [4,6,7,3,8,7,7,7,7,7,2],
  [6,3,6,5,8,7,7,7,7,7,2],
  [3,4,6,3,8,7,7,7,7,7,2],
  [6,3,1,4,6,7,7,7,7,7,2],
  [3,4,1,4,6,7,7,7,7,7,2],
  [3,1,2,4,6,7,7,7,7,7,2],
  [4,6,7,5,3,8,7,7,7,7,2],
  [6,3,6,5,3,8,7,7,7,7,2],
  [1,4,6,5,3,6,7,7,7,7,2],
  [8,5,3,4,3,6,7,7,7,7,2],
  [3,6,3,6,3,8,7,7,7,7,2],
  [3,1,4,4,3,6,7,7,7,7,4],
  [2,5,3,1,2,6,7,7,7,7,4],
  [3,6,3,1,2,6,7,7,7,7,4],
  [5,3,4,1,2,6,7,7,7,7,4],
  [5,3,1,2,2,6,7,7,7,7,4],
  [2,4,6,8,7,7,7,7,7,7,2],
  [2,4,6,3,8,7,7,7,7,7,2],
  [4,4,3,4,8,7,7,7,7,7,2],
  [4,3,2,4,8,7,7,7,7,7,2],
  [1,2,2,4,6,7,7,7,7,7,2],
  [2,4,6,5,3,8,7,7,7,7,2],
  [4,6,5,4,5,8,7,7,7,7,2],
  [4,3,4,6,3,8,7,7,7,7,2],
  [1,2,4,4,3,6,7,7,7,7,4],
  [4,6,5,3,4,8,7,7,7,7,2],
  [6,3,4,1,2,6,7,7,7,7,2],
  [1,4,4,3,2,6,7,7,7,7,4],
  [6,5,1,2,4,6,7,7,7,7,4],
  [3,4,1,2,4,6,7,7,7,7,4],
  [3,1,2,2,4,6,7,7,7,7,4],
  [2,4,4,4,8,7,7,7,7,7,2],
  [2,4,6,6,5,8,7,7,7,7,2],
  [2,4,6,3,4,8,7,7,7,7,2],
  [4,6,1,2,4,8,7,7,7,7,2],
  [4,1,2,2,4,6,7,7,7,7,4],
  [1,2,2,4,4,6,7,7,7,7,4],
  [2,2,2,4,6,8,7,7,7,7,2]]

def chain : List Word → Bool
  | [] => true
  | w::L => L.all (hit w) && chain L

def good (w : Word) : Bool :=
  (w.length == 11) && w.all (· < 9) &&
    ((w.take 6 == r) || ((w.drop 6).take 4 == s)) &&
    hit (List.replicate 11 0) w

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
theorem seed : chain (h::middle) = true ∧ middle.length = 157 ∧ middle.all good = true := by
  decide +kernel
#print axioms seed

theorem chain_sound (L : List Word) (ht : chain L = true) : L.Pairwise Hits := by
  induction L with
  | nil => exact .nil
  | cons w W ih =>
    rw [chain, Bool.and_eq_true] at ht
    exact List.pairwise_cons.mpr ⟨List.all_eq_true.mp ht.1, ih ht.2⟩

theorem seed_item (w : Word) (hw : w ∈ middle) :
    Valid 11 w ∧ (w.take 6 = r ∨ (w.drop 6).take 4 = s) ∧
    Hits (List.replicate 11 0) w := by
  have h := List.all_eq_true.mp seed.2.2 w hw
  simpa only [good, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, Valid, Hits, and_assoc] using h

theorem seed_code : Code 11 (h::middle) := by
  refine ⟨?_, chain_sound _ seed.1⟩
  rw [List.forall_mem_cons]
  exact ⟨by simp [Valid,h],fun w hw => (seed_item w hw).1⟩

def N : List Word :=
  prod (box r).tail (prod (box s).tail (box t))

def P : List Word := middle ++ N

theorem part_N : Code 11 N ∧ N.length = 1890 ∧
    (∀ w ∈ N, Hits (List.replicate 11 0) w) ∧
    (∀ v ∈ h::middle, ∀ w ∈ N, Hits v w) := by
  have ar := box_tail r (by decide +kernel)
  have as' := box_tail s (by decide +kernel)
  have at' := box_code t (by decide +kernel)
  refine ⟨prod_code ar.1 (prod_code as'.1 at'), ?_, ?_, ?_⟩
  · rw [N, prod_length, prod_length, box_length]
    have hr : (box r).tail.length + 1 = 64 := ar.2.1
    have hs : (box s).tail.length + 1 = 16 := as'.2.1
    rw [show (box r).tail.length = 63 by omega,show (box s).tail.length = 15 by omega]
    rfl
  · intro w hw
    obtain ⟨x,hx,y,hy,rfl⟩ := cases_prod hw
    obtain ⟨b,hb,c,_,rfl⟩ := cases_prod hy
    have q : Hits (List.replicate 4 0) b := by
      have z : ((box s).tail.all (hit (List.replicate 4 0))) = true := by decide +kernel
      exact List.all_eq_true.mp z _ hb
    have ex : (List.replicate 6 (0 : Nat)).length = x.length := (ar.1.1 _ hx).1.symm
    exact (q.left [0] c).right ex
  · intro v hv w hw
    obtain ⟨x,hx,y,hy,rfl⟩ := cases_prod hw
    obtain ⟨b,hb,c,_,rfl⟩ := cases_prod hy
    have vv : Valid 11 v := seed_code.1 v hv
    have a : v.take 6 = r ∨ (v.drop 6).take 4 = s := by
      rcases List.mem_cons.mp hv with hv|hv
      · subst v; right; rfl
      · exact (seed_item v hv).2.1
    have ve : v = v.take 6 ++ v.drop 6 := (List.take_append_drop 6 v).symm
    rw [ve]
    rcases a with eq|eq
    · rw [eq]
      exact (ar.2.2 x hx).left _ _
    · have eh : (v.take 6).length = x.length := by
        rw [List.length_take_of_le (by rw [vv.1]; decide), (ar.1.1 _ hx).1]
        rfl
      apply Hits.right _ eh
      have e : (v.drop 6) = s ++ (v.drop 6).drop 4 := by
        rw [← eq, List.take_append_drop]
      rw [e]
      exact (as'.2.2 _ hb).left _ _

theorem chain_X : Code 11 P ∧ P.length = 2047 ∧
    (∀ w ∈ P, Hits (List.replicate 11 0) w) ∧
    ∀ w ∈ P, Hits h w := by
  obtain ⟨g,tg,mg,hg⟩ := part_N
  have full : Code 11 (h::P) := seed_code.append g hg
  refine ⟨full.tail, ?_, ?_, full.hits⟩
  · rw [P,List.length_append,seed.2.1,tg]
  · exact List.forall_mem_append.mpr ⟨fun w hw => (seed_item w hw).2.2,mg⟩

def Q : List Word := (box l).tail

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
theorem chain_L : Code 11 Q ∧ Q.length = 2047 ∧
    (∀ w ∈ Q, Hits h w) ∧
    ∀ w ∈ Q, Hits l w := by
  have b := box_tail l (by decide +kernel)
  have hl : Q.length + 1 = 2048 := b.2.1
  have hh : Q.all (hit h) = true := by decide +kernel
  exact ⟨b.1, by omega, List.all_eq_true.mp hh, b.2.2⟩

/-- A doubling device.  X is everything after the exceptional first
word a.  The binary list starting at b need only satisfy a -> Y, b -> Y.
No transitions from b to X are assumed. -/
theorem doubled {a b : Word} {X Y : List Word}
    (va : Valid 11 a) (vb : Valid 11 b) (ha : Code 11 X) (hb : Code 11 Y)
    (la : X.length = 2047) (lb : Y.length = 2047)
    (aa : ∀ w ∈ X, Hits a w) (ab : ∀ w ∈ Y, Hits a w)
    (bb : ∀ w ∈ Y, Hits b w)
    (mx : ∀ w ∈ X, Hits (List.replicate 11 0) w)
    (mb : Hits (List.replicate 11 0) b) :
    ∃ L : List Word, Code 22 L ∧ L.length = 4194305 := by
  let Z := List.replicate 11 (0 : Nat)
  let U := prod [a] X
  let V := prod Y [b]
  let W := prod X Y
  have p : Code 22 U := prod_code (one va) ha
  have q : Code 22 V := prod_code hb (one vb)
  have r : Code 22 W := prod_code ha hb
  have p' (u : Word) (hu : u ∈ U) : ∃ x ∈ X, u = a ++ x := by
    obtain ⟨v,hv,x,hx,rfl⟩ := cases_prod hu
    rw [List.mem_singleton.mp hv]
    exact ⟨x,hx,rfl⟩
  have q' (v : Word) (hv : v ∈ V) : ∃ y ∈ Y, v = y ++ b := by
    obtain ⟨y,hy,x,hx,rfl⟩ := cases_prod hv
    rw [List.mem_singleton.mp hx]
    exact ⟨y,hy,rfl⟩
  have qr : Code 22 (V ++ W) := by
    apply q.append r
    intro v hv w hw
    obtain ⟨y,hy,rfl⟩ := q' _ hv
    obtain ⟨x,hx,t,ht,rfl⟩ := cases_prod hw
    exact (bb t ht).right ((hb.1 _ hy).1.trans (ha.1 _ hx).1.symm)
  have pqr : Code 22 (U ++ (V ++ W)) := by
    apply p.append qr
    intro u hu w hw
    obtain ⟨x,_,rfl⟩ := p' _ hu
    rcases List.mem_append.mp hw with hv | hw
    · obtain ⟨y,hy,rfl⟩ := q' _ hv
      exact (ab y hy).left _ _
    · obtain ⟨x,hx,t,_,rfl⟩ := cases_prod hw
      exact (aa x hx).left _ _
  have full : Code 22 ((b++a)::(U ++ (V ++ W))) := by
    apply pqr.cons (vb.append va)
    intro w hw
    rcases List.mem_append.mp hw with hu | hw
    · obtain ⟨x,hx,rfl⟩ := p' _ hu
      exact (aa x hx).right (vb.1.trans va.1.symm)
    rcases List.mem_append.mp hw with hv | hw
    · obtain ⟨y,hy,rfl⟩ := q' _ hv
      exact (bb y hy).left _ _
    · obtain ⟨x,hx,y,hy,rfl⟩ := cases_prod hw
      exact (ab y hy).right (vb.1.trans (ha.1 _ hx).1.symm)
  refine ⟨(Z++Z)::(b++a)::(U ++ (V ++ W)), ?_, ?_⟩
  · have vz : Valid 11 Z := by simp [Valid,Z]
    apply full.cons (vz.append vz)
    intro w hw
    rcases List.mem_cons.mp hw with hw | hw
    · subst w; exact mb.left Z a
    rcases List.mem_append.mp hw with hu | hw
    · obtain ⟨x,hx,rfl⟩ := p' _ hu
      exact (mx x hx).right (vz.1.trans va.1.symm)
    rcases List.mem_append.mp hw with hv | hw
    · obtain ⟨y,hy,rfl⟩ := q' _ hv
      exact mb.right (vz.1.trans (hb.1 _ hy).1.symm)
    · obtain ⟨x,hx,y,_,rfl⟩ := cases_prod hw
      exact (mx x hx).left _ _
  · simp only [List.length_cons, List.length_append, U,V,W, prod_length,la,lb]
    rfl

theorem witness : ∃ L : List Word, Code 22 L ∧ L.length = 4194305 := by
  obtain ⟨pa,la,ma,aa⟩ := chain_X
  obtain ⟨pb,lb,ab,bb⟩ := chain_L
  exact doubled (by simp [Valid,h]) (by simp [Valid,l]) pa pb la lb aa ab bb ma rfl

#print axioms chain_X
#print axioms chain_L
#print axioms doubled
#print axioms witness

end DirectedNine


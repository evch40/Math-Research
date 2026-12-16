import Substitute
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Card

/-!
# The binary threshold for finite digraphs

A common-source step joins two heads of arcs with the same tail.
There is a transitive clique larger than the binary count in some
positive OR power exactly when a directed edge has endpoints in a single
common-source component. The lower direction uses the alternating
odd cycles. The upper direction is a rank-two triangular argument.
-/

namespace DirectedThreshold

variable {V : Type*} {R : V → V → Prop}

/-- An arc in the directed OR product, with length handled by Ordered. -/
def Hit (R : V → V → Prop) : List V → List V → Prop
  | x :: xs, y :: ys => R x y ∨ Hit R xs ys
  | _, _ => False

def Ordered (R : V → V → Prop) (d : ℕ) (P : List (List V)) : Prop :=
  (∀ x ∈ P, x.length = d) ∧ P.Pairwise (Hit R)

def BeatsBinary (R : V → V → Prop) : Prop :=
  ∃ (d : ℕ) (_ : 0 < d) (P : List (List V)), Ordered R d P ∧ 2^d < P.length

def Step (R : V → V → Prop) (x y : V) : Prop := ∃ s : V, R s x ∧ R s y

abbrev Reach (R : V → V → Prop) := Relation.ReflTransGen (Step R)

def Obstruction (R : V → V → Prop) : Prop := ∃ u v, R u v ∧ Reach R v u

/-- The map is only evaluated at vertices 0 through 2m. -/
def Receives (R : V → V → Prop) : Prop :=
  ∃ (m : ℕ) (_ : 0 < m) (f : ℕ → V),
    ∀ a b, a ≤ 2*m → b ≤ 2*m → OddCycle.Arc m a b → R (f a) (f b)

private theorem trail {v u : V} (h : Reach R v u) :
    ∃ (n : ℕ) (x s : ℕ → V), x 0 = v ∧ x n = u ∧
      ∀ i, i < n → R (s i) (x i) ∧ R (s i) (x (i+1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => v, fun _ => v, rfl, rfl, by omega⟩
  | @tail y z _ hy ih =>
    obtain ⟨n, x, s, hx, he, step⟩ := ih
    obtain ⟨w, hw, hz⟩ := hy
    refine ⟨n+1, fun i => if i ≤ n then x i else z, fun i => if i < n then s i else w,
      by simpa, by simp, ?_⟩
    intro i hi
    by_cases h : i < n
    · simpa only [ite_eq_left h, ite_eq_left h.le, ite_eq_left (show i+1 ≤ n from h)] using step i h
    · have : i = n := by omega
      subst i
      simp [he, hw, hz]

/-- Label the mixed vertex by u, its successor by v. The remaining
even labels run along the common-source walk, with its last source at 0. -/
theorem receives_of_obstruction (hl : ∀ u, ¬ R u u) (h : Obstruction R) :
    Receives R := by
  obtain ⟨u, v, huv, h⟩ := h
  obtain ⟨m,x,s,hx,he,step⟩ := trail h
  have hm : 0 < m := by
    by_contra! hn
    have : m = 0 := by omega
    subst m
    rw [he] at hx
    subst v
    exact hl u huv
  let f : ℕ → V := fun i =>
    if i = 0 then s (m-1) else if i = 1 then u
    else if i % 2 = 1 then s (i/2-1) else x (i/2-1)
  have zero : f 0 = s (m-1) := by simp [f]
  have one : f 1 = u := by simp [f]
  have even : ∀ i, 0 < i → i%2 = 0 → f i = x (i/2-1) := by
    intro i hi hi'
    simp [f, hi.ne', show i ≠ 1 by omega, hi']
  have odd : ∀ i, 1 < i → i%2 = 1 → f i = s (i/2-1) := by
    intro i hi hi'
    simp [f, show i ≠ 0 by omega, show i ≠ 1 by omega, hi']
  refine ⟨m, hm, f, ?_⟩
  intro a b ha hb hab
  rcases hab with ⟨rfl, rfl | rfl⟩ | ⟨ha', hab, hb'⟩
  · rw [zero, one, ← he]
    have t := (step (m-1) (by omega)).2
    rwa [show m-1+1 = m by omega] at t
  · rw [zero, even _ (by omega) (by omega), show (2*m)/2 = m by omega]
    exact (step _ (by omega)).1
  · by_cases e : a = 1
    · subst a
      have : b = 2 := by omega
      subst b
      rw [one, even 2 (by decide) (by decide)]
      change R u (x 0)
      rwa [hx]
    rw [odd _ (by omega) ha', even _ hb' (by omega)]
    have t := step (a/2-1) (by omega)
    rcases hab with h | h
    · rw [show b/2-1 = a/2-1+1 by omega]
      exact t.2
    · rw [show b/2-1 = a/2-1 by omega]
      exact t.1

private theorem hit_map {m : ℕ} {f : ℕ → V}
    (hf : ∀ a b, a ≤ 2*m → b ≤ 2*m → OddCycle.Arc m a b → R (f a) (f b))
    {x y : OddCycle.Word} (hx : ∀ a ∈ x, a ≤ 2*m) (hy : ∀ a ∈ y, a ≤ 2*m)
    (h : OddCycle.Hits m x y) : Hit R (x.map f) (y.map f) := by
  induction x generalizing y with
  | nil => simp [OddCycle.Hits] at h
  | cons a x ih =>
    cases y with
    | nil => simp [OddCycle.Hits] at h
    | cons b y =>
      obtain ⟨ha, hx⟩ := List.forall_mem_cons.mp hx
      obtain ⟨hb, hy⟩ := List.forall_mem_cons.mp hy
      rw [List.map_cons, List.map_cons, Hit]
      rw [OddCycle.Hits] at h
      exact h.imp (hf _ _ ha hb) (ih hx hy)

theorem beats_of_receives (h : Receives R) : BeatsBinary R := by
  obtain ⟨m,hm,f,hf⟩ := h
  obtain ⟨P,hP,hL⟩ := OddCycle.all_odd m hm
  refine ⟨OddCycle.dim m, OddCycle.dim_pos m, P.map (List.map f), ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    rw [List.length_map]
    exact (hP.1 w hw).1
  · apply List.pairwise_map.mpr
    exact hP.2.imp_of_mem fun hx hy => hit_map hf (hP.1 _ hx).2 (hP.1 _ hy).2
  · rw [List.length_map, hL]
    omega

private theorem reverse {x y : V} (h : Reach R x y) : Reach R y x := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨s, hx, hy⟩ := hs
    exact Relation.ReflTransGen.trans (.single ⟨s, hy, hx⟩) ih

/-- In the absence of the obstruction, assign distinct rational colors to
components and assign each vertex the color of all its out-neighbors.
Use a different, dummy color for sinks. -/
theorem colors [Fintype V] (hn : ¬ Obstruction R) :
    ∃ c b : V → ℚ, (∀ x, c x ≠ b x) ∧ ∀ x y, R x y → c y = b x := by
  classical
  let f (x : V) := Classical.choose (show ∃ y, Reach R x y from ⟨x, .refl⟩)
  have fr (x : V) : Reach R x (f x) :=
    Classical.choose_spec (show ∃ y, Reach R x y from ⟨x, .refl⟩)
  have fe (x y : V) (h : Reach R x y) : f x = f y := by
    have e : Reach R x = Reach R y := by
      funext z
      exact propext ⟨(reverse h).trans, h.trans⟩
    have same {p q : V → Prop} (hp : ∃ a, p a) (hq : ∃ a, q a) (he : p = q) :
        hp.choose = hq.choose := by subst q; rfl
    exact same _ _ e
  let c (x : V) : ℚ := ((Fintype.equivFin V) (f x)).val
  have cinj (x y : V) (h : c x = c y) : Reach R x y := by
    have ee : ((Fintype.equivFin V) (f x)).val = ((Fintype.equivFin V) (f y)).val :=
      Nat.cast_injective (R := ℚ) h
    have e : f x = f y := (Fintype.equivFin V).injective (Fin.ext ee)
    have ft := fr x
    rw [e] at ft
    exact ft.trans (reverse (fr y))
  let b (x : V) := if h : ∃ y, R x y then c h.choose else c x + 1
  refine ⟨c, b, ?_, ?_⟩
  · intro x
    dsimp only [b]
    split
    · rename_i h
      exact fun he => hn ⟨x, _, h.choose_spec, cinj _ _ he.symm⟩
    · exact (lt_add_one _).ne
  · intro x y hxy
    have h : ∃ y, R x y := ⟨y, hxy⟩
    simp only [b, dite_eq_left h]
    have e := fe y h.choose (.single ⟨x, hxy, h.choose_spec⟩)
    simp only [c, e]

namespace Rank

open Module

private abbrev Func (V : Type*) := List V → ℚ

/-- Extend a test function on the tail by a coefficient depending only
on the first letter of the input. -/
private def extend (a : V → ℚ) : Func V →ₗ[ℚ] Func V where
  toFun f x := match x with
    | [] => 0
    | x :: xs => a x * f xs
  map_add' f g := by
    funext x
    cases x <;> simp [mul_add]
  map_smul' r f := by
    funext x
    cases x <;> simp [mul_left_comm]

private def space (b : V → ℚ) : ℕ → Submodule ℚ (Func V)
  | 0 => Submodule.span ℚ {fun _ => (1 : ℚ)}
  | d+1 => (space b d).map (extend (fun _ => 1)) ⊔ (space b d).map (extend b)

private theorem space_dim (b : V → ℚ) (d : ℕ) :
    FiniteDimensional ℚ (space b d) ∧ finrank ℚ (space b d) ≤ 2^d := by
  induction d with
  | zero =>
    have h : (fun _ : List V => (1 : ℚ)) ≠ 0 := by
      intro e
      have he := congrFun e []
      exact one_ne_zero he
    rw [space, finrank_span_singleton h]
    exact ⟨by infer_instance, le_rfl⟩
  | succ d ih =>
    obtain ⟨hf, hd⟩ := ih
    let A := extend (fun _ : V => 1)
    let B := extend b
    have h1 := Submodule.finrank_map_le A (space b d)
    have h2 := Submodule.finrank_map_le B (space b d)
    have e := Submodule.finrank_sup_add_finrank_inf_eq ((space b d).map A) ((space b d).map B)
    rw [space, pow_succ]
    refine ⟨by infer_instance, ?_⟩
    change finrank ℚ ↥((space b d).map A ⊔ (space b d).map B) ≤ _
    omega

/-- The column indexed by y of the tensor fitting matrix. -/
private def column (c b : V → ℚ) : List V → Func V
  | [] => fun _ => 1
  | y :: ys => fun w => match w with
    | [] => 0
    | x :: xs => (c y - b x) * column c b ys xs

private theorem column_mem (c b : V → ℚ) (y : List V) :
    column c b y ∈ space b y.length := by
  induction y with
  | nil => exact Submodule.subset_span (Set.mem_singleton _)
  | cons y ys ih =>
    let f := column c b ys
    rw [List.length_cons, space, Submodule.mem_sup]
    refine ⟨_, ⟨c y • f, (space b ys.length).smul_mem (c y) ih, rfl⟩,
      _, ⟨-f, (space b ys.length).neg_mem ih, rfl⟩, ?_⟩
    funext w
    cases w <;> simp [extend, column, f, add_mul, sub_eq_add_neg]

private theorem diag {c b : V → ℚ} (hcb : ∀ x, c x ≠ b x) (w : List V) :
    column c b w w ≠ 0 := by
  induction w with
  | nil => exact one_ne_zero
  | cons x xs ih => exact mul_ne_zero (sub_ne_zero.mpr (hcb x)) ih

private theorem off {c b : V → ℚ} (hc : ∀ x y, R x y → c y = b x)
    {x y : List V} (h : Hit R x y) : column c b y x = 0 := by
  induction x generalizing y with
  | nil => simp [Hit] at h
  | cons x xs ih =>
    cases y with
    | nil => simp [Hit] at h
    | cons y ys =>
      rw [Hit] at h
      rcases h with h | h
      · simp [column, hc _ _ h]
      · simp [column, ih h]

/-- Each successive evaluation hyperplane containing the remaining
columns omits the current column, so the dimension drops strictly. -/
private theorem triangular {c b : V → ℚ} (hcb : ∀ x, c x ≠ b x)
    (hc : ∀ x y, R x y → c y = b x) {P : List (List V)} (hp : P.Pairwise (Hit R))
    (U : Submodule ℚ (Func V)) [FiniteDimensional ℚ U]
    (hu : ∀ y ∈ P, column c b y ∈ U) : P.length ≤ finrank ℚ U := by
  induction P generalizing U with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp hp
    obtain ⟨hx,hu⟩ := List.forall_mem_cons.mp hu
    let ev : Func V →ₗ[ℚ] ℚ := LinearMap.proj x
    let U' := U ⊓ ev.ker
    have ht : U' < U := by
      apply lt_of_le_not_ge inf_le_left
      intro he
      exact diag hcb x (LinearMap.mem_ker.mp (he hx).2)
    have hlt := Submodule.finrank_lt_finrank_of_lt ht
    have : FiniteDimensional ℚ U' := Submodule.finiteDimensional_of_le ht.le
    have hi := ih h2 U' fun y hy => ⟨hu y hy, LinearMap.mem_ker.mpr (off hc (h1 y hy))⟩
    rw [List.length_cons]
    omega

theorem binary_bound {c b : V → ℚ} (hcb : ∀ x, c x ≠ b x)
    (hc : ∀ x y, R x y → c y = b x) {P : List (List V)} {d : ℕ}
    (hp : Ordered R d P) : P.length ≤ 2^d := by
  obtain ⟨hf,hd⟩ := space_dim b d
  apply le_trans _ hd
  apply triangular hcb hc hp.2
  intro y hy
  rw [← hp.1 y hy]
  exact column_mem _ _ _

end Rank

theorem binary_bound [Fintype V] (hn : ¬ Obstruction R) {P : List (List V)} {d : ℕ}
    (hp : Ordered R d P) : P.length ≤ 2^d := by
  obtain ⟨_, _, hcb, hc⟩ := colors hn
  exact Rank.binary_bound hcb hc hp

theorem beats_iff_obstruction [Fintype V] (hl : ∀ u, ¬ R u u) :
    BeatsBinary R ↔ Obstruction R := by
  constructor
  · rintro ⟨d, _, P, hP, hL⟩
    by_contra hn
    exact (binary_bound hn hP).not_gt hL
  · exact fun h => beats_of_receives (receives_of_obstruction hl h)

theorem beats_iff_receives [Fintype V] (hl : ∀ u, ¬ R u u) :
    BeatsBinary R ↔ Receives R :=
  ⟨fun h => receives_of_obstruction hl ((beats_iff_obstruction hl).mp h), beats_of_receives⟩

#print axioms binary_bound
#print axioms beats_iff_obstruction
#print axioms beats_iff_receives

end DirectedThreshold


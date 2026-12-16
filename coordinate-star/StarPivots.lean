import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Taylor pivots in Coordinate stars in multimode homodyne tomography

The Taylor coefficients of an analytic matrix give a finite sum for
each coefficient of its determinant. The active multi-indices of the
chosen rows are pairwise distinct. Embed active and inactive exponents
on their disjoint coordinate sets in one ordered additive monoid M.
In the application use total degree followed by lexicographic order;
one may equivalently use sufficiently separated integer place values
for the finite coefficient comparison.

This verifies the finite diagonal coefficient argument, the grid bound
and the affine separation step for packets. Analyticity, conditional
operators and the limits of the statistical tests are paper arguments.
-/

open Finset
noncomputable section

namespace StarPivots

section Pivot

variable {I T M : Type*} [Fintype I] [AddCommMonoid M]
  [LinearOrder M] [IsOrderedCancelAddMonoid M]
  (A : I → M) (B : T → M) (b : I → T)
  (C : I → I → T → ℂ)

/-- A row starts at its own column, with inactive exponent b i.
All other nonzero entries have strictly greater full exponent. -/
def Starts : Prop :=
  ∀ i j t, C i j t ≠ 0 →
    (j = i ∧ t = b i) ∨ A i + B (b i) < A j + B t

theorem unique_choice (start : Starts A B b C)
    (p : Equiv.Perm I) (v : I → T)
    (sum_eq : ∑ i, B (v i) = ∑ i, B (b i))
    (nz : (∏ i, C i (p i) (v i)) ≠ 0) :
    p = Equiv.refl I ∧ v = b := by
  have alt := fun i =>
    start i (p i) (v i) (prod_ne_zero_iff.mp nz i (mem_univ i))
  have hle : ∀ i ∈ univ, A i + B (b i) ≤ A (p i) + B (v i) := by
    intro i _
    rcases alt i with ⟨h, k⟩ | h
    · rw [h, k]
    · exact h.le
  have eq : ∑ i, (A i + B (b i)) = ∑ i, (A (p i) + B (v i)) := by
    rw [sum_add_distrib, sum_add_distrib, sum_eq, Equiv.sum_comp p A]
  have he := (sum_eq_sum_iff_of_le hle).mp eq
  have only : ∀ i, p i = i ∧ v i = b i := by
    intro i
    exact (alt i).resolve_right (not_lt_of_ge (he i (mem_univ i)).ge)
  exact ⟨Equiv.ext (fun i => (only i).1), funext (fun i => (only i).2)⟩

variable [Fintype T] [DecidableEq I] [Fintype (Equiv.Perm I)]

/-- Cauchy-product coefficient in the permutation expansion.
The arbitrary weight w includes the determinant sign. -/
def coefficient (w : Equiv.Perm I → ℂ) : ℂ :=
  ∑ p : Equiv.Perm I, w p * ∑ v : I → T,
    if (∑ i, B (v i)) = ∑ i, B (b i) then ∏ i, C i (p i) (v i) else 0

theorem diagonal (w : Equiv.Perm I → ℂ) (hw : w (Equiv.refl I) = 1)
    (start : Starts A B b C) :
    coefficient B b C w = ∏ i, C i i (b i) := by
  unfold coefficient
  rw [Fintype.sum_eq_single (Equiv.refl I)]
  · rw [hw, one_mul, Fintype.sum_eq_single b]
    · simp
    · intro v hv
      split
      · rename_i h
        by_contra hn
        exact hv (unique_choice A B b C start _ v h hn).2
      · rfl
  · intro p hp
    suffices (∑ v : I → T, if (∑ i, B (v i)) = ∑ i, B (b i)
        then ∏ i, C i (p i) (v i) else 0) = 0 by rw [this, mul_zero]
    apply Fintype.sum_eq_zero
    intro v
    split
    · rename_i h
      by_contra hn
      exact hp (unique_choice A B b C start p v h hn).1
    · rfl

theorem pivot_nonzero (w : Equiv.Perm I → ℂ) (hw : w (Equiv.refl I) = 1)
    (start : Starts A B b C) (lead : ∀ i, C i i (b i) ≠ 0) :
    coefficient B b C w ≠ 0 := by
  rw [diagonal A B b C w hw start]
  exact prod_ne_zero_iff.mpr (fun i _ => lead i)

end Pivot

/-- The leading full indices separate rows; every one-coordinate
index belongs to a set of size at most r. -/
theorem star_bound {I J : Type*} [Fintype I] [Fintype J]
    (A : J → Type*) [∀ j, Fintype (A j)] (r : ℕ)
    (size : ∀ j, Fintype.card (A j) ≤ r)
    (lead : I → ∀ j, A j) (sep : Function.Injective lead) :
    Fintype.card I ≤ r ^ Fintype.card J := by
  classical
  refine (Fintype.card_le_of_injective lead sep).trans ?_
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _j : J, r := prod_le_prod (fun j _ => size j)
    _ = _ := by rw [prod_const, card_univ]

/-- The dependence on generic samples of the linear coefficient in
the matched-row exponential. The other groups contribute the same
total slope S, so the extra slope identifies the horizontal row. -/
def affineSum {K : Type*} [Fintype K] (a : ℂ) (v y : K → ℂ) :=
  a - ∑ i, v i * y i

theorem slope_separation {K : Type*} [Fintype K]
    (S a b u w : ℂ) (v z : K → ℂ)
    (hv : ∑ i, v i = S + u) (hz : ∑ i, z i = S + w)
    (h : ∀ y, affineSum a v y = affineSum b z y) :
    a = b ∧ v = z ∧ u = w := by
  classical
  have hab : a = b := by simpa [affineSum] using h (fun _ => 0)
  have hvz : v = z := by
    funext i
    have h' := h (fun j => if j = i then 1 else 0)
    simp [affineSum, hab] at h'
    exact h'
  rw [hvz, hz] at hv
  exact ⟨hab, hvz, (add_left_cancel hv).symm⟩

/-- For a fixed nonzero coherent dyad, let A j index possible other
local ordered pairs in coordinate j. Equality at each setting forces
some collision with this dyad. Assume angles are pairwise distinct
per coordinate, so a fixed collision label can occur at most once. -/
theorem collision_count {K J : Type*} [Fintype K] [Fintype J]
    (A : J → Type*) [∀ j, Fintype (A j)] (r : ℕ)
    (size : ∀ j, Fintype.card (A j) ≤ r^2 - 1)
    (bad : K → (j : J) → A j → Prop)
    (hit : ∀ k, ∃ j a, bad k j a)
    (once : ∀ k l j a, bad k j a → bad l j a → k = l) :
    Fintype.card K ≤ Fintype.card J * (r^2 - 1) := by
  classical
  have aux : ∀ k, ∃ z : Sigma A, bad k z.1 z.2 := by
    intro k
    obtain ⟨j, a, ha⟩ := hit k
    exact ⟨⟨j, a⟩, ha⟩
  choose f hf using aux
  have inj : Function.Injective f := by
    intro k l h
    have hk := hf k
    rw [h] at hk
    exact once k l _ _ hk (hf l)
  refine (Fintype.card_le_of_injective f inj).trans ?_
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _j : J, (r^2 - 1) := sum_le_sum (fun j _ => size j)
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]

end StarPivots

#print axioms StarPivots.unique_choice
#print axioms StarPivots.diagonal
#print axioms StarPivots.pivot_nonzero
#print axioms StarPivots.star_bound
#print axioms StarPivots.slope_separation
#print axioms StarPivots.collision_count

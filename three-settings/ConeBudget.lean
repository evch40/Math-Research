import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equal-modulus cone update and weak-ball estimates

These are deterministic steps in the proof of the dispersed collision theorem.
The Gaussian integration-by-parts identities and the Gaussian Poincaré
variance bound are hypotheses, not consequences of this file.
-/

open scoped RealInnerProductSpace

namespace ConeBudget

/-- Exact slack identity for the nearest equal-modulus pair.
Here a, b and ℓ are radial means; m is the incoming shift,
g the mean of the projection, and c its Gaussian coefficient. -/
theorem radial_slack (m a b ℓ g c : ℝ)
    (ha : a = m * b + ℓ / 2) (hg : g = (m + a * b) / 2)
    (hc : c = 1 / 2 + a * ℓ / 4) :
    4 * (2 * c - 3 / 4 - (c + g * (m - g))) =
      2 * (a ^ 2 - m ^ 2 - 1 / 2) + (a * b - m) ^ 2 := by
  rw [hg, hc]
  linarith only [congrArg (fun t : ℝ => a * t) ha]

/-- The projected variance is at most 4/3 times the squared
Gaussian coefficient. The last hypothesis is the radial
Gaussian Poincaré bound. -/
theorem variance_bound (m a b ℓ g c : ℝ)
    (ha : a = m * b + ℓ / 2) (hg : g = (m + a * b) / 2)
    (hc : c = 1 / 2 + a * ℓ / 4)
    (hp : m ^ 2 + 1 / 2 ≤ a ^ 2) :
    c + g * (m - g) ≤ 4 / 3 * c ^ 2 := by
  have h := radial_slack m a b ℓ g c ha hg hc
  linarith only [h, hp, sq_nonneg (a * b - m), sq_nonneg (4 * c - 3)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Removing the Gaussian coordinate from the centered projected
field leaves at most one third of its Gaussian energy. -/
theorem correction_bound (P X : E) (m a b ℓ g c : ℝ)
    (ha : a = m * b + ℓ / 2) (hg : g = (m + a * b) / 2)
    (hc : c = 1 / 2 + a * ℓ / 4)
    (hp : m ^ 2 + 1 / 2 ≤ a ^ 2)
    (hP : ‖P‖ ^ 2 = c + g * (m - g))
    (hX : ‖X‖ ^ 2 = 1) (hpX : ⟪P, X⟫ = c) :
    ‖P - c • X‖ ^ 2 ≤ c ^ 2 / 3 := by
  rw [norm_sub_sq_real, real_inner_smul_right, hpX, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, hP, hX]
  linarith only [variance_bound m a b ℓ g c ha hg hc hp]

/-- Sum the energy of successive orthogonal corrections.
The sequence U includes the initial phase at index zero. -/
theorem lift_bound (U H : ℕ → E) (d : ℕ → ℝ)
    (hu : ‖U 0‖ ^ 2 = 1) (hr : ∀ k, U (k + 1) = U k + H k)
    (ho : ∀ k, ⟪U k, H k⟫ = 0)
    (he : ∀ k, ‖H k‖ ^ 2 ≤ d k / 3) (n : ℕ) :
    ‖U n‖ ^ 2 ≤ 1 + (∑ k ∈ Finset.range n, d k) / 3 := by
  induction n with
  | zero => simp [hu]
  | succ k ih =>
    rw [hr k, norm_add_sq_real, ho k, Finset.sum_range_succ]
    linarith only [ih, he k]

/-- Radius five is preserved by the fixed-point map.
t and u are the squared input and output norms, e the squared
norm after applying L to the input. The rational bound 15/16
on the least norm of L suffices. -/
theorem invariant_ball (t u e d₁ d₂ d₃ r₁ r₂ r₃ : ℝ)
    (ht : t ≤ 25) (he : (15 / 16 : ℝ) ^ 2 * t ≤ e)
    (hD : d₁ + d₂ + d₃ = 3 * t - e)
    (h₁ : r₁ ≤ 1 + d₁ / 3) (h₂ : r₂ ≤ 1 + d₂ / 3)
    (h₃ : r₃ ≤ 1 + d₃ / 3)
    (hu : (15 / 16 : ℝ) ^ 2 * u ≤ r₁ + r₂ + r₃) :
    u ≤ 25 := by
  linarith only [ht, he, hD, h₁, h₂, h₃, hu]

end ConeBudget

#print axioms ConeBudget.radial_slack
#print axioms ConeBudget.variance_bound
#print axioms ConeBudget.correction_bound
#print axioms ConeBudget.lift_bound
#print axioms ConeBudget.invariant_ball

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.NoncommRing

/-!
The finite propagation algebra in "Finite and infinite ranks on prescribed
quadrature arcs".  The first two results do not assume finiteness of the
ambient vector space; all auxiliary branches at the terminal vertex are
arbitrary.  The energy identity is a noncommutative cancellation.  This file
does not check the spectral theory, angular support or tail estimates.
-/

namespace InfinitePartner

section Walk

variable {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Starting at node i, the first walk to the terminal node has length n-i.
Nothing is imposed on the action of M on the terminal node or beyond. -/
theorem first_arrival (n : ℕ) (v : ℕ → E) (M : E →ₗ[𝕜] E) (p : E →ₗ[𝕜] 𝕜)
    (h0 : M (v 0) = v 1)
    (hstep : ∀ j : ℕ, 0 < j → j < n → M (v j) = v (j - 1) + v (j + 1))
    (hlow : ∀ j : ℕ, j < n → p (v j) = 0)
    (hend : p (v n) = 1) (k i : ℕ) (h : i + k ≤ n) :
    p ((M ^ k) (v i)) = if i + k = n then 1 else 0 := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, one_apply_eq_self, Nat.add_zero]
    split
    · next hi => exact hi ▸ hend
    · exact hlow i (by omega)
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp]
    by_cases hi : i = 0
    · subst i
      rw [h0, ih 1 (by omega)]
      congr 1
      exact propext (by omega)
    · rw [hstep i (by omega) (by omega), map_add, map_add,
          ih (i - 1) (by omega), ih (i + 1) (by omega),
          ite_eq_right (show i - 1 + k ≠ n by omega), zero_add]
      congr 1
      exact propext (by omega)

/-- Moment cancellation for the odd chain, including the normalization
of the first nonzero moment. -/
theorem chain_moments (q : ℕ) (vq : ℕ → E) (M : E →ₗ[𝕜] E)
    (p : E →ₗ[𝕜] 𝕜)
    (h0 : M (vq 0) = vq 1)
    (hs : ∀ j : ℕ, 0 < j → j < 2*q → M (vq j) = vq (j - 1) + vq (j + 1))
    (hl : ∀ j : ℕ, j < 2*q → p (vq j) = 0) (he : p (vq (2*q)) = 1) :
    (∀ k : ℕ, k < 2*q → p ((M ^ k) (vq 0)) = 0) ∧
    p ((M ^ (2*q)) (vq 0)) = 1 := by
  constructor
  · intro k hk
    simpa [hk.ne] using first_arrival (2*q) vq M p h0 hs hl he k 0 (by omega)
  · simpa using first_arrival (2*q) vq M p h0 hs hl he (2*q) 0 (by omega)

end Walk

/-- The product-rule terms in the energy derivative cancel except for the
derivative P' of the moving projection. -/
theorem energy_cancellation {R : Type*} [Ring R] [StarRing R]
    (Y B P P' J : R) (hB : B * J + J * star B = 0) (hP : P * B = B * P) :
    (Y * B * (1 - 2 * P) + Y * (-(2 * P'))) * J * star Y +
        Y * (1 - 2 * P) * J * star (Y * B) =
    -(2 * Y * P' * J * star Y) := by
  have hh : B * (1 - 2 * P) = (1 - 2 * P) * B := by
    calc
      _ = B - 2 * (B * P) := by noncomm_ring
      _ = _ := by rw [← hP]; noncomm_ring
  rw [star_mul]
  calc
    _ = Y * ((B * (1 - 2 * P)) * J + (1 - 2 * P) * J * star B) * star Y -
      2 * Y * P' * J * star Y := by noncomm_ring
    _ = Y * ((1 - 2 * P) * (B * J + J * star B)) * star Y -
      2 * Y * P' * J * star Y := by rw [hh]; noncomm_ring
    _ = _ := by rw [hB]; simp

/-- Differentiating the moving-frame energy in any normed real star algebra.
The assumptions on the generator and projection are only needed at x. -/
theorem energy_derivative {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [StarRing R] [StarModule ℝ R] [ContinuousStar R]
    (Y P : ℝ → R) (B P' J : R) (x : ℝ)
    (hY : HasDerivAt Y (Y x * B) x) (hd : HasDerivAt P P' x)
    (hB : B * J + J * star B = 0) (hP : P x * B = B * P x) :
    HasDerivAt (fun t => Y t * (1 - 2 * P t) * J * star (Y t))
      (-(2 * Y x * P' * J * star (Y x))) x := by
  have h := ((hY.mul ((hd.const_mul 2).const_sub 1)).mul_const J).mul hY.star
  rw [← energy_cancellation (Y x) B (P x) P' J hB hP]
  exact h

#print axioms first_arrival
#print axioms chain_moments
#print axioms energy_cancellation
#print axioms energy_derivative

end InfinitePartner

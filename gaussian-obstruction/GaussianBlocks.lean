import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Finite-block contraction in the Gaussian obstruction

The domain E in the application is the pair space over the finite-codimension
spectral subspace, and F is the pair space over the Gaussian slots. The
operators R k and Q k are the tails after input and output block k. The
hypotheses on the lift are its finite-net error and its orthogonal energy
budget. These theorems do not formalize the construction of the lift or
the stable cohomotopy argument.
-/

namespace GaussianBlocks

theorem geometric_error (d : ℕ → ℝ) (M r θ : ℝ) (N : ℕ)
    (hr : 0 ≤ r) (hθ : 0 ≤ θ) (hθ' : θ < 1)
    (h0 : d 0 ≤ M) (hstep : ∀ k < N, d (k + 1) ≤ r + θ * d k) :
    d N ≤ r / (1 - θ) + θ ^ N * M := by
  have hp : 0 < 1 - θ := sub_pos.mpr hθ'
  have hconst : r + θ * (r / (1 - θ)) = r / (1 - θ) := by
    field_simp
    ring
  induction N with
  | zero =>
    rw [pow_zero, one_mul]
    exact h0.trans (le_add_of_nonneg_left (div_nonneg hr hp.le))
  | succ N ih =>
    have ha := ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
    have hb := mul_le_mul_of_nonneg_left ha hθ
    have hc := hstep N (Nat.lt_succ_self N)
    rw [pow_succ]
    linarith only [hb, hc, hconst]

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- The norm estimate for the Gaussian row follows from the row identity. -/
theorem row_energy (x : E) (Cx : F) (r m a : ℝ)
    (ha : 0 ≤ a)
    (hrow : ‖Cx‖ ^ 2 + ‖x‖ ^ 2 = m * r ^ 2)
    (hbound : m * r ^ 2 ≤ (1 + a ^ 2) * ‖x‖ ^ 2) :
    ‖Cx‖ ≤ a * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg ha (norm_nonneg _))
  linarith only [hrow, hbound]

/-- The ball condition bounds the full damped correction, not merely
its projection in the fixed-point equation. -/
theorem ball_estimate (x B : E) (Cx : F) (m M t a : ℝ)
    (hM : 0 ≤ M) (ha : 0 ≤ a) (hx : ‖x‖ ≤ M)
    (hC : ‖Cx‖ ≤ a * ‖x‖)
    (hB : ‖B‖ ^ 2 ≤ 2 * m + ‖Cx‖ ^ 2 / 3)
    (hball : t ^ 2 * (2 * m + a ^ 2 * M ^ 2 / 3) ≤ M ^ 2) :
    t * ‖B‖ ≤ M := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hC.trans
    (mul_le_mul_of_nonneg_left hx ha)) 2
  have h2 : ‖B‖ ^ 2 ≤ 2 * m + a ^ 2 * M ^ 2 / 3 := by
    linarith only [h1, hB]
  exact le_of_sq_le_sq (by rw [mul_pow]; exact
    (mul_le_mul_of_nonneg_left h2 (sq_nonneg t)).trans hball) hM

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- Terminal defect of a projected fixed point. P is the projection
onto the last finite block; R and Q are the complementary projections
from the nested spaces. Bk k is the prefix correction projected onto E.
The inequality 3 ‖B - Bk k‖² ≤ ‖Q k (C x)‖² encodes the Gaussian cost. -/
theorem terminal_defect (N : ℕ) (x B : E) (Bk : ℕ → E)
    (C : E →ₗ[ℝ] F) (P : E →ₗ[ℝ] E)
    (R : ℕ → E →ₗ[ℝ] E) (Q : ℕ → F →ₗ[ℝ] F)
    (a b t ε M : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (hbudget : 3 * b ^ 2 = 1) (hcontract : t * b * a < 1)
    (hC : ∀ y, ‖C y‖ ≤ a * ‖y‖)
    (hP : ∀ y, ‖P y‖ ≤ ‖y‖)
    (hR : ∀ k ≤ N, ∀ y, ‖R k y‖ ≤ ‖y‖)
    (hQ : ∀ k < N, ∀ y, ‖Q k y‖ ≤ ‖y‖)
    (hcomm : ∀ k < N, ∀ y, R k (P y) = P (R k y))
    (hlast : R N B = B - P B)
    (hprefix : ∀ k < N, Q k (C (x - R k x)) = 0)
    (hnet : ∀ k < N, ‖R (k + 1) (Bk k)‖ ≤ ε)
    (hlift : ∀ k < N, 3 * ‖B - Bk k‖ ^ 2 ≤ ‖Q k (C x)‖ ^ 2)
    (hfix : x = t • P B) (hball : t * ‖B‖ ≤ M) :
    ‖x - t • B‖ ≤ t * ε / (1 - t * b * a) + (t * b * a) ^ N * M := by
  let d := fun k => t * ‖R k B‖
  have h0 : d 0 ≤ M := (mul_le_mul_of_nonneg_left
    (hR 0 (Nat.zero_le N) B) ht).trans hball
  have hstep : ∀ k < N, d (k + 1) ≤ t * ε + t * b * a * d k := by
    intro k hk
    have he : ‖R k x‖ ≤ d k := by
      rw [hfix, map_smul, hcomm k hk, norm_smul, Real.norm_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left (hP _) ht
    have hkill := hprefix k hk
    rw [map_sub, map_sub, sub_eq_zero] at hkill
    have hf : ‖Q k (C x)‖ ≤ a * d k := by
      rw [hkill]
      exact (hQ k hk _).trans ((hC _).trans (mul_le_mul_of_nonneg_left he ha))
    have hc : ‖B - Bk k‖ ≤ b * ‖Q k (C x)‖ := by
      refine le_of_sq_le_sq ?_ (mul_nonneg hb (norm_nonneg _))
      have hz := congrArg (fun z : ℝ => z * ‖Q k (C x)‖ ^ 2) hbudget
      linarith only [hz, hlift k hk]
    have htail := hc.trans (mul_le_mul_of_nonneg_left hf hb)
    have hnext : ‖R (k + 1) B‖ ≤ b * (a * d k) + ε := by
      have hsplit : R (k + 1) B =
          R (k + 1) (B - Bk k) + R (k + 1) (Bk k) := by
        rw [← map_add, sub_add_cancel]
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add
        ((hR (k + 1) hk _).trans htail) (hnet k hk))
    change t * ‖R (k + 1) B‖ ≤ _
    linarith only [mul_le_mul_of_nonneg_left hnext ht]
  have heq : ‖x - t • B‖ = d N := by
    rw [norm_sub_rev, hfix, ← smul_sub, norm_smul, Real.norm_of_nonneg ht, ← hlast]
  rw [heq]
  exact geometric_error _ _ _ _ _ (mul_nonneg ht hε)
    (mul_nonneg (mul_nonneg ht hb) ha) hcontract h0 hstep

/-- Removing the damping after the projected fixed-point estimate.
The loss proportional to ‖x‖ is harmless after normalizing the source. -/
theorem remove_damping (x B : E) (t α : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (h : ‖x - t • B‖ ≤ α) :
    ‖x - B‖ ≤ (1 - t) / t * ‖x‖ + α / t := by
  have hi : t • (x - B) = (x - t • B) - (1 - t) • x := by
    rw [smul_sub, sub_smul, one_smul, sub_sub_sub_cancel_left]
  have h1 := norm_sub_le (x - t • B) ((1 - t) • x)
  rw [← hi, norm_smul, Real.norm_of_nonneg ht.le,
    norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1)] at h1
  rw [div_mul_eq_mul_div, ← add_div]
  exact (le_div_iff₀ ht).mpr (by linarith only [h1, h])

end GaussianBlocks

#print axioms GaussianBlocks.geometric_error
#print axioms GaussianBlocks.row_energy
#print axioms GaussianBlocks.ball_estimate
#print axioms GaussianBlocks.terminal_defect
#print axioms GaussianBlocks.remove_damping

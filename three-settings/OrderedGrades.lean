import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped RealInnerProductSpace

/-!
# Three settings: a finite-scale ordering estimate

All spaces below are real inner product spaces (use the underlying real
space of a complex Hilbert space). These arguments start from the
conditional moment identities and the two approximate transfer tests
in the paper. They do not construct the Gaussian probability space.
-/

namespace OrderedGrades

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exact projection defect, for a self-adjoint real isometry C
   (in the application, conjugation times a unimodular field). -/
theorem projection_defect (C : E → E) (Y a : E)
    (hY : ‖Y‖ ^ 2 = 1) (ha : ⟪Y, a⟫ = ‖a‖ ^ 2)
    (his : ‖C a‖ = ‖a‖) (hadj : ⟪Y, C a⟫ = ⟪C Y, a⟫) :
    ‖Y - a + C a‖ ^ 2 =
      1 - 2 * ‖a‖ ^ 2 - 2 * ⟪a, C a⟫ + 2 * ⟪Y + C Y, a⟫ := by
  rw [norm_add_sq_real, norm_sub_sq_real, inner_sub_left,
      inner_add_left, hY, ha, his, hadj]
  ring

/-- The centered degree-two Gaussian witness w produces a quantitative
    loss in the projection p of the unit phase field F. -/
theorem phase_loss (F p w : E) (γ c : ℝ)
    (hF : ‖F‖ ^ 2 = 1) (hp : ⟪F, p⟫ = ‖p‖ ^ 2)
    (hw : ‖w‖ ^ 2 = 1 - γ ^ 2)
    (hm : ⟪F - p, w⟫ = c * (1 - γ ^ 2)) (hc : c ^ 2 = 1 / 2) :
    ‖p‖ ^ 2 ≤ (1 + γ ^ 2) / 2 := by
  have h := sq_nonneg ‖F - p - c • w‖
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, hm,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hw, hF, hp] at h
  linarith only [h, hc, congrArg (fun t : ℝ => t * γ ^ 2) hc]

/-- An ordered row tested against its own low-grade projection. -/
theorem row_bound (u v p w : E) (γ ε : ℝ)
    (hloss : ‖p‖ ^ 2 ≤ (1 + γ ^ 2) / 2)
    (hrow : ‖w‖ ^ 2 ≤ ‖p‖ ^ 2 * ‖v‖ ^ 2)
    (htest : ‖u‖ ^ 2 ≤ ⟪u, w⟫ + ε) :
    ‖u‖ ^ 2 ≤ ((1 + γ ^ 2) / 2) * ‖v‖ ^ 2 + 2 * ε := by
  have h := sq_nonneg ‖u - w‖
  rw [norm_sub_sq_real] at h
  linarith only [h, htest, hrow, mul_le_mul_of_nonneg_right hloss (sq_nonneg ‖v‖)]

/-- A single cut separates the input from both interfering colors.
    m(N) is the input energy strictly below grade N.
    u(N), v(N) are the two low parts through grade N. -/
theorem ordered_cut (m : ℕ → ℝ) (u v p q w z : ℕ → E) (τ ε : ℝ)
    (ht0 : 0 ≤ τ) (ht : τ ≤ 1) (hzero : m 0 = 0) (hpos : ∀ n, 0 ≤ m n)
    (hex : ∃ n, 1 - m (n + 1) ≤ τ)
    (hp : ∀ n, ‖p n‖ ^ 2 ≤ (1 + (m n) ^ 2) / 2)
    (hq : ∀ n, ‖q n‖ ^ 2 ≤ (1 + (m n) ^ 2) / 2)
    (hw : ∀ n, ‖w n‖ ^ 2 ≤ ‖p n‖ ^ 2 * ‖v n‖ ^ 2)
    (hz : ∀ n, ‖z n‖ ^ 2 ≤ ‖q n‖ ^ 2 * ‖u n‖ ^ 2)
    (hu : ∀ n, ‖u n‖ ^ 2 ≤ ⟪u n, w n⟫ + ε)
    (hv : ∀ n, ‖v n‖ ^ 2 ≤ ⟪v n, z n⟫ + ε) :
    ∃ N, 1 - m (N + 1) ≤ τ ∧ τ * (‖u N‖ ^ 2 + ‖v N‖ ^ 2) ≤ 8 * ε := by
  classical
  let N := Nat.find hex
  have hold : m N ≤ 1 - τ := by
    by_cases h : N = 0
    · rw [h, hzero]
      linarith
    · have hlt : N - 1 < N := Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.zero_lt_one
      have hh : ¬ 1 - m (N - 1 + 1) ≤ τ := Nat.find_min hex hlt
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h)] at hh
      linarith
  refine ⟨N, Nat.find_spec hex, ?_⟩
  have gap : τ ≤ 1 - m N ^ 2 := by
    have hmn : 0 ≤ 1 - m N := by linarith only [hold, ht0]
    linarith only [hold, mul_nonneg (hpos N) hmn]
  have x := row_bound _ _ _ _ _ _ (hp N) (hw N) (hu N)
  have y := row_bound _ _ _ _ _ _ (hq N) (hz N) (hv N)
  have z' := mul_le_mul_of_nonneg_right gap (add_nonneg (sq_nonneg ‖u N‖) (sq_nonneg ‖v N‖))
  linarith only [x, y, z']

/-- One rotation and its companion tag: constants are independent of grade. -/
theorem tag_bound (p h r s Y e d : ℝ)
    (hp : 0 ≤ p) (hh : 0 ≤ h) (hd : d ≤ 1)
    (hrot : p ≤ 2 * r + 2 * d * h) (htag : h ≤ Y + s + e) :
    p ^ 2 + h ^ 2 ≤ 8 * r ^ 2 + 27 * (Y ^ 2 + s ^ 2 + e ^ 2) := by
  have hm : p ≤ 2 * r + 2 * h := by
    linarith only [hrot, mul_le_mul_of_nonneg_right hd hh]
  have h1 : p ^ 2 ≤ 8 * r ^ 2 + 8 * h ^ 2 := by
    linarith only [pow_le_pow_left₀ hp hm 2, sq_nonneg (r - h)]
  have h2 : h ^ 2 ≤ 3 * (Y ^ 2 + s ^ 2 + e ^ 2) := by
    linarith only [pow_le_pow_left₀ hh htag 2, sq_nonneg (Y - s),
      sq_nonneg (Y - e), sq_nonneg (e - s)]
  linarith only [h1, h2]

/-- Quantitative version of the final absorption step. Here k is the
    small coefficient Cδ, e bounds tag error, and η is the total residual. -/
theorem absorb_tags (p₂ p₃ h₂ h₃ r₂ r₃ Y e d k η : ℝ)
    (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃) (hh₂ : 0 ≤ h₂) (hh₃ : 0 ≤ h₃)
    (hd : d ≤ 1) (hk : 0 ≤ k) (hsmall : k ≤ 1 / 108)
    (hrot₂ : p₂ ≤ 2 * r₂ + 2 * d * h₂)
    (hrot₃ : p₃ ≤ 2 * r₃ + 2 * d * h₃)
    (htag₂ : h₂ ≤ Y + r₃ + e) (htag₃ : h₃ ≤ Y + r₂ + e)
    (htotal : 2 * Y ^ 2 + r₂ ^ 2 + r₃ ^ 2 ≤
      η + Y ^ 2 + k * (p₂ ^ 2 + h₂ ^ 2 + p₃ ^ 2 + h₃ ^ 2)) :
    Y ^ 2 + r₂ ^ 2 + r₃ ^ 2 ≤ 2 * η + 108 * k * e ^ 2 := by
  have a := tag_bound _ _ _ _ _ _ _ hp₂ hh₂ hd hrot₂ htag₂
  have b := tag_bound _ _ _ _ _ _ _ hp₃ hh₃ hd hrot₃ htag₃
  have h : p₂ ^ 2 + h₂ ^ 2 + p₃ ^ 2 + h₃ ^ 2 ≤
      54 * (Y ^ 2 + r₂ ^ 2 + r₃ ^ 2 + e ^ 2) := by
    linarith only [a, b, sq_nonneg r₂, sq_nonneg r₃]
  have hpos := add_nonneg (add_nonneg (sq_nonneg Y) (sq_nonneg r₂)) (sq_nonneg r₃)
  linarith only [htotal, mul_le_mul_of_nonneg_left h hk,
    mul_le_mul_of_nonneg_right hsmall hpos]

end OrderedGrades

#print axioms OrderedGrades.projection_defect
#print axioms OrderedGrades.phase_loss
#print axioms OrderedGrades.row_bound
#print axioms OrderedGrades.ordered_cut
#print axioms OrderedGrades.tag_bound
#print axioms OrderedGrades.absorb_tags

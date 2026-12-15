import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The four signed harmonics in the Pauli correction

Pointwise complex algebra. The coordinate z lies on the unit circle,
so conj z = z⁻¹. The four coefficients are ordered by -2, -1, 1, 2;
the constant terms are the two unmodified fields. Nothing here assumes
a positive lower bound on either field.
-/

open ComplexConjugate

namespace LaurentCorrection

noncomputable section

/-- The nonconstant terms of a Laurent polynomial of bandwidth two. -/
structure Slots where
  m2 : ℂ
  m1 : ℂ
  p1 : ℂ
  p2 : ℂ

def Slots.eval (s : Slots) (z : ℂ) : ℂ :=
  s.m2 * (conj z)^2 + s.m1 * conj z + s.p1 * z + s.p2 * z^2

def Slots.power (s : Slots) : ℝ :=
  ‖s.m2‖^2 + ‖s.m1‖^2 + ‖s.p1‖^2 + ‖s.p2‖^2

def Slots.reverse (s : Slots) : Slots := ⟨s.p2, s.p1, s.m1, s.m2⟩

lemma Slots.reverse_eval (s : Slots) (z : ℂ) :
    s.reverse.eval z = s.eval (conj z) := by
  simp only [Slots.reverse, Slots.eval, Complex.conj_conj]
  ring

def left (a b α β : ℂ) (d : ℝ) : Slots :=
  ⟨0, a * β, a * α + d * b, d * α⟩

def right (a b α β : ℂ) (d : ℝ) : Slots :=
  ⟨d * β, conj a * β + d * b, conj a * α, 0⟩

def factorA (a : ℂ) (d : ℝ) (z : ℂ) : ℂ := a + d * z

def factorB (b α β z : ℂ) : ℂ := b + α * z + β * conj z

lemma unit_mul_conj (z : ℂ) (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  simp

/-- These two identities identify the constant coefficient and all
nonzero harmonics, with no phase or sign restrictions on the data. -/
theorem expand_left (a b α β : ℂ) (d : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    a * b + d * β + (left a b α β d).eval z =
      factorA a d z * factorB b α β z := by
  have h := unit_mul_conj z hz
  unfold left Slots.eval factorA factorB
  dsimp only
  calc
    _ = (a + d * z) * (b + α * z + β * conj z) +
          d * β * (1 - z * conj z) := by ring
    _ = _ := by rw [h]; ring

theorem expand_right (a b α β : ℂ) (d : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    conj a * b + d * α + (right a b α β d).eval z =
      conj (factorA a d z) * factorB b α β z := by
  have h := unit_mul_conj z hz
  unfold right Slots.eval factorA factorB
  simp only [map_add, map_mul, Complex.conj_ofReal]
  calc
    _ = (conj a + d * conj z) * (b + α * z + β * conj z) +
          d * α * (1 - z * conj z) := by ring
    _ = _ := by rw [h]; ring

private lemma power_embed (z : ℂ) : (↑(‖z‖^2) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The zero-frequency identity for the signed intensity, proved
directly by polynomial arithmetic rather than an integral argument. -/
theorem power_identity (a b α β : ℂ) (d : ℝ) :
    (left a b α β d).power - (right a b α β d).power =
    ‖conj a * b + d * α‖^2 - ‖a * b + d * β‖^2 := by
  apply Complex.ofReal_inj.mp
  simp only [left, right, Slots.power, Complex.ofReal_add, Complex.ofReal_sub,
    power_embed, map_add, map_mul, map_zero, Complex.conj_ofReal, Complex.conj_conj]
  ring

/-- Plus and minus correction coefficients. -/
def alpha (g a b : ℂ) (d : ℝ) : ℂ := (g - conj a * b) / d
def beta (f a b : ℂ) (d : ℝ) : ℂ := (f - a * b) / d

lemma restore_left (f a b : ℂ) (d : ℝ) (hd : d ≠ 0) :
    a * b + d * beta f a b d = f := by
  unfold beta
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd)]
  ring

lemma restore_right (g a b : ℂ) (d : ℝ) (hd : d ≠ 0) :
    conj a * b + d * alpha g a b d = g := by
  unfold alpha
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd)]
  ring

def positive (f g a b : ℂ) (d : ℝ) : Slots :=
  left a b (alpha g a b d) (beta f a b d) d

def negative (f g a b : ℂ) (d : ℝ) : Slots :=
  right a b (alpha g a b d) (beta f a b d) d

/-- Exact pointwise modulus agreement and exact signed packet power
for every input, every provisional factorization and nonzero real d. -/
theorem correct (f g a b : ℂ) (d : ℝ) (hd : d ≠ 0) :
    (∀ z : ℂ, ‖z‖ = 1 →
      ‖f + (positive f g a b d).eval z‖ =
      ‖g + (negative f g a b d).eval z‖) ∧
      (positive f g a b d).power - (negative f g a b d).power =
        ‖g‖^2 - ‖f‖^2 := by
  let α := alpha g a b d
  let β := beta f a b d
  have hf : a * b + d * β = f := restore_left f a b d hd
  have hg : conj a * b + d * α = g := restore_right g a b d hd
  constructor
  · intro z hz
    have hF := expand_left a b α β d z hz
    have hG := expand_right a b α β d z hz
    rw [hf] at hF
    rw [hg] at hG
    change ‖f + (left a b α β d).eval z‖ = ‖g + (right a b α β d).eval z‖
    rw [hF, hG, norm_mul, norm_mul, Complex.norm_conj]
  · have hp := power_identity a b α β d
    rw [hf, hg] at hp
    exact hp

/-- A taper may attain zero wherever the provisional products already
give the two fields. This version includes those points. -/
theorem correct_or_cutoff (f g a b : ℂ) (d : ℝ)
    (h : d = 0 → f = a * b ∧ g = conj a * b) :
    (∀ z : ℂ, ‖z‖ = 1 →
      ‖f + (positive f g a b d).eval z‖ =
      ‖g + (negative f g a b d).eval z‖) ∧
      (positive f g a b d).power - (negative f g a b d).power =
        ‖g‖^2 - ‖f‖^2 := by
  by_cases hd : d = 0
  · obtain ⟨hf, hg⟩ := h hd
    subst d f g
    simp [positive, negative, left, right, alpha, beta, Slots.eval,
      Slots.power]
  · exact correct f g a b d hd

def Slots.Bounded (s : Slots) (M : ℝ) : Prop :=
  ‖s.m2‖ ≤ M ∧ ‖s.m1‖ ≤ M ∧ ‖s.p1‖ ≤ M ∧ ‖s.p2‖ ≤ M

/-- Each nonconstant coefficient is small if the two factorization
errors are small relative to the real guard. No division by a signal
value or a provisional factor occurs. -/
theorem coefficient_bound (f g a b : ℂ) (d t : ℝ) (ht : 0 ≤ t)
    (hf : ‖f - a * b‖ ≤ t * ‖d‖)
    (hg : ‖g - conj a * b‖ ≤ t * ‖d‖) :
    let M := ‖a‖ * t + ‖d‖ * ‖b‖ + ‖d‖ * t
    (positive f g a b d).Bounded M ∧ (negative f g a b d).Bounded M := by
  let M := ‖a‖ * t + ‖d‖ * ‖b‖ + ‖d‖ * t
  have hα : ‖alpha g a b d‖ ≤ t := by
    rw [alpha, norm_div, Complex.norm_real]
    exact div_le_of_le_mul₀ (norm_nonneg _) ht hg
  have hβ : ‖beta f a b d‖ ≤ t := by
    rw [beta, norm_div, Complex.norm_real]
    exact div_le_of_le_mul₀ (norm_nonneg _) ht hf
  have hA : 0 ≤ ‖a‖ * t := mul_nonneg (norm_nonneg _) ht
  have hB : 0 ≤ ‖d‖ * ‖b‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hD : 0 ≤ ‖d‖ * t := mul_nonneg (norm_nonneg _) ht
  have h0 : ‖(0 : ℂ)‖ ≤ M := by
    rw [norm_zero]
    exact add_nonneg (add_nonneg hA hB) hD
  have hsmall (v : ℂ) (hv : ‖v‖ ≤ t) : ‖(d : ℂ) * v‖ ≤ M := by
    rw [norm_mul, Complex.norm_real]
    exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans
      (le_add_of_nonneg_left (add_nonneg hA hB))
  have hprod (u v : ℂ) (hu : ‖u‖ = ‖a‖) (hv : ‖v‖ ≤ t) :
      ‖u * v‖ ≤ ‖a‖ * t := by
    rw [norm_mul, hu]
    exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)
  have hsingle (u v : ℂ) (hu : ‖u‖ = ‖a‖) (hv : ‖v‖ ≤ t) :
      ‖u * v‖ ≤ M :=
    (hprod u v hu hv).trans ((le_add_of_nonneg_right hB).trans
      (le_add_of_nonneg_right hD))
  have hsum (u v : ℂ) (hu : ‖u‖ = ‖a‖) (hv : ‖v‖ ≤ t) :
      ‖u * v + d * b‖ ≤ M := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul (d : ℂ) b, Complex.norm_real]
    exact (add_le_add (hprod u v hu hv) le_rfl).trans
      (le_add_of_nonneg_right hD)
  exact ⟨⟨h0, hsingle _ _ rfl hβ, hsum _ _ rfl hα, hsmall _ hα⟩,
    ⟨hsmall _ hβ, hsum _ _ (Complex.norm_conj a) hβ,
      hsingle _ _ (Complex.norm_conj a) hα, h0⟩⟩

/-- If the background fields swap, the two corrected fields swap
after reflection of the phase. -/
theorem reflection (f g a b : ℂ) (d : ℝ) :
    positive g f (conj a) b d = (negative f g a b d).reverse ∧
    negative g f (conj a) b d = (positive f g a b d).reverse := by
  simp only [positive, negative, left, right, alpha, beta,
    Slots.reverse, Complex.conj_conj, and_self]

end
end LaurentCorrection


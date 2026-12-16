import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators

/-!
# Magnetic current, covariance and signed zeros

The two Hilbert vectors S and B represent the phase gradient and (y,x)
with the probability density |ψ_n|² in the inner product. W is π times
the total signed lower-level density at the zeros. The analytic
hypotheses (moments, Stokes identity, and ground-state pairing in the
equality case) are not proved in this file. The ladder identity is a
finite telescoping step at a fixed point.
-/
noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace MagneticCurrent

theorem stream (n : ℕ) (D L : ℕ → ℂ)
    (h0 : L 0 = 0) (ladder : ∀ j, D j = L j - L (j+1)) :
    Complex.I * (D n + 2 * ∑ j ∈ range n, D j) =
    Complex.I * D n - 2 * Complex.I * L n := by
  have h : ∑ j ∈ range n, D j = -L n := by
    have hs := sum_range_sub L n
    rw [h0, sub_zero] at hs
    conv_rhs => rw [← hs]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [ladder, neg_sub]
  rw [h]
  ring

theorem determinant (p q r t u v : ℝ) (symp : p*t-q*r = 1) :
    (p^2*u+q^2*v)*(r^2*u+t^2*v)-(p*r*u+q*t*v)^2 = u*v := by
  calc
    _ = (p*t-q*r)^2 * (u*v) := by ring
    _ = _ := by rw [symp, one_pow, one_mul]

theorem covariance (a b c u v l : ℝ)
    (norm : a*c-b^2 = u*v)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (tr : a+c ≤ 2*l) :
    u*v ≤ l^2 := by
  rw [← norm]
  have k : 0 ≤ (2*l-a-c)*(2*l+a+c) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [sq_nonneg (a-c), sq_nonneg b]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem residual (S B : E) (u v l W : ℝ)
    (mom₁ : 2 * ⟪S,B⟫ = u-v)
    (mom₂ : 2 * ‖B‖^2 = u+v+2*l)
    (stokes : 2 * ‖S‖^2 - (u+v-2*l) = -4*W) :
    ‖(u+v+2*l) • S - (u-v) • B‖^2 =
      2*(u+v+2*l)*(u*v-l^2-W*(u+v+2*l)) := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm S B, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hs : ‖S‖^2 = (u+v-2*l-4*W)/2 := by linarith
  have hb : ‖B‖^2 = (u+v+2*l)/2 := by linarith
  have hm : ⟪S,B⟫ = (u-v)/2 := by linarith
  rw [hs, hb, hm]
  ring

/-- Pairing the transformed eigen-equation with its ground state
produces an impossible equality if the residual vanishes. -/
theorem charge_bound (S B : E) (u v l W : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (level : 1/2 < l)
    (mom₁ : 2 * ⟪S,B⟫ = u-v)
    (mom₂ : 2 * ‖B‖^2 = u+v+2*l)
    (stokes : 2 * ‖S‖^2 - (u+v-2*l) = -4*W)
    (ground : ∀ k : ℝ, -1 < k → k < 1 → S = k • B →
       ∃ t : ℝ, 0 < t ∧ (4*l)*t = ((1-k)+(1+k))*t) :
    W < (u*v-l^2)/(u+v+2*l) := by
  have ht : 0 < u+v+2*l := by linarith
  have hne : (u+v+2*l) • S - (u-v) • B ≠ 0 := by
    intro he
    have hsb : S = ((u-v)/(u+v+2*l)) • B := by
      have g := congrArg (fun x : E => (u+v+2*l)⁻¹ • x) (sub_eq_zero.mp he)
      rw [inv_smul_smul₀ ht.ne', smul_smul, ← div_eq_inv_mul] at g
      exact g
    obtain ⟨t, hpos, eq⟩ := ground _ ((lt_div_iff₀ ht).2 (by linarith))
       ((div_lt_iff₀ ht).2 (by linarith)) hsb
    nlinarith [mul_pos (show 0 < 4*l-2 by linarith) hpos]
  have pos := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
  rw [residual S B u v l W mom₁ mom₂ stokes] at pos
  apply (lt_div_iff₀ ht).2
  exact sub_pos.mp (pos_of_mul_pos_right pos (by linarith))

theorem both_signs {ι : Type*} [Fintype ι] (d w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (zero : ∑ i, d i = 0)
    (neg : ∑ i, d i * w i < 0) :
    (∃ i, d i < 0) ∧ (∃ j, 0 < d j) := by
  have ex : ∃ i, d i < 0 := by
    by_contra h
    push Not at h
    exact (not_lt_of_ge (sum_nonneg (fun i _ => mul_nonneg (h i) (hw i)))) neg
  refine ⟨ex, ?_⟩
  obtain ⟨i, hi⟩ := ex
  by_contra h
  push Not at h
  exact (not_lt_of_ge zero.ge) (sum_neg' (fun j _ => h j) ⟨i, mem_univ _, hi⟩)

/-- The signed pair conclusion with the normalized covariance,
ladder-integrated Stokes relation, level and pairing as hypotheses.
Weights w include the factor π. An empty index type is not excluded
in advance; it is ruled out by the conclusion. -/
theorem signed_pair {ι : Type*} [Fintype ι] (d w : ι → ℝ)
    (S B : E) (u v l a b c : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (level : 1/2 < l)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (tr : a+c ≤ 2*l)
    (invar : a*c-b^2 = u*v)
    (mom₁ : 2 * ⟪S,B⟫ = u-v)
    (mom₂ : 2 * ‖B‖^2 = u+v+2*l)
    (stokes : 2 * ‖S‖^2 - (u+v-2*l) = -4*(∑ i, d i * w i))
    (ground : ∀ k : ℝ, -1 < k → k < 1 → S = k • B →
       ∃ t : ℝ, 0 < t ∧ (4*l)*t = ((1-k)+(1+k))*t)
    (hw : ∀ i, 0 ≤ w i) (zero : ∑ i, d i = 0) :
    (∃ i, d i < 0) ∧ (∃ j, 0 < d j) := by
  apply both_signs d w hw zero
  have bound := charge_bound S B u v l _ hu hv level mom₁ mom₂ stokes ground
  have cap := covariance a b c u v l invar ha hc tr
  exact lt_of_lt_of_le bound (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr cap) (by linarith))

#print axioms signed_pair
#print axioms stream
#print axioms determinant
#print axioms covariance
#print axioms residual
#print axioms charge_bound
#print axioms both_signs

end MagneticCurrent

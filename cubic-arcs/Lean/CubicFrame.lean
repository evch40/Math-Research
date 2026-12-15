import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

noncomputable section
open Finset Module
open scoped ComplexConjugate
namespace CubicArcs

/-!
Finite jet algebra for the cubic normal form. The signed product is conjugate
linear in the first slot. We do not assume that the form is positive or even
nondegenerate. The analytic input producing the Gram data is not formalized.
-/

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

structure Form (E : Type*) [AddCommGroup E] [Module ℂ E] where
  h : E → E → ℂ
  sym : ∀ u v, h u v = conj (h v u)
  add : ∀ u v w, h u (v+w) = h u v + h u w
  mul : ∀ (z : ℂ) u v, h u (z • v) = z * h u v

variable (J : Form E)

theorem Form.zero (u : E) : J.h u 0 = 0 := by
  simpa using J.mul 0 u u

theorem Form.left_add (u v w : E) : J.h (v+w) u = J.h v u + J.h w u := by
  rw [J.sym (v+w), J.add, map_add, ← J.sym, ← J.sym]

theorem Form.left_mul (z : ℂ) (u v : E) : J.h (z • v) u = conj z * J.h v u := by
  rw [J.sym (z • v), J.mul, map_mul, ← J.sym]

/-- Normalized diagonal jet, with V = [w,w], after removing the affine twist. -/
structure Gram (u v w : E) (V : ℝ) : Prop where
  uu : J.h u u = 0
  uv : J.h u v = 0
  uw : J.h u w = -1
  vv : J.h v v = 1
  vw : J.h v w = 0
  ww : J.h w w = V

variable {J : Form E} {u v w : E} {V : ℝ}

/-- Removing the quadratic phase subtracts exactly three times its slope
from the imaginary first/second jet pairing. The arbitrary coefficient z
absorbs the second derivative of the phase and its squared first derivative. -/
theorem phase (h0 : J.h u u = 0) (h1 : J.h u v = 0)
    (h2 : J.h u w = -1) (h3 : J.h v v = 1)
    (t : ℝ) (z : ℂ) :
    J.h (v + (-Complex.I * (t:ℂ)) • u)
      (w + (-2 * Complex.I * (t:ℂ)) • v + z • u)
      = J.h v w - 3 * Complex.I * (t:ℂ) := by
  have hvu : J.h v u = 0 := by rw [J.sym, h1, map_zero]
  simp only [J.left_add, J.left_mul, J.add, J.mul, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, h0, h1, h2, h3, hvu]
  ring

theorem Gram.triangular (H : Gram J u v w V) (a b c : ℂ)
    (ha : a • u + b • v + c • w = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hvu : J.h v u = 0 := by rw [J.sym, H.uv, map_zero]
  have hwu : J.h w u = -1 := by rw [J.sym, H.uw, map_neg, map_one]
  have test (x : E) : a * J.h x u + b * J.h x v + c * J.h x w = 0 := by
    rw [← J.mul, ← J.mul, ← J.mul, ← J.add, ← J.add, ha, J.zero]
  have hc : c = 0 := by simpa [H.uu, H.uv, H.uw] using test u
  have hb : b = 0 := by simpa [hvu, H.vv, hc] using test v
  have h : a = 0 := by simpa [hwu, hb, hc] using test w
  exact ⟨h,hb,hc⟩

theorem Gram.independent (H : Gram J u v w V) :
    LinearIndependent ℂ ![u,v,w] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_three] at hg
  have h := H.triangular (g 0) (g 1) (g 2) hg
  have : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases this with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

variable [FiniteDimensional ℂ E]

theorem Gram.frame (H : Gram J u v w V) (hd : finrank ℂ E ≤ 3) :
    finrank ℂ E = 3 ∧ Submodule.span ℂ (Set.range ![u,v,w]) = ⊤ := by
  have h : 3 ≤ finrank ℂ E := by simpa using H.independent.fintype_card_le_finrank
  exact ⟨le_antisymm hd h, Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_eq_card H.independent, le_antisymm hd h, Fintype.card_fin])⟩

/-- Reconstruct the vector from its three measured pairings in the moving frame. -/
theorem Gram.resolve (H : Gram J u v w V) (hd : finrank ℂ E ≤ 3)
    (x : E) : x =
    (-J.h w x - (V:ℂ) * J.h u x) • u + (J.h v x) • v + (-J.h u x) • w := by
  have hmem : x ∈ Submodule.span ℂ (Set.range ![u,v,w]) := by
    rw [(H.frame hd).2]; exact Submodule.mem_top
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  rw [Fin.sum_univ_three] at hg
  change g 0 • u + g 1 • v + g 2 • w = x at hg
  have hvu : J.h v u = 0 := by rw [J.sym, H.uv, map_zero]
  have hwu : J.h w u = -1 := by rw [J.sym, H.uw, map_neg, map_one]
  have hwv : J.h w v = 0 := by rw [J.sym, H.vw, map_zero]
  rw [← hg]
  simp only [J.add, J.mul, H.uu, H.uv, H.uw, H.vv, H.vw, H.ww, hvu, hwu, hwv]
  congr 3 <;> ring

/-- Differentiating the last column of the Gram identity suffices to force the ODE.
The derivative jet is x, while d is the real derivative of V. -/
theorem Gram.cubic (H : Gram J u v w V) (hd : finrank ℂ E ≤ 3)
    {x : E} {d : ℝ}
    (d0 : J.h v w + J.h u x = 0)
    (d1 : J.h w w + J.h v x = 0)
    (d2 : J.h x w + J.h w x = (d:ℂ)) :
    x = (-(d:ℂ)/2 - Complex.I * ((J.h w x).im:ℂ)) • u + (-(V:ℂ)) • v := by
  have hu : J.h u x = 0 := by simpa [H.vw] using d0
  have hv : J.h v x = -(V:ℂ) := by rw [H.ww, add_comm] at d1; exact eq_neg_of_add_eq_zero_left d1
  have hw : J.h w x = (d:ℂ)/2 + Complex.I * ((J.h w x).im:ℂ) := by
    rw [add_comm, J.sym x w, Complex.add_conj] at d2
    rw [← d2, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination -(Complex.re_add_im (J.h w x))
  have h := H.resolve hd x
  rw [hu, hv, hw, mul_zero, sub_zero, neg_zero, zero_smul, add_zero] at h
  rw [neg_div, sub_eq_add_neg, ← neg_add]
  exact h

/-- For real principal coefficients the leading WKB diagonal correction is
exactly -1 in every simple root direction. Here the middle coordinate in
the eigenvector and the eigenrow both equal iμ. -/
theorem wkb (v μ : ℝ) (hd : v - 3*μ^2 ≠ 0) :
    let a₀ := Complex.I * (μ:ℂ)
    ((v:ℂ)-μ^2 + a₀*a₀ - μ^2) ≠ 0 ∧
    (a₀*(-a₀) + (-(v:ℂ) + 2*μ^2)) /
      ((v:ℂ)-μ^2 + a₀*a₀ - μ^2) = -1 := by
  dsimp
  have h : Complex.I * (μ:ℂ) * (Complex.I * (μ:ℂ)) = -(μ:ℂ)^2 := by
    rw [mul_mul_mul_comm, Complex.I_mul_I]; ring
  have h₀ : (v:ℂ) - μ^2 + Complex.I * μ * (Complex.I * μ) - μ^2 ≠ 0 := by
    rw [h]
    have e : (v:ℂ) - μ^2 + -(μ:ℂ)^2 - μ^2 = ((v - 3*μ^2 : ℝ):ℂ) := by
      push_cast; ring
    rw [e]; exact_mod_cast hd
  refine ⟨h₀, (div_eq_iff h₀).2 ?_⟩
  rw [mul_neg, h]
  ring

#print axioms phase
#print axioms Gram.frame
#print axioms Gram.resolve
#print axioms Gram.cubic
#print axioms wkb

end CubicArcs

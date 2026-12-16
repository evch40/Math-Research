import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators

/-!
# Two binary homodyne settings: finite algebra of the witness

The symmetric trilinear form is the third differential of a real or imaginary
log-amplitude at a fixed point. The polarization argument below works in an
arbitrary real vector space with a finite ordered spanning list. The score
lemmas take event inequalities as inputs; in particular they do not derive
the Gaussian density or strip estimates from the measurement model.
-/

namespace BinaryWitness
open Finset
noncomputable section

variable {E J : Type*} [AddCommGroup E] [Module ℝ E] (T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
theorem pair_coefficients (x y : E)
    (sym₁ : ∀ x y z : E, T x y z = T y x z)
    (sym₂ : ∀ x y z : E, T x y z = T x z y)
    (a : T x x x = 0) (b : T y y y = 0)
    (p : T (x+y) (x+y) (x+y) = 0)
    (n : T (x-y) (x-y) (x-y) = 0) :
    T x x y = 0 ∧ T y y x = 0 := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at p n
  constructor <;> linarith [sym₁ x y x, sym₁ x y y, sym₂ x x y, sym₂ y y x]

theorem mixed_coefficient (x y z : E)
    (sym₁ : ∀ x y z : E, T x y z = T y x z)
    (sym₂ : ∀ x y z : E, T x y z = T x z y)
    (a : T x x x = 0) (b : T y y y = 0) (c : T z z z = 0)
    (d : T (x+y) (x+y) (x+y) = 0)
    (e : T (x+z) (x+z) (x+z) = 0)
    (f : T (y+z) (y+z) (y+z) = 0)
    (g : T (x+y+z) (x+y+z) (x+y+z) = 0) :
    T x y z = 0 := by
  simp only [map_add, LinearMap.add_apply] at d e f g
  linarith [sym₁ x y z, sym₁ y z x, sym₁ z x y, sym₂ x y z, sym₂ y z x]

theorem cube_spanning [Fintype J] [LinearOrder J] (v : J → E)
    (spans : ∀ x : E, ∃ a : J → ℝ, x = ∑ i, a i • v i)
    (s : ∀ x y z : E, T x y z = T y x z)
    (t : ∀ x y z : E, T x y z = T x z y)
    (one : ∀ i, T (v i) (v i) (v i) = 0)
    (add : ∀ i j, i < j → T (v i+v j) (v i+v j) (v i+v j) = 0)
    (sub : ∀ i j, i < j → T (v i-v j) (v i-v j) (v i-v j) = 0)
    (three : ∀ i j k, i < j → j < k →
      T (v i+v j+v k) (v i+v j+v k) (v i+v j+v k) = 0) :
    T = 0 := by
  have pair (i j : J) : T (v i) (v i) (v j) = 0 := by
    rcases lt_trichotomy i j with h|h|h
    · exact (pair_coefficients T _ _ s t (one i) (one j)
        (add i j h) (sub i j h)).1
    · subst j; exact one i
    · exact (pair_coefficients T _ _ s t (one j) (one i)
        (add j i h) (sub j i h)).2
  have sorted (i j k : J) (h : i ≤ j) (l : j ≤ k) :
      T (v i) (v j) (v k) = 0 := by
    rcases h.eq_or_lt with rfl|h
    · exact pair i k
    rcases l.eq_or_lt with rfl|l
    · rw [s, t]; exact pair j i
    exact mixed_coefficient T _ _ _ s t (one i) (one j) (one k)
      (add i j h) (add i k (lt_trans h l)) (add j k l) (three i j k h l)
  have last (i j k : J) (h : i ≤ j) : T (v i) (v j) (v k) = 0 := by
    rcases le_total j k with l|l
    · exact sorted i j k h l
    rw [t]
    rcases le_total i k with m|m
    · exact sorted i k j m l
    rw [s]; exact sorted k i j m h
  have all (i j k : J) : T (v i) (v j) (v k) = 0 := by
    rcases le_total i j with h|h
    · exact last i j k h
    rw [s]; exact last j i k h
  ext x y z
  obtain ⟨a, rfl⟩ := spans x
  obtain ⟨b, rfl⟩ := spans y
  obtain ⟨c, rfl⟩ := spans z
  simp [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, all]

/-- The three cases for a Gaussian component. The scalars x, y are tail
probabilities, p is the X-bit probability and b is the threshold. -/
theorem component_bound (x y p b : ℝ)
    (hb : 0 < b) (hy : 0 ≤ y) (hp : 0 ≤ p)
    (box : x ≤ 1/2 → y ≤ 1/2 → b ≤ p)
    (dither : y ≤ 1/2 → 4*b*x - b/8 ≤ p) :
    b ≤ p + 2*b*y := by
  rcases le_or_gt y (1/2) with Y | Y
  · rcases le_or_gt x (1/2) with X | X
    · nlinarith [box X Y]
    · nlinarith [dither Y]
  nlinarith

theorem mixture_bound [Fintype J] (w p y : J → ℝ) (b : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (each : ∀ i, b ≤ p i + 2*b*y i) :
    b ≤ ∑ i, w i * p i + 2*b*(∑ i, w i * y i) := by
  calc
    b = ∑ i, w i * b := by rw [← sum_mul, hw', one_mul]
    _ ≤ ∑ i, w i * (p i + 2*b*y i) := by
      exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (each i) (hw i))
    _ = _ := by simp only [mul_add, sum_add_distrib, mul_sum, mul_assoc, mul_left_comm]

theorem target_gap (rare far shell x y p b : ℝ)
    (hb : 0 < b) (hx : x ≤ 1/64) (hy : y ≤ 1/64)
    (hr : rare ≤ b/8) (hf : far ≤ b/8)
    (hs : shell ≤ 4*b*x + b/8) (hp : p ≤ rare + far + shell) :
    p + 2*b*y < b/2 := by
  nlinarith

#print axioms pair_coefficients
#print axioms mixed_coefficient
#print axioms cube_spanning
#print axioms component_bound
#print axioms mixture_bound
#print axioms target_gap
end
end BinaryWitness

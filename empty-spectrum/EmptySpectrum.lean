import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
A symmetric (indeed diagonal) antilinear coefficient need not imply a
nonempty spectrum. This verifies the concrete counterexample, including
bijectivity of every shift, without assuming any classification result.
-/

noncomputable section
namespace EmptySpectrum
open Matrix Complex
open scoped ComplexConjugate

abbrev V := Fin 4 → ℂ
abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

def A : Mat := !![0,1,0,1; -1,0,-1,0; 0,-1,0,-1; 1,0,1,0]
def B : Mat := !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,-1]

theorem diagonal : B = Matrix.diagonal ![(1:ℂ),1,-1,-1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [B]

theorem symmetric : Bᵀ = B := by
  rw [diagonal, Matrix.diagonal_transpose]

theorem nilpotent : A * A = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [A, Matrix.mul_apply, Fin.sum_univ_four]

def shift (M N : Mat) (z : ℂ) : V →ₗ[ℝ] V where
  toFun x := M *ᵥ x + N *ᵥ star x - z • x
  map_add' x y := by
    simp only [mulVec_add, star_add, smul_add]; abel
  map_smul' c x := by
    simp [star_smul, mulVec_smul, smul_add, smul_sub, smul_comm z c]

lemma no_pair (t a b : ℂ)
    (h : t * conj a = 2 * b) (k : t * conj b = -2 * a) :
    a = 0 ∧ b = 0 := by
  have hc := congrArg (conj : ℂ → ℂ) h
  simp only [map_mul, starRingEnd_self_apply, map_ofNat] at hc
  have hz : (t * conj t + 4) * a = 0 := by linear_combination t * hc + 2 * k
  have ht : t * conj t + 4 ≠ 0 := by
    rw [Complex.mul_conj]
    have hr : normSq t + 4 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (normSq_nonneg t) (by norm_num))
    simpa using (Complex.ofReal_ne_zero.mpr hr)
  have ha := (mul_eq_zero.mp hz).resolve_left ht
  simp [ha] at h
  exact ⟨ha,h⟩

theorem kernel (z : ℂ) (x : V) (h : shift A B z x = 0) : x = 0 := by
  change A *ᵥ x + B *ᵥ star x - z • x = 0 at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [A, B, dotProduct, Fin.sum_univ_four] at h0 h1 h2 h3
  have h4 : conj (x 0 - x 2) = z * (x 0 + x 2) := by
    rw [map_sub]; linear_combination h0 + h2
  have h5 : conj (x 1 - x 3) = z * (x 1 + x 3) := by
    rw [map_sub]; linear_combination h1 + h3
  have h6 := congrArg (conj : ℂ → ℂ) h4
  have h7 := congrArg (conj : ℂ → ℂ) h5
  simp only [starRingEnd_self_apply, map_mul] at h6 h7
  have h8 : (z * conj z - 1) * conj (x 0 + x 2) = 2 * (x 1 + x 3) := by
    rw [map_add] at h6 ⊢
    linear_combination -h0 + h2 - z * h6
  have h9 : (z * conj z - 1) * conj (x 1 + x 3) = -2 * (x 0 + x 2) := by
    rw [map_add] at h7 ⊢
    linear_combination -h1 + h3 - z * h7
  obtain ⟨hp,hq⟩ := no_pair _ _ _ h8 h9
  simp [hp] at h6
  simp [hq] at h7
  funext i
  fin_cases i <;> simp
  · linear_combination hp / 2 + h6 / 2
  · linear_combination hq / 2 + h7 / 2
  · linear_combination hp / 2 - h6 / 2
  · linear_combination hq / 2 - h7 / 2

theorem bijective (z : ℂ) : Function.Bijective (shift A B z) := by
  have hi : Function.Injective (shift A B z) := by
    intro x y h
    apply sub_eq_zero.mp
    apply kernel z
    rw [map_sub, h, sub_self]
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

def spectrum (M N : Mat) : Set ℂ := {z | ¬ Function.Bijective (shift M N z)}

theorem empty : spectrum A B = ∅ := by
  ext z; simp [spectrum, bijective]

/-- The same example with antilinear coefficient exactly the identity. -/
def C : Mat := !![0,1,0,I; -1,0,-I,0; 0,I,0,-1; -I,0,1,0]
def phase (x : V) : V := fun i => if i.val < 2 then x i else I * x i

theorem intertwine (z : ℂ) (x : V) :
    shift A B z (phase x) = phase (shift C 1 z x) := by
  funext i
  change (A *ᵥ phase x + B *ᵥ star (phase x) - z • phase x) i =
    phase (C *ᵥ x + (1:Mat) *ᵥ star x - z • x) i
  have hs : star x = (fun i => conj (x i)) := rfl
  rw [Matrix.one_mulVec, hs]
  fin_cases i <;> simp [phase, A, B, C, dotProduct, Fin.sum_univ_four]
  all_goals first | rfl | (ring_nf; simp [Complex.I_sq, Matrix.vecHead, Matrix.vecTail]; ring)

theorem phase_zero (x : V) (h : phase x = 0) : x = 0 := by
  funext i
  have q := congrFun h i
  fin_cases i <;> simpa [phase] using q

theorem identity_empty : spectrum C 1 = ∅ := by
  ext z
  suffices hh : Function.Bijective (shift C 1 z) by simp [spectrum, hh]
  have hi : Function.Injective (shift C 1 z) := by
    intro x y h
    apply sub_eq_zero.mp
    apply phase_zero
    apply kernel z
    rw [intertwine, map_sub, h, sub_self]
    funext i; fin_cases i <;> simp [phase]
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

/-- The linear part alone cannot be diagonalized, even by a nonunitary
change of basis. This excludes normality in the circlet convention. -/
theorem not_diagonalizable (U W : Mat) (d : V) (h : U * W = 1) :
    W * A * U ≠ Matrix.diagonal d := by
  intro hd
  have h2 : Matrix.diagonal d * Matrix.diagonal d = 0 := by
    rw [← hd]
    calc
      _ = W * A * (U * W) * A * U := by simp only [mul_assoc]
      _ = 0 := by rw [h, mul_one, mul_assoc W A A, nilpotent, mul_zero, zero_mul]
  have hz : d = 0 := by
    funext i
    have hi := congrArg (fun M : Mat => M i i) h2
    simpa using hi
  have ha : A = 0 := by
    calc
      A = U * (W * A * U) * W := by
        rw [← mul_assoc U, ← mul_assoc U, h, one_mul, mul_assoc, h, mul_one]
      _ = 0 := by simp [hd, hz]
  have hi := congrArg (fun M : Mat => M 0 1) ha
  simp [A] at hi

#print axioms not_diagonalizable
#print axioms diagonal
#print axioms symmetric
#print axioms nilpotent
#print axioms kernel
#print axioms bijective
#print axioms empty
#print axioms intertwine
#print axioms identity_empty
end EmptySpectrum

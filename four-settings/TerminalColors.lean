import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Two terminal colors of a matrix polynomial

This module verifies the algebraic obstruction used in four-setting phase retrieval.
Two legal blocks have the form X = Aₚ Aᵣ and Y = A_q Aᵣ, where p,q,r are distinct.
The leftmost factor gives the terminal color. Each occurrence may use an independent
matrix sample. The five-block identity holds without assumptions. At a repeated sample
of invertible blocks, its two terminal parts have strictly negative real pairing unless
the blocks commute, in which case the two-block alternative has that property.

Only the finite matrix identities and signs are verified here. The analytic argument
that produces the matrices and applies these identities is not part of this module.
-/

namespace TerminalColors

abbrev M := Matrix (Fin 2) (Fin 2) ℂ

/-- A commutator with explicit sign convention. -/
def bracket (X Y : M) : M := X * Y - Y * X

/-- The trace-zero condition, in entry form. -/
theorem bracket_diagonal (X Y : M) :
    bracket X Y 1 1 = - bracket X Y 0 0 := by
  simp only [bracket, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The anticommutator of any two traceless 2 by 2 matrices is central. -/
theorem anticommutator_central (C D Z : M)
    (hC : C 1 1 = -C 0 0) (hD : D 1 1 = -D 0 0) :
    (C * D + D * C) * Z = Z * (C * D + D * C) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hC, hD] <;> ring

/-- Terminal p: all products starting on the left with X₁, X₂ or Z. -/
def longP (X₁ Y₁ X₂ Y₂ Z : M) : M :=
  X₁ * Y₁ * bracket X₂ Y₂ * Z + X₂ * Y₂ * bracket X₁ Y₁ * Z -
    Z * (bracket X₁ Y₁ * bracket X₂ Y₂ + bracket X₂ Y₂ * bracket X₁ Y₁)

/-- Terminal q: all products starting on the left with Y₁ or Y₂. -/
def longQ (X₁ Y₁ X₂ Y₂ Z : M) : M :=
  -(Y₁ * X₁ * bracket X₂ Y₂ * Z + Y₂ * X₂ * bracket X₁ Y₁ * Z)

/-- Polarized matrix identity, grouped by terminal color. -/
theorem long_identity (X₁ Y₁ X₂ Y₂ Z : M) :
    longP X₁ Y₁ X₂ Y₂ Z + longQ X₁ Y₁ X₂ Y₂ Z = 0 := by
  have h := anticommutator_central (bracket X₁ Y₁) (bracket X₂ Y₂) Z
    (bracket_diagonal _ _) (bracket_diagonal _ _)
  calc
    _ = (bracket X₁ Y₁ * bracket X₂ Y₂ + bracket X₂ Y₂ * bracket X₁ Y₁) * Z -
        Z * (bracket X₁ Y₁ * bracket X₂ Y₂ + bracket X₂ Y₂ * bracket X₁ Y₁) := by
      unfold longP longQ bracket
      noncomm_ring
    _ = 0 := sub_eq_zero.mpr h

/-- The q part stays nonzero at every noncommuting pair of invertible blocks. -/
theorem longQ_ne_zero (X Y : M) (hX : IsUnit X) (hY : IsUnit Y)
    (h : X * Y ≠ Y * X) : longQ X Y X Y X ≠ 0 := by
  have hb : bracket X Y ≠ 0 := sub_ne_zero.mpr h
  have hw : Y * X * bracket X Y * X ≠ 0 :=
    mt hX.mul_left_eq_zero.mp (mt (hY.mul hX).mul_right_eq_zero.mp hb)
  unfold longQ
  rw [← two_smul ℂ]
  exact neg_ne_zero.mpr (smul_ne_zero two_ne_zero hw)

/-- The real part of the Hilbert--Schmidt pairing. -/
def pairing (P Q : M) : ℝ :=
  ∑ i, ∑ j, (P i j * (starRingEnd ℂ) (Q i j)).re

theorem pairing_identity (P Q : M) (h : P + Q = 0) :
    pairing P Q = -∑ i, ∑ j, Complex.normSq (Q i j) := by
  rw [eq_neg_of_add_eq_zero_left h]
  simp [pairing, Complex.mul_conj]
  ring

theorem pairing_strict (P Q : M) (h : P + Q = 0) (hq : Q ≠ 0) :
    pairing P Q < 0 := by
  rw [pairing_identity P Q h, neg_lt_zero]
  have hne : ∃ i j, Q i j ≠ 0 := by
    by_contra! hh
    exact hq (Matrix.ext hh)
  obtain ⟨i, j, hij⟩ := hne
  apply Finset.sum_pos' (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))
  refine ⟨i, Finset.mem_univ _, ?_⟩
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨j, Finset.mem_univ _, Complex.normSq_pos.mpr hij⟩

/-- Multiplication on the right by the same source factor preserves the weak sign. -/
theorem long_nonpositive (X₁ Y₁ X₂ Y₂ Z S : M) :
    pairing (longP X₁ Y₁ X₂ Y₂ Z * S) (longQ X₁ Y₁ X₂ Y₂ Z * S) ≤ 0 := by
  rw [pairing_identity _ _ (by rw [← add_mul, long_identity, zero_mul])]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

/-- At least one of the two terminal tests has strict sign.
The source factor S can be any invertible matrix, in particular a square
root of a positive-definite source covariance. -/
theorem strict_alternative (X Y S : M) (hX : IsUnit X) (hY : IsUnit Y) (hS : IsUnit S) :
    pairing (longP X Y X Y X * S) (longQ X Y X Y X * S) < 0 ∨
      (X * Y = Y * X ∧ pairing (X * Y * S) (-(Y * X) * S) < 0) := by
  by_cases h : X * Y = Y * X
  · right
    refine ⟨h, pairing_strict _ _ ?_ ?_⟩
    · rw [h, neg_mul, add_neg_cancel]
    · rw [neg_mul]
      exact neg_ne_zero.mpr (((hY.mul hX).mul hS).ne_zero)
  · left
    apply pairing_strict
    · rw [← add_mul, long_identity, zero_mul]
    · exact mt hS.mul_left_eq_zero.mp (longQ_ne_zero X Y hX hY h)

/-- The three colors are substituted without any commutativity assumption. -/
theorem three_color_test (A B C S : M)
    (ha : IsUnit A) (hb : IsUnit B) (hc : IsUnit C) (hs : IsUnit S) :
    let X := A * C
    let Y := B * C
    pairing (longP X Y X Y X * S) (longQ X Y X Y X * S) < 0 ∨
      (X * Y = Y * X ∧ pairing (X * Y * S) (-(Y * X) * S) < 0) :=
  strict_alternative _ _ _ (ha.mul hc) (hb.mul hc) hs

#print axioms long_identity
#print axioms long_nonpositive
#print axioms three_color_test

end TerminalColors


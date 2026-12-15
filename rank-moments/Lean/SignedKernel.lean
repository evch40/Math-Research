import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

import Mathlib.Tactic.LinearCombination
open Finset
noncomputable section
namespace RankMoments

/-!
Exact coefficient algebra of the counterexamples, Theorem 2.

The variables (a,b) and (c,d) stand for (u(x),v(x)) and (u(y),v(y)).
The kernel is i^m (bc-ad)^m. Its monomials are linearly independent
as functions for the ODE pair in the paper. Here we check the binomial
formula and give the finite coefficient operator an explicit diagonal
form, including the two-sided coordinate inverse and exact sign counts.
The compact Fourier-support lemma and analytic uniqueness theorem are
not among the claims of this file.
-/

abbrev Idx (m : ℕ) := Fin (m+1)
abbrev V (m : ℕ) := Idx m → ℂ

variable {m : ℕ}

def phase (i : Idx m) : ℂ := Complex.I ^ m * (-1 : ℂ) ^ i.val
def weight (i : Idx m) : ℂ := (m.choose i.val : ℂ)
def mon (i : Idx m) (a b : ℂ) := a ^ i.val * b ^ (m-i.val)

theorem reverse_val (i : Idx m) : i.rev.val = m-i.val := by
  rw [Fin.val_rev]
  omega

theorem weight_rev (i : Idx m) : weight i.rev = weight i := by
  unfold weight
  rw [reverse_val, Nat.choose_symm (show i.val ≤ m by omega)]

theorem phase_rev (i : Idx m) : phase i * phase i.rev = 1 := by
  have hsum : i.val+i.rev.val = m := by rw [reverse_val]; omega
  unfold phase
  calc
    _ = (Complex.I ^ m)^2 * ((-1 : ℂ)^i.val * (-1 : ℂ)^i.rev.val) := by ring
    _ = 1 := by
      rw [← pow_add, hsum, ← pow_mul, Nat.mul_comm, pow_mul, Complex.I_sq,
          ← mul_pow]
      simp

theorem center_phase (i : Idx m) (h : i = i.rev) : phase i = 1 := by
  have hi := congrArg Fin.val h
  rw [reverse_val] at hi
  have he : m = 2*i.val := by omega
  unfold phase
  rw [congrArg (fun a : ℕ => Complex.I ^ a) he, pow_mul, Complex.I_sq, ← mul_pow]
  simp

theorem kernel_expansion (m : ℕ) (a b c d : ℂ) :
    Complex.I ^ m * (b*c-a*d)^m =
    ∑ i : Idx m, phase i * weight i * mon i a b * mon i.rev c d := by
  rw [sub_eq_neg_add, add_pow, mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  unfold phase weight mon
  rw [reverse_val, Nat.sub_sub_self (show i.val ≤ m by omega)]
  rw [neg_eq_neg_one_mul (a*d)]
  simp only [mul_pow]
  ring

def anti (x : V m) : V m := fun i => phase i * weight i * x i.rev

def analyze (x : V m) : V m := fun i =>
  if i < i.rev then x i + phase i * x i.rev else
  if i.rev < i then x i - phase i * x i.rev else x i

def synthesize (y : V m) : V m := fun i =>
  if i < i.rev then (y i - phase i * y i.rev) / 2 else
  if i.rev < i then (y i + phase i * y i.rev) / 2 else y i

def diagonal (i : Idx m) : ℂ := if i ≤ i.rev then weight i else -weight i

theorem synth_analyze (x : V m) : synthesize (analyze x) = x := by
  funext i
  have p := phase_rev i
  rcases lt_trichotomy i i.rev with h | h | h
  · simp only [synthesize, analyze, Fin.rev_rev, h, not_lt_of_ge h.le,
      ite_true, ite_false]
    linear_combination (x i / 2) * p
  · simp only [synthesize, analyze, Fin.rev_rev, not_lt_of_ge h.le,
      not_lt_of_ge h.ge, ite_false]
  · simp only [synthesize, analyze, Fin.rev_rev, h, not_lt_of_ge h.le,
      ite_true, ite_false]
    linear_combination (x i / 2) * p

theorem analyze_synth (x : V m) : analyze (synthesize x) = x := by
  funext i
  have p := phase_rev i
  rcases lt_trichotomy i i.rev with h | h | h
  · simp only [synthesize, analyze, Fin.rev_rev, h, not_lt_of_ge h.le,
      ite_true, ite_false]
    linear_combination (x i / 2) * p
  · simp only [synthesize, analyze, Fin.rev_rev, not_lt_of_ge h.le,
      not_lt_of_ge h.ge, ite_false]
  · simp only [synthesize, analyze, Fin.rev_rev, h, not_lt_of_ge h.le,
      ite_true, ite_false]
    linear_combination (x i / 2) * p

theorem diagonalization (x : V m) (i : Idx m) :
    analyze (anti x) i = diagonal i * analyze x i := by
  have p := phase_rev i
  rcases lt_trichotomy i i.rev with h | h | h
  · simp only [analyze, anti, diagonal, Fin.rev_rev, weight_rev, h, h.le,
      ite_true]
    linear_combination weight i * x i * p
  · have z := center_phase i h
    have e : x i.rev = x i := congrArg x h.symm
    simp only [analyze, anti, diagonal, z, e, h.le, not_lt_of_ge h.le,
      not_lt_of_ge h.ge, ite_false, ite_true, one_mul]
  · simp only [analyze, anti, diagonal, Fin.rev_rev, weight_rev, h, not_le_of_gt h,
      not_lt_of_ge h.le, ite_true, ite_false]
    linear_combination -(weight i * x i) * p

theorem diagonal_counts (m : ℕ) :
    #{i : Idx m | 0 < (diagonal i).re} = m/2+1 ∧
    #{i : Idx m | (diagonal i).re < 0} = (m+1)/2 := by
  let center : Idx m := ⟨m/2, by omega⟩
  have hp (i : Idx m) : 0 < (weight i).re := by
    unfold weight
    simp only [Complex.natCast_re]
    exact_mod_cast Nat.choose_pos (show i.val ≤ m by omega)
  have hle (i : Idx m) : i ≤ i.rev ↔ i ≤ center := by
    change i.val ≤ i.rev.val ↔ i.val ≤ m/2
    rw [reverse_val]
    omega
  have l : (univ.filter fun i : Idx m => 0 < (diagonal i).re) = Iic center := by
    ext i
    rw [mem_filter, and_iff_right (mem_univ i)]
    by_cases h : i ≤ i.rev
    · simp [diagonal, h, hp, (hle i).mp h]
    · have hn := mt (hle i).mpr h
      simp [diagonal, h, hn, (hp i).le]
  have r : (univ.filter fun i : Idx m => (diagonal i).re < 0) = Ioi center := by
    ext i
    rw [mem_filter, and_iff_right (mem_univ i)]
    by_cases h : i ≤ i.rev
    · simp [diagonal, h, (hp i).le, not_lt_of_ge ((hle i).mp h)]
    · have hn := lt_of_not_ge (mt (hle i).mpr h)
      simp [diagonal, h, hn, hp]
  rw [l, r, Fin.card_Iic, Fin.card_Ioi]
  dsimp [center]
  omega


/-- The coordinate change in diagonalization is a complex linear equivalence. -/
def eigenCoordinates (m : ℕ) : V m ≃ₗ[ℂ] V m where
  toFun := analyze
  invFun := synthesize
  left_inv := synth_analyze
  right_inv := analyze_synth
  map_add' := by
    intro x y
    funext i
    simp only [analyze, Pi.add_apply]
    split <;> try split
    all_goals ring
  map_smul' := by
    intro c x
    funext i
    simp only [analyze, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split <;> try split
    all_goals ring

theorem signed_spectrum (m : ℕ) :
    ∃ e : V m ≃ₗ[ℂ] V m,
      (∀ x i, e (anti x) i = diagonal i * e x i) ∧
      #{i : Idx m | 0 < (diagonal i).re} = m/2+1 ∧
      #{i : Idx m | (diagonal i).re < 0} = (m+1)/2 :=
  ⟨eigenCoordinates m, diagonalization, diagonal_counts m⟩


theorem diagonal_real (i : Idx m) : (diagonal i).im = 0 := by
  unfold diagonal weight
  split <;> simp

theorem odd_case (r : ℕ) (hr : 1 ≤ r) :
    #{i : Idx (2*r-1) | 0 < (diagonal i).re} = r ∧
    #{i : Idx (2*r-1) | (diagonal i).re < 0} = r := by
  have h := diagonal_counts (2*r-1)
  rw [h.1,h.2]
  omega

theorem even_case (r : ℕ) :
    #{i : Idx (2*r) | 0 < (diagonal i).re} = r+1 ∧
    #{i : Idx (2*r) | (diagonal i).re < 0} = r := by
  have h := diagonal_counts (2*r)
  rw [h.1,h.2]
  omega

#print axioms RankMoments.kernel_expansion
#print axioms RankMoments.signed_spectrum
#print axioms RankMoments.diagonal_real
#print axioms RankMoments.odd_case
#print axioms RankMoments.even_case
end RankMoments

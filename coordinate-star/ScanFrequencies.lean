import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators

/-!
# The finite frequency obstruction

A row i encodes the monomial coefficient cᵢ z^(aᵢ) w^(bᵢ). The
hypotheses are the two finite coefficient identities in Theorem 7.
The first groups equal powers of the line radii and equal temporal
frequencies. The second encodes the coefficients after differentiating
and substituting the Gaussian graph: diagonal nonzero, other entries
supported only at smaller a and larger b. The proof below forces a
collision of bounded-length sums of positive speeds. It does not
establish the analytic reduction to those identities.
-/

open Finset
noncomputable section
namespace ScanFrequencies
variable {J I : Type*} [Fintype J]

def cost (a : J → ℕ) := ∑ j, a j

def value (α : J → ℝ) (a : J → ℕ) := ∑ j, α j * a j

def freq (α : J → ℝ) (a b : J → ℕ) := value α a - value α b

theorem value_add (α : J → ℝ) (a b : J → ℕ) :
    value α (a + b) = value α a + value α b := by
  simp [value, Nat.cast_add, mul_add, sum_add_distrib]

theorem increasing (α : J → ℝ) (pos : ∀ j, 0 < α j) :
    StrictMono (value α) := by
  intro a b h
  have hle := h.le
  have hlt : ∃ j, a j < b j := by
    by_contra hn
    have hba : b ≤ a := fun j => le_of_not_gt (fun v => hn ⟨j, v⟩)
    exact h.not_ge hba
  obtain ⟨k, hk⟩ := hlt
  apply sum_lt_sum
  · intro j _
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hle j)) (pos j).le
  · exact ⟨k, mem_univ _, mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hk) (pos k)⟩

variable [Fintype I]

/-- A nonzero diagonal coefficient cannot be cancelled at a least frequency. -/
theorem lowest (α : J → ℝ) (pos : ∀ j, 0 < α j)
    (a b : I → J → ℕ) (uniq : Function.Injective (fun i => (a i, b i)))
    (i : I) (low : ∀ j, freq α (a i) (b i) ≤ freq α (a j) (b j))
    (D : I → ℂ) (self : D i ≠ 0)
    (tri : ∀ j, D j ≠ 0 → a j ≤ a i ∧ b i ≤ b j) :
    ∑ j, D j ≠ 0 := by
  rw [Fintype.sum_eq_single i]
  · exact self
  · intro j hji
    by_contra nz
    obtain ⟨ha, hb⟩ := tri j nz
    have inc := increasing α pos
    have h := low j
    unfold freq at h
    have ea : a j = a i := by
      by_contra hn
      linarith only [h, inc (lt_of_le_of_ne ha hn), inc.monotone hb]
    have eb : b i = b j := by
      by_contra hn
      linarith only [h, inc.monotone ha, inc (lt_of_le_of_ne hb hn)]
    exact hji (uniq (Prod.ext ea eb.symm))

/-- Every nonempty support satisfying the grouped cancellation and
triangular graph identities yields two different multi-indices of
cost at most m giving the same sum of the speeds. -/
theorem resonance [Nonempty I] [DecidableEq J]
    (m : ℕ) (α : J → ℝ) (pos : ∀ j, 0 < α j)
    (a b : I → J → ℕ) (uniq : Function.Injective (fun i => (a i, b i)))
    (c : I → ℂ) (nz : ∀ i, c i ≠ 0)
    (groups : ∀ i, ∑ j, (if a j + b j = a i + b i ∧
          freq α (a j) (b j) = freq α (a i) (b i) then c j else 0) = 0)
    (graph : ∀ i, m < cost (a i) → ∃ D : I → ℂ, D i ≠ 0 ∧
          (∀ j, D j ≠ 0 → a j ≤ a i ∧ b i ≤ b j) ∧ ∑ j, D j = 0) :
    ∃ x y : J → ℕ, x ≠ y ∧ cost x ≤ m ∧ cost y ≤ m ∧ value α x = value α y := by
  classical
  let f := fun i => freq α (a i) (b i)
  obtain ⟨i, _, hi⟩ := exists_min_image univ f univ_nonempty
  have small : ∀ j, f j = f i → cost (a j) ≤ m := by
    intro j hj
    by_contra! h
    obtain ⟨D, hs, ht, hz⟩ := graph j h
    exact lowest α pos a b uniq j
      (fun k => hj.le.trans (hi k (mem_univ _))) D hs ht hz
  have pair : ∃ j, j ≠ i ∧ a j + b j = a i + b i ∧ f j = f i := by
    by_contra h
    have g := groups i
    rw [Fintype.sum_eq_single i] at g
    · exact nz i (by simpa using g)
    · intro j hji
      split
      · rename_i hh
        exact (h ⟨j, hji, hh⟩).elim
      · rfl
  obtain ⟨j, hji, he, hf⟩ := pair
  refine ⟨a j, a i, ?_, small j hf, small i rfl, ?_⟩
  · intro h
    rw [h] at he
    exact hji (uniq (Prod.ext h (add_left_cancel he)))
  · have hw := congrArg (value α) he
    rw [value_add, value_add] at hw
    dsimp [f, freq] at hf
    linarith only [hw, hf]

/-- Two equal speed sums give the exponents of a binomial invisible
on the line products, with bounded degree in both blocks. -/
theorem binomial (α : J → ℝ) (x y : J → ℕ) (ne : x ≠ y)
    (h : value α x = value α y) :
    (x, y) ≠ (y, x) ∧ x + y = y + x ∧ freq α x y = freq α y x := by
  refine ⟨fun hh => ne (congrArg Prod.fst hh), add_comm _ _, ?_⟩
  simp [freq, h]

end ScanFrequencies

#print axioms ScanFrequencies.value_add
#print axioms ScanFrequencies.increasing
#print axioms ScanFrequencies.lowest
#print axioms ScanFrequencies.resonance
#print axioms ScanFrequencies.binomial

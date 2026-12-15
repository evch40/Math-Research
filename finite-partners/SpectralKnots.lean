import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The row valuations and delayed spectral knots in
"One-sided rank rigidity and exact coincidence arcs in homodyne tomography".
The analytic frame, existence of the formal block change, determinant
upper bound, and Fourier identities are not assumptions hidden in axioms;
the results below are conditional precisely where these inputs are used. -/
noncomputable section
open Finset
namespace SpectralKnots

/-- A formal matrix of jets: r i j k is [t^k] in row i of r_j(t). -/
abbrev Jets (n : ℕ) := Fin n → ℕ → ℕ → ℂ

variable {n : ℕ}

/-- Equation for transformed jets in a block basis.
The h-th coefficient of i t³ r'_j + i(q-j)t² r_j is the
coefficient of degree h-2 multiplied by i(h-2+q-j). -/
def Recursion (q : ℕ) (M : Fin n → Fin n → ℕ → ℂ) (r : Jets n) : Prop :=
  ∀ i j h, r i (j + 1) h =
    (∑ a : Fin n, ∑ u ∈ range (h + 1), M i a (h-u) * r a j u) +
      (if 2 ≤ h then Complex.I * ((↑(h - 2) : ℂ) + ↑q - ↑j) * r i j (h - 2) else 0)

/-- A lower row order for the first column propagates to all columns.
Rows belonging to a common spectral space have the same assigned order. -/
theorem block_rows {q : ℕ} {M : Fin n → Fin n → ℕ → ℂ} {r : Jets n}
    (d : Fin n → ℕ) (hr : Recursion q M r)
    (hm : ∀ i a, d i ≠ d a → ∀ h, M i a h = 0)
    (h0 : ∀ i k, k < d i → r i 0 k = 0) :
    ∀ i j k, k < d i → r i j k = 0 := by
  intro i j
  induction j generalizing i with
  | zero => exact h0 i
  | succ j ih =>
    intro k hk
    rw [hr i j k]
    have hconv : (∑ a : Fin n, ∑ u ∈ range (k + 1), M i a (k-u) * r a j u) = 0 := by
      apply sum_eq_zero
      intro a _
      apply sum_eq_zero
      intro u hu
      have hul := mem_range.mp hu
      by_cases he : d i = d a
      · rw [ih a u (by omega), mul_zero]
      · rw [hm i a he, zero_mul]
    rw [hconv, zero_add]
    split
    · rw [ih i _ (by omega), mul_zero]
    · rfl

/-- Degree k of a weighted Leibniz expansion. The determinant is the case
where the functions are permutations and the weights are their signs.
Allowing all column maps with zero weights on nonpermutations avoids
choosing a permutation indexing convention. -/
def leibniz (r : Jets n) (weight : (Fin n → Fin n) → ℂ) (k : ℕ) : ℂ :=
  ∑ σ : Fin n → Fin n, weight σ *
    ∑ u ∈ (univ : Finset (Fin n → Fin (k+1))).filter
              (fun u => (∑ i, (u i).val) = k),
      ∏ i, r i (σ i).val (u i).val

theorem order_budget {r : Jets n} {k : ℕ} {weight : (Fin n → Fin n) → ℂ}
    (d : Fin n → ℕ) (hrow : ∀ i j l, l < d i → r i j l = 0)
    (hne : leibniz r weight k ≠ 0) : (∑ i, d i) ≤ k := by
  unfold leibniz at hne
  obtain ⟨σ, _, hs⟩ := exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨u, hu, hp⟩ :=
    exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hs)
  have hd : ∀ i, d i ≤ (u i).val := by
    intro i
    by_contra! hn
    apply hp
    exact prod_eq_zero (mem_univ i) (hrow i _ _ hn)
  have hk := (mem_filter.mp hu).2
  exact (sum_le_sum (fun i _ => hd i)).trans_eq hk

/-- On one exterior side keep one representative per contributing
spectral space. gap i is λ_i - w on the right, w - λ_i on the left.
Coefficients here have the common nonzero Fourier factor removed.
Terms past their first appearance may be arbitrary. -/
def FirstTerms (s : Finset (Fin n)) (q : ℕ) (d : Fin n → ℕ)
    (gap b : Fin n → ℝ) (terms : Fin n → ℕ → ℝ) : Prop :=
  ∀ i ∈ s, 0 < gap i ∧ 0 < b i ∧
    (∀ l, l < 2*d i → terms i l = 0) ∧
    terms i (2*d i) = b i * (gap i) ^ (2*q + 2*d i - 1)

/-- First visibility, absence of cancellations and the finite upper
bound for the order on either exterior side. -/
theorem exterior_order {q k : ℕ} (hq : 0 < q)
    {M : Fin n → Fin n → ℕ → ℂ} {r : Jets n} {weight : (Fin n → Fin n) → ℂ}
    (d : Fin n → ℕ) (hr : Recursion q M r)
    (hm : ∀ i a, d i ≠ d a → ∀ h, M i a h = 0)
    (h0 : ∀ i l, l < d i → r i 0 l = 0)
    (hne : leibniz r weight k ≠ 0) (hk : 2*k ≤ n*(n-1-2*q))
    {s : Finset (Fin n)} (hs : s.Nonempty)
    {gap b : Fin n → ℝ} {terms : Fin n → ℕ → ℝ}
    (h : FirstTerms s q d gap b terms) :
    ∃ i ∈ s, (∀ j ∈ s, d i ≤ d j) ∧
      (∀ l, l < 2*d i → (∑ j ∈ s, terms j l) = 0) ∧
      0 < (∑ j ∈ s, terms j (2*d i)) ∧
      (∃ a, 2*q - 1 + 2*d i = 2*a + 1) ∧
      2*q - 1 + 2*d i ≤ 2*q - 1 + n*(n-1-2*q) := by
  obtain ⟨i, hi, hmin⟩ := exists_min_image s d hs
  have hb : (∑ a, d a) ≤ k := order_budget d (block_rows d hr hm h0) hne
  have hi' : d i ≤ ∑ a, d a :=
    single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hpos : ∀ j ∈ s, 0 < terms j (2*d j) := by
    intro j hj
    obtain ⟨hg, hw, _, he⟩ := h j hj
    rw [he]
    exact mul_pos hw (pow_pos hg _)
  refine ⟨i, hi, hmin, ?_, ?_, ⟨q - 1 + d i, by omega⟩, by omega⟩
  · intro l hl
    refine sum_eq_zero (fun j hj => ?_)
    have := hmin j hj
    exact (h j hj).2.2.1 _ (by omega)
  · refine sum_pos' ?_ ⟨i, hi, hpos i hi⟩
    intro j hj
    rcases (hmin j hj).eq_or_lt with he|hlt
    · rw [he]
      exact (hpos j hj).le
    · rw [(h j hj).2.2.1 _ (by omega)]

/-- Endpoint entry of the chain resolvent. If the last coordinate
vanished, the homogeneous rows propagate that zero back to the first
coordinate, contradicting the unit source. The sequence is indexed
backwards, with x 0 the coordinate just past the last site. -/
theorem endpoint_nonzero {a : ℂ} {m : ℕ} {x : ℕ → ℂ}
    (hz : x 0 = 0) (h : ∀ j, j < m → a*x (j+1) - x j - x (j+2) = 0)
    (hs : a*x (m+1) - x m = 1) : x 1 ≠ 0 := by
  intro hc
  have all : ∀ j, j ≤ m → x j = 0 ∧ x (j+1) = 0 := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨hz, hc⟩
    | succ j ih =>
      intro hj
      obtain ⟨h0,h1⟩ := ih (by omega)
      have he := h j hj
      rw [h0,h1,mul_zero,sub_zero,zero_sub,neg_eq_zero] at he
      exact ⟨h1, he⟩
  obtain ⟨h0,h1⟩ := all m le_rfl
  rw [h0,h1,mul_zero,sub_zero] at hs
  exact zero_ne_one hs

#print axioms block_rows
#print axioms order_budget
#print axioms exterior_order
#print axioms endpoint_nonzero
end SpectralKnots

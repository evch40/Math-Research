import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trace savings in Kirchhoff-index augmentation IV

Use the hypotheses obtained in Section 2 after eliminating the network.
The finite sum form of positive semidefiniteness suffices. The edge set
is indexed by κ, and u e, v e denote the two terminals of insertion e.
-/
namespace Batch
open Finset
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The weights equal twice the endpoint multiplicities. -/
def Incidence (u v : κ → ι) (c : ι → ℝ) : Prop :=
  ∀ f : ι → ℝ, (∑ i, c i * f i) = 2 * ∑ e, (f (u e) + f (v e))

/-- The inverse of S+C has these four properties. -/
structure Green (A : ι → ι → ℝ) (c : ι → ℝ) : Prop where
  symm : ∀ i j, A i j = A j i
  pos : ∀ i j, 0 ≤ A i j
  psd : ∀ x : ι → ℝ, 0 ≤ ∑ i, x i * (∑ j, A i j * x j)
  row_sum : ∀ i, (∑ j, A i j * c j) = 1

variable {u v : κ → ι} {c : ι → ℝ} {A : ι → ι → ℝ}

lemma mass (hi : Incidence u v c) : (∑ i, c i) = 4 * (Fintype.card κ : ℝ) := by
  have h := hi (fun _ => 1)
  simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at h
  linarith

lemma Green.col_sum (h : Green A c) (i : ι) : (∑ j, c j * A j i) = 1 := by
  simp_rw [h.symm _ i, mul_comm (c _)]
  exact h.row_sum i

/-- The Cauchy estimate is derived, not assumed. -/
lemma Green.pair (h : Green A c) {r : ℝ} (hr : 0 < r) (hm : ∑ i, c i = 4*r) (a b : ι) :
    1/r ≤ A a a + A b b + 2*A a b := by
  classical
  let t := 1/(2*r)
  let x := fun i => ((if a = i then (1:ℝ) else 0) + (if b = i then 1 else 0)) - t * c i
  have hrow (i : ι) : (∑ j, A i j * x j) = A i a + A i b - t := by
    simp only [x, mul_sub, sum_sub_distrib, mul_add, sum_add_distrib, mul_ite, mul_one,
      mul_zero, sum_ite_eq, mem_univ, ite_true]
    simp_rw [mul_left_comm (A i _) t, ← mul_sum, h.row_sum i, mul_one]
  have h0 := h.psd x
  simp_rw [hrow] at h0
  have H : (∑ i, t * c i * (A i a + A i b - t)) = t * (1 + 1 - 4*r*t) := by
    simp_rw [mul_assoc t, ← mul_sum]
    simp only [mul_sub, sum_sub_distrib, mul_add, sum_add_distrib, h.col_sum, ← sum_mul, hm]
  simp only [x, sub_mul, sum_sub_distrib, add_mul, sum_add_distrib, ite_mul, one_mul,
    zero_mul, sum_ite_eq, mem_univ, ite_true] at h0
  rw [H, h.symm b a] at h0
  have ht : 4*r*t = 2 := by unfold t; field_simp; ring
  have ht' : 1/r = 2*t := by unfold t; field_simp
  rw [ht] at h0
  linarith


/-- Two units are saved by the diagonal terms and the individual edges. -/
theorem edge_saving (h : Green A c) (hi : Incidence u v c)
    (hc : ∀ i, 2 ≤ c i) (hr : 0 < (Fintype.card κ : ℝ)) :
    2 ≤ (∑ i, c i * (c i - 1) * A i i)
          + ∑ e, c (u e) * c (v e) * A (u e) (v e) := by
  have diag : (∑ i, c i * A i i) ≤ ∑ i, c i * (c i - 1) * A i i := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (h.pos i i)
    nlinarith [hc i]
  have off : (∑ e, 4 * A (u e) (v e)) ≤
      ∑ e, c (u e) * c (v e) * A (u e) (v e) := by
    apply sum_le_sum
    intro e _
    apply mul_le_mul_of_nonneg_right _ (h.pos _ _)
    nlinarith [hc (u e), hc (v e)]
  refine le_trans ?_ (add_le_add diag off)
  rw [hi fun i => A i i]
  have he := sum_le_sum (s := univ) fun e _ => h.pair hr (mass hi) (u e) (v e)
  simp only [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at he ⊢
  rw [mul_one_div_cancel hr.ne'] at he
  linarith

/-- Diagonal of B and trace of C A (I-11ᵀ/t) in sum notation.
The latter identity uses the column sums, not the row sums, of C A. -/
theorem projection (h : Green A c) (ht : 0 < (Fintype.card ι : ℝ)) :
    (∑ i, (c i * A i i - (∑ j, c i * A i j) / (Fintype.card ι : ℝ))) =
      (∑ i, c i * A i i) - 1 := by
  rw [sum_sub_distrib, ← sum_div, sum_comm (s := univ) (t := univ)]
  simp only [h.col_sum, sum_const, card_univ, nsmul_eq_mul, mul_one, div_self ht.ne']

/-- The complete 4r-3 trace estimate in the paper's incidence variables. -/
theorem trace_bound (h : Green A c) (hi : Incidence u v c)
    (hc : ∀ i, 2 ≤ c i) (hr : 0 < (Fintype.card κ : ℝ))
    (ht : 0 < (Fintype.card ι : ℝ)) :
    (∑ i, (c i - c i * c i * A i i))
      + (∑ i, (c i * A i i - (∑ j, c i * A i j) / (Fintype.card ι : ℝ)))
      - (∑ e, c (u e) * c (v e) * A (u e) (v e))
      ≤ 4 * (Fintype.card κ : ℝ) - 3 := by
  rw [projection h ht, sum_sub_distrib, mass hi]
  have hs := edge_saving h hi hc hr
  simp only [mul_sub, sub_mul, mul_one, sum_sub_distrib] at hs
  linarith

#print axioms Green.pair
#print axioms edge_saving
#print axioms projection
#print axioms trace_bound

end Batch

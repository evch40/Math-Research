import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped InnerProductSpace Topology

noncomputable section
namespace SparseTimes

/-!
The two geometric estimates in the weak-escape argument. All Hilbert
products below are real; for a complex Hilbert space take its realification.
The passage from propagation to compact cross terms, the Gaussian integral,
and statistical estimation belong to the accompanying paper.
-/

section Bessel

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]

/-- The projected vector at setting i is v i; for an orthogonal projection
    of x one has the equality in h. Off-diagonal terms need not vanish. -/
theorem energy (x : E) (v : ι → E)
    (h : ∀ i, ⟪x, v i⟫_ℝ = ‖v i‖ ^ 2) :
    (∑ i, ‖v i‖ ^ 2) ≤ ‖x‖ ^ 2 +
      ∑ i, ∑ j ∈ univ.erase i, ⟪v i, v j⟫_ℝ := by
  have hi : ⟪x, ∑ i, v i⟫_ℝ = ∑ i, ‖v i‖ ^ 2 := by
    rw [inner_sum]; simp [h]
  have hj : ⟪∑ i, v i, ∑ i, v i⟫_ℝ =
      (∑ i, ‖v i‖ ^ 2) + ∑ i, ∑ j ∈ univ.erase i, ⟪v i, v j⟫_ℝ := by
    rw [sum_inner, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum, sum_erase_eq_sub (mem_univ i), real_inner_self_eq_norm_sq]
    ring
  have hz := sq_nonneg ‖x - ∑ i, v i‖
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq, hi, real_inner_comm x, hj] at hz
  linarith

/-- The limiting Bessel estimate assuming the individual off-diagonal
    correlations tend to zero, as for the localized free propagators. -/
theorem weak_escape (x : ℕ → E) (v : ι → ℕ → E)
    (h : ∀ i k, ⟪x k, v i k⟫_ℝ = ‖v i k‖ ^ 2)
    (hcross : ∀ i j, i ≠ j → Tendsto (fun k => ⟪v i k, v j k⟫_ℝ) atTop (𝓝 0))
    (hb : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ‖x k‖ ^ 2 ≤ 1 + δ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, (∑ i, ‖v i k‖ ^ 2) ≤ 1 + ε := by
  have he : Tendsto
      (fun k => ∑ i, ∑ j ∈ univ.erase i, ⟪v i k, v j k⟫_ℝ) atTop (𝓝 0) := by
    have hrow (i : ι) : Tendsto
        (fun k => ∑ j ∈ univ.erase i, ⟪v i k, v j k⟫_ℝ) atTop (𝓝 0) := by
      have t := tendsto_finsetSum (f := fun j k => ⟪v i k, v j k⟫_ℝ)
        (a := fun _ => 0) (univ.erase i) (fun j hj =>
          hcross i j (mem_erase.mp hj).1.symm)
      simpa using t
    have t := tendsto_finsetSum (f := fun i k =>
        ∑ j ∈ univ.erase i, ⟪v i k, v j k⟫_ℝ)
        (a := fun _ => 0) univ (fun i _ => hrow i)
    simpa using t
  filter_upwards [hb (ε / 2) (by positivity),
    he.eventually_lt_const (show 0 < ε / 2 by positivity)] with k h₁ h₂
  have hu := energy (x k) (fun i => v i k) (fun i => h i k)
  linarith

end Bessel

#print axioms SparseTimes.energy
#print axioms SparseTimes.weak_escape

section Ordering

def paired (N : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range N, (u (2*i+1) - u (2*i))

private lemma paired_inc (u : ℕ → ℝ) (N : ℕ)
    (inc : ∀ i, i + 1 < 2*N → u i ≤ u (i+1)) :
    0 ≤ paired N u ∧ paired N u ≤ u (2*N-1) - u 0 := by
  induction N with
  | zero => simp [paired]
  | succ N ih =>
    specialize ih fun i hi => inc i (by omega)
    have h := inc (2*N) (by omega)
    have h' : u (2*N-1) ≤ u (2*N) := by
      by_cases hn : N = 0
      · simp [hn]
      have eq : 2*N-1+1 = 2*N := by omega
      have hu := inc (2*N-1) (by omega)
      rwa [eq] at hu
    have eq : 2*(N+1)-1 = 2*N+1 := by omega
    unfold paired at *
    rw [sum_range_succ, eq]
    constructor <;> linarith [ih.1, ih.2]

private lemma paired_bound (N : ℕ) (u : ℕ → ℝ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
    (hm : (∀ i, i + 1 < 2*N → u i ≤ u (i+1)) ∨
          (∀ i, i + 1 < 2*N → u (i+1) ≤ u i)) :
    |paired N u| ≤ 1 := by
  rcases hm with h | h
  · have z := paired_inc u N h
    rw [abs_of_nonneg z.1]
    linarith [z.2, (hu 0).1, (hu (2*N-1)).2]
  · have z := paired_inc (fun i => -u i) N
      (fun i hi => neg_le_neg (h i hi))
    have e : paired N (fun i => -u i) = -paired N u := by
      unfold paired
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun _ _ => ?_
      ring
    rw [e] at z
    rw [abs_of_nonpos (by linarith [z.1] : paired N u ≤ 0)]
    linarith [z.2, (hu 0).2, (hu (2*N-1)).1]

def indicator (x : ℝ) : ℝ := if 0 < x then 1 else 0

private lemma indicator_mono {x y : ℝ} (h : x ≤ y) : indicator x ≤ indicator y := by
  unfold indicator
  split <;> split <;> linarith

/-- The contribution of a classical phase-space point is at most one
    outside a rectangle, for any number of alternating threshold pairs.
    The actual gaps are at least d, the thresholds at most A in magnitude,
    and the times at most T in magnitude. -/
theorem exterior_ordering (N : ℕ) (s a : ℕ → ℝ) (A T G d p q : ℝ)
    (hG : 0 ≤ G) (hd : 0 < d) (hscale : 2*A ≤ d*G)
    (ht : ∀ i, i < 2*N → |s i| ≤ T)
    (ha : ∀ i, i < 2*N → |a i| ≤ A)
    (hg : ∀ i, i+1 < 2*N → d ≤ s (i+1) - s i)
    (hout : G ≤ |p| ∨ A+T*G < |q|) :
    |paired N (fun i => indicator (q + s i*p - a i))| ≤ 1 := by
  apply paired_bound
  · intro i
    unfold indicator
    split <;> simp
  by_cases hp : G ≤ |p|
  · rcases le_abs.mp hp with h | h
    · left
      intro i hi
      apply indicator_mono
      have z := mul_le_mul (hg i hi) h hG (le_trans hd.le (hg i hi))
      linarith [(abs_le.mp (ha i (by omega))).1, (abs_le.mp (ha (i+1) hi)).2]
    · right
      intro i hi
      apply indicator_mono
      have z := mul_le_mul (hg i hi) h hG (le_trans hd.le (hg i hi))
      linarith [(abs_le.mp (ha i (by omega))).2, (abs_le.mp (ha (i+1) hi)).1]
  · have hb (i : ℕ) (hi : i < 2*N) : |s i*p-a i| ≤ T*G+A := by
      apply le_trans (abs_sub _ _)
      rw [abs_mul]
      exact add_le_add (mul_le_mul (ht i hi) (le_of_not_ge hp)
        (abs_nonneg p) ((abs_nonneg _).trans (ht i hi))) (ha i hi)
    left
    intro i hi
    rcases lt_abs.mp (hout.resolve_left hp) with h | h
    · have hp' : 0 < q + s (i+1)*p - a (i+1) := by
        linarith [(abs_le.mp (hb (i+1) hi)).1]
      unfold indicator
      rw [ite_eq_left hp']
      split <;> simp
    · have hp' : ¬ 0 < q + s i*p - a i := by
        linarith [(abs_le.mp (hb i (by omega))).2]
      unfold indicator
      rw [ite_eq_right hp']
      split <;> simp

end Ordering

#print axioms SparseTimes.exterior_ordering
end SparseTimes

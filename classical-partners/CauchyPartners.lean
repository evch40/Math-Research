import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The two-Cauchy projection and the critical inverse-Fourier decay budget
in "Pure states indistinguishable from classical light on prescribed sets
of quadratures". Analytic shell estimates are inputs, not axioms. -/

noncomputable section
open Finset Filter
namespace CauchyPartners


/-- Exponent identity for the independent projected Cauchies.
Use x = ξ and y = h/B. -/
theorem projection (x y : ℝ) :
    (|x+y| + |x-y|)/2 = max |x| |y| := by
  repeat rw [abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

def scale (k : ℕ) : ℝ := (1/2 : ℝ)^k
def shell (R : ℝ) (k : ℕ) : ℝ :=
  scale k ^ 4 / (1 + R * scale k)^5
def majorant (R : ℝ) (k : ℕ) : ℝ :=
  2 * scale k ^ 4 / (1 + R * scale k)^4

private theorem one_step {R s : ℝ} (hr : 0 ≤ R) (hs : 0 ≤ s) :
    s^4 / (1 + R*s)^5 ≤
      2*s^4 / (1 + R*s)^4 - 2*(s/2)^4 / (1 + R*(s/2))^4 := by
  have h1 : 0 < 1 + R*s := by positivity
  have h2 : 0 < 1 + R*(s/2) := by positivity
  rw [← sub_nonneg]
  field_simp
  ring_nf
  positivity

theorem shell_bound {R : ℝ} (hr : 0 ≤ R) (n : ℕ) :
    ∑ k ∈ range n, shell R k ≤ 2/(1+R)^4 := by
  have ht (k : ℕ) : shell R k ≤ majorant R k - majorant R (k+1) := by
    have hs : 0 ≤ scale k := by unfold scale; positivity
    unfold shell majorant
    have hm : scale (k+1) = scale k / 2 := by unfold scale; rw [pow_succ]; ring
    rw [hm]
    exact one_step hr hs
  calc
    _ ≤ ∑ k ∈ range n, (majorant R k - majorant R (k+1)) :=
        sum_le_sum (fun k _ => ht k)
    _ = majorant R 0 - majorant R n := sum_range_sub' _ _
    _ ≤ majorant R 0 := sub_le_self _ (by unfold majorant scale; positivity)
    _ = 2/(1+R)^4 := by simp [majorant,scale]

/-- The absolute majorants of all low-frequency shells have a convergent
sum with no logarithmic loss at the critical fourth power. -/
theorem shell_sum {R A : ℝ} (hr : 0 ≤ R) (ha : 0 ≤ A)
    {d : ℕ → ℝ} (hd : ∀ k, |d k| ≤ A * shell R k) :
    Summable (fun k => |d k|) ∧ ∑' k, |d k| ≤ 2*A/(1+R)^4 := by
  have bound (n : ℕ) : ∑ k ∈ range n, |d k| ≤ 2*A/(1+R)^4 := by
    calc
      _ ≤ ∑ k ∈ range n, A * shell R k := sum_le_sum (fun i _ => hd i)
      _ = A * ∑ k ∈ range n, shell R k := (mul_sum _ _ _).symm
      _ ≤ A * (2/(1+R)^4) := mul_le_mul_of_nonneg_left (shell_bound hr n) ha
      _ = _ := by ring
  exact ⟨summable_of_sum_range_le (fun k => abs_nonneg _) bound,
    Real.tsum_le_of_sum_range_le (fun k => abs_nonneg _) bound⟩

def base (M B a b : ℝ) : ℝ := M / ((1+(a+B*b)^2)*(1+(a-B*b)^2))

/-- Lower bound for the original product density, with arbitrary
positive numerator M (in the paper M = 2 B / π²). -/
theorem density_floor {M R : ℝ} (B a b : ℝ) (hm : 0 < M) (hr : 0 ≤ R)
    (hn : R^2 = a^2 + b^2) :
    (M / (1+B^2)^2) / (1+R)^4 ≤ base M B a b := by
  have plus : 1+(a+B*b)^2 ≤ (1+B^2)*(1+R)^2 := by
    nlinarith [sq_nonneg (B*a-b), sq_nonneg B,
      mul_nonneg hr (sq_nonneg B), congrArg (fun z : ℝ => (1+B^2)*z) hn]
  have minus : 1+(a-B*b)^2 ≤ (1+B^2)*(1+R)^2 := by
    nlinarith [sq_nonneg (B*a+b), sq_nonneg B,
      mul_nonneg hr (sq_nonneg B), congrArg (fun z : ℝ => (1+B^2)*z) hn]
  unfold base
  rw [div_div]
  exact div_le_div_of_nonneg_left hm.le (by positivity)
    ((mul_le_mul plus minus (by positivity) (by positivity)).trans_eq (by ring))

/-- Positivity of the full corrected mixing density. Here d enumerates
the signed low shells; e includes both the high-frequency piece and
the optional annular perturbation. -/
theorem corrected_positive {M R A C B a b e : ℝ} (hm : 0 < M)
    (hr : 0 ≤ R) (hn : R^2 = a^2+b^2) (ha : 0 ≤ A)
    {d : ℕ → ℝ} (hd : ∀ k, |d k| ≤ A * shell R k)
    (he : |e| ≤ C/(1+R)^4)
    (budget : 2*A+C < M/(1+B^2)^2) :
    0 < base M B a b + (∑' k, d k) + e := by
  obtain ⟨hs, hsum⟩ := shell_sum hr ha hd
  have hneg := (summable_abs_iff.mp hs).neg.tsum_le_tsum
    (fun i => neg_le_abs (d i)) hs
  rw [tsum_neg] at hneg
  have hf := density_floor B a b hm hr hn
  have htot := div_lt_div_of_pos_right budget
    (show 0 < (1+R)^4 by positivity)
  rw [add_div] at htot
  linarith [neg_le_abs e]

#print axioms projection
#print axioms shell_bound
#print axioms shell_sum
#print axioms density_floor
#print axioms corrected_positive

end CauchyPartners

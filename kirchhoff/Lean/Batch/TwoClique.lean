import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-clique matching in Kirchhoff-index augmentation IV

The two eigenspaces are represented by elementary constant-plus-diagonal
matrices. We prove the inverse, the trace formula, and limiting values.
The electrical derivation of the two Gram matrices is not an assumption
about all graphs: it is the separate geometric calculation in Section 4.
-/
namespace Matching
open Finset Filter Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix with eigenvalues x off constants and y on constants. -/
def block (ι : Type*) [DecidableEq ι] (k x y : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (if i = j then x else 0) + (y - x) / k

omit [Fintype ι] in
lemma block_apply (k x y : ℝ) (i j : ι) :
    block ι k x y i j = (if i = j then x else 0) + (y-x)/k := rfl

lemma block_mul (k x y u v : ℝ) (hk : 0 < k) (hc : (Fintype.card ι : ℝ) = k) :
    block ι k x y * block ι k u v = block ι k (x*u) (y*v) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [block_apply, add_mul, mul_add, sum_add_distrib, ite_mul, mul_ite,
    mul_zero, zero_mul, sum_ite_eq, sum_ite_eq', mem_univ, ite_true, sum_const,
    card_univ, nsmul_eq_mul, hc]
  split_ifs <;> field_simp <;> ring

lemma block_one (ι : Type*) [DecidableEq ι] (k : ℝ) :
    block ι k 1 1 = 1 := by
  ext i j
  simp [block_apply, Matrix.one_apply]

lemma block_trace (k x y : ℝ) (hk : 0 < k) (hc : (Fintype.card ι : ℝ) = k) :
    (∑ i : ι, block ι k x y i i) = (k-1)*x+y := by
  simp only [block_apply, ite_true, sum_const, card_univ, nsmul_eq_mul, hc]
  field_simp
  ring

/-- `I + Dᵀ L⁺ D` from the two cliques and the joining path. -/
def impedance (ι : Type*) [DecidableEq ι] (N r : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) + r +
    (2/N) * ((if i = j then 1 else 0) + 1)

/-- `W Wᵀ` from the two opposite simplices and the path direction. -/
def energy (ι : Type*) [DecidableEq ι] (k r : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (r+1-4*(1-1/k)) + 4*((if i = j then 1 else 0)-1/k)

lemma impedance_block (ι : Type*) [DecidableEq ι] {k N r : ℝ} (hk : 0 < k) (hN : 0 < N) :
    impedance ι N r = block ι k (1+2/N) (1+k*r+2*(k+1)/N) := by
  ext i j
  simp only [impedance, Matrix.of_apply, block_apply]
  split_ifs <;> field_simp <;> ring

lemma energy_block (ι : Type*) [DecidableEq ι] {k r : ℝ} (hk : 0 < k) :
    energy ι k r = block ι k 4 (4+k*(r-3)) := by
  ext i j
  simp only [energy, Matrix.of_apply, block_apply]
  split_ifs <;> field_simp <;> ring


def gain (k N r : ℝ) : ℝ :=
  4*(k-1)/(1+2/N) + k*(r+1-4*(1-1/k))/(1+k*r+2*(k+1)/N)

/-- The trace of the inverse impedance times the energy Gram matrix. -/
theorem matching_trace {k N r : ℝ} (hc : (Fintype.card ι : ℝ) = k)
    (hk : 0 < k) (hN : 0 < N) (hr : 0 < r) :
    ∃ J : Matrix ι ι ℝ, J * impedance ι N r = 1 ∧ impedance ι N r * J = 1 ∧
      (∑ i : ι, (J * energy ι k r) i i) = gain k N r := by
  have ha : 1+2/N ≠ 0 := by positivity
  have hb : 1+k*r+2*(k+1)/N ≠ 0 := by positivity
  refine ⟨block ι k (1+2/N)⁻¹ (1+k*r+2*(k+1)/N)⁻¹, ?_, ?_, ?_⟩
  · rw [impedance_block ι hk hN, block_mul _ _ _ _ _ hk hc, inv_mul_cancel₀ ha,
      inv_mul_cancel₀ hb, block_one]
  · rw [impedance_block ι hk hN, block_mul _ _ _ _ _ hk hc, mul_inv_cancel₀ ha,
      mul_inv_cancel₀ hb, block_one]
  · rw [energy_block ι hk, block_mul _ _ _ _ _ hk hc, block_trace _ _ _ hk hc]
    have num : k * (r+1-4*(1-1/k)) = 4 + k*(r-3) := by field_simp; ring
    rw [gain, num]
    ring

/-- The shortfall from the extremal comparison splits into two positive terms. -/
lemma deficit {k N r : ℝ} (hk : 2 ≤ k) (hN : 0 < N) (hr : 0 < r) :
    (4*k-3) - gain k N r =
      8*(k-1)/(N+2) + (3*k-3+2*(k+1)/N)/(1+k*r+2*(k+1)/N) := by
  have hk' : 0 < k := by linarith
  have e₁ : 4*(k-1)-4*(k-1)/(1+2/N) = 8*(k-1)/(N+2) := by
    field_simp
    ring
  have e₂ : 1-k*(r+1-4*(1-1/k))/(1+k*r+2*(k+1)/N) =
      (3*k-3+2*(k+1)/N)/(1+k*r+2*(k+1)/N) := by
    field_simp
    ring
  unfold gain
  linarith

theorem deficit_bounds {k N r : ℝ} (hk : 2 ≤ k) (hN : k + 1 ≤ N) (hr : 0 < r) :
    0 < (4*k-3) - gain k N r ∧
    (4*k-3) - gain k N r < 8*(k-1)/N + 3/r := by
  have hk' : 0 < k := by linarith
  have hN' : 0 < N := by linarith
  have hv : 0 < k-1 := by linarith
  have hw : 0 < 3*k-3 := by linarith
  rw [deficit hk hN' hr]
  refine ⟨by positivity, add_lt_add ?_ ?_⟩
  · exact div_lt_div_of_pos_left (by positivity) hN' (by linarith)
  · have hu : 0 < 2*(k+1)/N := by positivity
    have ht : 2*(k+1)/N ≤ 2 := by rw [div_le_iff₀ hN']; linarith
    rw [div_lt_div_iff₀ (by positivity) hr]
    nlinarith [mul_le_mul_of_nonneg_right ht hr.le]


theorem gain_limit {k : ℝ} (hk : 2 ≤ k) {N r : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hr : Tendsto r atTop atTop) :
    Tendsto (fun a => gain k (N a) (r a)) atTop (𝓝 (4*k-3)) := by
  have h := (hN.const_div_atTop (8*(k-1))).add (hr.const_div_atTop 3)
  rw [zero_add] at h
  have hb := ((hN.eventually (eventually_ge_atTop (k+1))).and
    (hr.eventually (eventually_gt_atTop 0))).mono fun i hi => deficit_bounds hk hi.1 hi.2
  have hd : Tendsto (fun a => (4*k-3)-gain k (N a) (r a)) atTop (𝓝 0) :=
    squeeze_zero' (hb.mono fun _ hh => hh.1.le) (hb.mono fun _ hh => hh.2.le) h
  simpa using hd.const_sub (4*k-3)

/-- The squeeze from a comparison matching to an optimum. All quantities in
the assumptions are normalized by the positive gain of that comparison.
The two vanishing errors are what the electrical realization supplies. -/
theorem sharpness {k : ℝ} (hk : 2 ≤ k)
    {N r first total optimum single greedy : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hr : Tendsto r atTop atTop)
    (hf : Tendsto first atTop (𝓝 1)) (ht : Tendsto total atTop (𝓝 k))
    (hs : Tendsto (fun a => single a - first a / gain k (N a) (r a)) atTop (𝓝 0))
    (hg : Tendsto (fun a => greedy a - total a / gain k (N a) (r a)) atTop (𝓝 0))
    (ho : ∀ᶠ a in atTop, 1 ≤ optimum a ∧ optimum a ≤ (4*k-3)*single a) :
    Tendsto (fun a => optimum a / single a) atTop (𝓝 (4*k-3)) ∧
    Tendsto (fun a => greedy a / optimum a) atTop (𝓝 (k/(4*k-3))) := by
  have hp : 4*k-3 ≠ 0 := by linarith
  have h := gain_limit hk hN hr
  have A : Tendsto single atTop (𝓝 (1/(4*k-3))) := by
    simpa using hs.add (hf.div h hp)
  have B : Tendsto greedy atTop (𝓝 (k/(4*k-3))) := by
    simpa using hg.add (ht.div h hp)
  have U := A.const_mul (4*k-3)
  rw [one_div, mul_inv_cancel₀ hp] at U
  have C : Tendsto optimum atTop (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds U (ho.mono fun _ hx => hx.1) (ho.mono fun _ hx => hx.2)
  constructor
  · have h₁ := C.div A (one_div_ne_zero hp)
    rw [show 1/(1/(4*k-3)) = 4*k-3 by simp] at h₁
    exact h₁
  · have h₂ := B.div C one_ne_zero
    rw [div_one] at h₂
    exact h₂

#print axioms matching_trace
#print axioms deficit_bounds
#print axioms gain_limit
#print axioms sharpness

end
end Matching

import MeshOneKirchhoff
/-! Sampling, unperturbed null readings, and exact readings of the
postfault Kirchhoff state. -/
namespace Mesh.One
open Finset
variable {n : ℕ} {v w : Field} {τ : ℝ}

noncomputable def loc (n i : ℕ) : ℝ := ((i:ℝ) + 1/2 - n/2) / n
noncomputable def grid (n : ℕ) (p : ℝ → ℝ → ℝ) : Field :=
  fun i j => p (loc n i) (loc n j)

theorem on_grid (e : Branch n) (p : ℝ → ℝ → ℝ) :
    drop e (grid n p) = grad e p := by
  have hn := e.pos.ne'
  cases hv : e.vert <;>
    simp only [drop, grid, loc, headX, headY, grad, X, Y, hv, Bool.false_eq_true,
               ite_true, ite_false, Nat.cast_add, Nat.cast_one] <;>
    congr 2 <;> field_simp <;> ring

theorem grid_ramp (n : ℕ) :
    grid n p₀ = ramp (1/n) ((1-n)/n) := by
  funext i j
  unfold grid p₀ loc ramp
  ring

theorem drive_charge (hn : 2 ≤ n) :
    budget n (grid n p₀) = 2*((n:ℝ)-1)/n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [grid_ramp, ramp_budget (by omega : 1 ≤ m), Nat.cast_succ,
        add_sub_cancel_right, abs_of_pos (by positivity)]
    ring

theorem null_skew (n : ℕ) (p : ℝ → ℝ → ℝ) (hp : ∀ i j, p i j = -p j i) :
    dot n (grid n p₀) (lap n (grid n p)) = 0 := by
  have hl : tr (lap n (grid n p₀)) = lap n (grid n p₀) := by
    rw [grid_ramp]
    funext i j
    change lap _ _ j i = lap _ _ i j
    rw [lap, lap, ramp_tr]
    exact add_comm _ _
  have htr : tr (grid n p) = fun i j => (-1)*grid n p i j := by
    funext i j
    unfold tr grid
    rw [hp (loc n j), neg_one_mul]
  rw [green]
  have ht := dot_tr n (lap n (grid n p₀)) (grid n p)
  rw [hl, htr, dot_scale, dot_comm] at ht
  linarith

theorem sum_loc (n : ℕ) : ∑ i ∈ range n, loc n i = 0 := by
  have aux (k : ℕ) : ∑ i ∈ range k, ((i:ℝ)+1/2) = (k:ℝ)^2/2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      ring
  unfold loc
  simp only [show ∀ a : ℝ, a / n = a * (n:ℝ)⁻¹ by intro a; exact div_eq_mul_inv _ _, ← sum_mul]
  rw [sum_sub_distrib, aux, sum_const, card_range, nsmul_eq_mul]
  ring

theorem null_cross (n : ℕ) :
    dot n (grid n p₀) (lap n (grid n p₃)) = 0 := by
  rw [green, grid_ramp]
  cases n with
  | zero => simp [dot, total]
  | succ m =>
    let a : ℝ := 1/((m:ℝ)+1)
    let n := m+1
    have hz : total n (fun i j => a * pole m i * loc n i * loc n j) = 0 := by
      unfold total
      simp only [← mul_sum, sum_loc, mul_zero, sum_const_zero]
    have hy : total n (fun i j => a * pole m j * loc n j * loc n i) = 0 :=
      (total_tr n (fun i j => a * pole m i * loc n i * loc n j)).trans hz
    calc
      _ = total n (fun i j => a * pole m i * loc n i * loc n j +
                          a * pole m j * loc n j * loc n i) := by
        unfold dot total
        refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
        dsimp only [grid, p₃]
        rw [ramp_lap _ _ (mem_range.mp hi) (mem_range.mp hj)]
        unfold a n
        rw [Nat.cast_succ]
        ring
      _ = _ := by rw [total_add, hz, hy, zero_add]

noncomputable def observe (n : ℕ) (v : Field) : Triple :=
  let s := fun p => dot n v (lap n (grid n p)) / 2
  (s p₁, s p₂, s p₃)

theorem null (n : ℕ) : observe n (grid n p₀) = (0,0,0) := by
  simp [observe, null_skew n p₁ (by intros; unfold p₁; ring),
    null_skew n p₂ (by intros; unfold p₂; ring), null_cross]

theorem physical_read {e : Branch n}
    (h : State e τ (grid n p₀) v) (hw : Dipole e w)
    (hd : 1 - τ * drop e w ≠ 0) :
    observe n v = code e (amp n τ (drop e w)) := by
  rw [← read_eq]
  simp [observe, read, rank_one h hw hd, null_skew n p₁ (by intros; unfold p₁; ring),
    null_skew n p₂ (by intros; unfold p₂; ring), null_cross, on_grid]

#print axioms Mesh.One.null
#print axioms Mesh.One.physical_read
end Mesh.One

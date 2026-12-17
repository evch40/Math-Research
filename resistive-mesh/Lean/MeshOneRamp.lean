import MeshOneCut

/-! Exact total variation of the anti-diagonal drive, including corners. -/
namespace Mesh.One
open Finset
variable {n m : ℕ} {v : Field} {a : ℝ}

def pole (m i : ℕ) : ℝ := (if i=m then 1 else 0) - (if i=0 then 1 else 0)

theorem pole_sum (m : ℕ) : ∑ i ∈ range (m+1), pole m i = 0 := by
  simp [pole, sum_sub_distrib]

theorem pole_abs {m : ℕ} (hm : 1 ≤ m) : ∑ i ∈ range (m+1), |pole m i| = 2 := by
  have h (i : ℕ) : |pole m i| = (if i=m then (1:ℝ) else 0) +
      (if i=0 then 1 else 0) := by
    unfold pole
    split_ifs <;> first | omega | norm_num
  simp [h, sum_add_distrib]
  norm_num

theorem pole_pair (m i j : ℕ) :
    |pole m i + pole m j| =
    |pole m i| + |pole m j| + pole m i * pole m j - |pole m i| * |pole m j| := by
  unfold pole
  split_ifs <;> norm_num

theorem pole_budget (hm : 1 ≤ m) :
    total (m+1) (fun i j => |pole m i + pole m j|) = 4 * m := by
  unfold total
  simp only [pole_pair, sum_sub_distrib, sum_add_distrib, ← mul_sum,
             pole_sum, pole_abs hm, mul_zero, sum_const_zero, sum_const,
             nsmul_eq_mul, card_range, ← sum_mul]
  push_cast
  ring

def ramp (a c : ℝ) : Field := fun i j => a * ((i:ℝ) + j) + c

theorem ramp_tr (a c : ℝ) : tr (ramp a c) = ramp a c := by
  funext i j
  simp [tr, ramp, add_comm]

theorem ramp_jump (m i j : ℕ) (a c : ℝ) :
    jump (m+1) (ramp a c i) j = if j < m then a else 0 := by
  simp only [jump, ramp, Nat.succ_lt_succ_iff]
  split
  · push_cast
    ring
  · rfl

theorem ramp_line (a c : ℝ) (i : ℕ) {j : ℕ} (hj : j < m+1) :
    line (m+1) (ramp a c i) j = a * pole m j := by
  simp only [line, ramp_jump, pole]
  split_ifs <;> first | omega | ring1

theorem ramp_lap (a c : ℝ) {i j : ℕ} (hi : i < m+1) (hj : j < m+1) :
    lap (m+1) (ramp a c) i j = a * (pole m i + pole m j) := by
  rw [lap, ramp_tr, ramp_line _ _ _ hj, ramp_line _ _ _ hi]
  ring

theorem ramp_budget (hm : 1 ≤ m) (a c : ℝ) :
    budget (m+1) (ramp a c) = 2 * m * |a| := by
  have ht : total (m+1) (fun i j => |lap (m+1) (ramp a c) i j|) =
      |a| * total (m+1) (fun i j => |pole m i + pole m j|) := by
    unfold total
    simp only [mul_sum]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [ramp_lap _ _ (mem_range.mp hi) (mem_range.mp hj), abs_mul]
  unfold budget
  rw [ht, pole_budget hm]
  ring

/-- Centered X+Y at the vertices, with slope normalized to unit budget. -/
noncomputable def optimal (n : ℕ) : Field :=
  ramp (1/(2*((n:ℝ)-1))) (-1/2)

theorem attain (hn : 2 ≤ n) : budget n (optimal n) = 1 ∧
    (∀ i j, optimal n i (j+1) - optimal n i j = 1/(2*((n:ℝ)-1))) ∧
    (∀ i j, optimal n (i+1) j - optimal n i j = 1/(2*((n:ℝ)-1))) := by
  cases n with
  | zero => omega
  | succ m =>
    have hm : 1 ≤ m := by omega
    have hpos : (0:ℝ) < m := by exact_mod_cast hm
    refine ⟨?_, ?_, ?_⟩
    · rw [optimal, ramp_budget hm, Nat.cast_succ, add_sub_cancel_right, abs_of_pos (by positivity)]
      field_simp
    · intro i j
      unfold optimal ramp
      push_cast
      ring
    · intro i j
      unfold optimal ramp
      push_cast
      ring

#print axioms Mesh.One.ramp_budget
#print axioms Mesh.One.attain
end Mesh.One

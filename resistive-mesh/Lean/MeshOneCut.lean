import MeshOne
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Kirchhoff maximin inequality. Vertex fields are total functions; all
differences, current sums, and hypotheses restrict to [0,n) × [0,n). -/
namespace Mesh.One
open Finset
abbrev Field := ℕ → ℕ → ℝ
variable {n : ℕ} {v : Field} {a : ℝ}

def tr (v : Field) : Field := fun i j => v j i
def jump (n : ℕ) (w : ℕ → ℝ) (i : ℕ) := if i+1 < n then w (i+1) - w i else 0
def line (n : ℕ) (w : ℕ → ℝ) (i : ℕ) :=
  (if i = 0 then 0 else jump n w (i-1)) - jump n w i
def lap (n : ℕ) (v : Field) : Field := fun i j => line n (v i) j + line n (tr v j) i

noncomputable def total (n : ℕ) (v : Field) :=
  ∑ i ∈ range n, ∑ j ∈ range n, v i j

noncomputable def budget (n : ℕ) (v : Field) :=
  total n (fun i j => |lap n v i j|) / 2

noncomputable def cut (n : ℕ) (v : Field) :=
  ∑ i ∈ range n, ∑ j ∈ range n, if i+j+1 < n then v i j else 0

theorem telescope (n : ℕ) (w : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range (m+1), line n w j = -jump n w m := by
  induction m with
  | zero => simp [line]
  | succ m ih =>
    rw [sum_range_succ, ih, line, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]
    ring

theorem total_tr (n : ℕ) (v : Field) : total n (tr v) = total n v := by
  unfold total tr
  rw [sum_comm]

theorem cut_tr (n : ℕ) (v : Field) : cut n (tr v) = cut n v := by
  unfold cut tr
  rw [sum_comm]
  simp [Nat.add_comm]

theorem total_add (n : ℕ) (v w : Field) :
    total n (fun i j => v i j + w i j) = total n v + total n w := by
  simp [total, sum_add_distrib]

theorem cut_add (n : ℕ) (v w : Field) :
    cut n (fun i j => v i j + w i j) = cut n v + cut n w := by
  unfold cut
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split <;> simp

theorem total_line (n : ℕ) (v : Field) :
    total n (fun i => line n (v i)) = 0 := by
  cases n with
  | zero => simp [total]
  | succ m =>
    unfold total
    apply sum_eq_zero
    intro i _
    rw [telescope, jump, ite_eq_right (lt_irrefl _), neg_zero]

theorem balanced (n : ℕ) (v : Field) : total n (lap n v) = 0 := by
  unfold lap
  rw [total_add, total_line, zero_add]
  exact (total_tr n (fun i => line n (tr v i))).trans (total_line n (tr v))

theorem cut_current (n : ℕ) (v : Field) : -cut n (lap n v) ≤ budget n v := by
  have bound :
      total n (lap n v) - 2*cut n (lap n v) ≤ total n (fun i j => |lap n v i j|) := by
    unfold total cut
    simp only [mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    split
    · linarith [neg_le_abs (lap n v i j)]
    · simpa using le_abs_self (lap n v i j)
  rw [balanced] at bound
  unfold budget
  linarith

theorem cut_lines (m : ℕ) (v : Field)
    (h : ∀ i j : ℕ, i < m+1 → j+1 < m+1 → a ≤ v i (j+1) - v i j) :
    cut (m+1) (fun i => line (m+1) (v i)) ≤ -(m:ℝ) * a := by
  unfold cut
  rw [sum_range_succ]
  have hz : ∑ j ∈ range (m+1), (if m+j+1 < m+1 then line (m+1) (v m) j else 0) = 0 := by
    apply sum_eq_zero
    intro j _
    exact ite_eq_right (by omega)
  rw [hz, add_zero]
  calc
    _ ≤ ∑ _ ∈ range m, -a := by
      apply sum_le_sum
      intro i hi
      rw [← sum_filter]
      have hx : i < m := mem_range.mp hi
      have eq : {j ∈ range (m+1) | i+j+1 < m+1} = range (m-1-i+1) := by
        ext j
        simp only [mem_filter, mem_range]
        omega
      rw [eq, telescope, jump, ite_eq_left (by omega)]
      exact neg_le_neg (h i _ (by omega) (by omega))
    _ = _ := by simp

/-- No drive with total injected current at most one can guarantee a
larger *same-sign* directional voltage drop in both axes. -/
theorem maximin (hn : 2 ≤ n) (hu : budget n v ≤ 1)
    (hy : ∀ i j : ℕ, i < n → j+1 < n → a ≤ v i (j+1) - v i j)
    (hx : ∀ i j : ℕ, j < n → i+1 < n → a ≤ v (i+1) j - v i j) :
    2*((n:ℝ)-1)*a ≤ 1 := by
  cases n with
  | zero => omega
  | succ m =>
    have h1 := cut_lines m v hy
    have h2 := cut_lines m (tr v) (a:=a) (fun i j hi hj => hx j i hi hj)
    have h3 := (cut_current _ _).trans hu
    unfold lap at h3
    rw [cut_add] at h3
    have h4 := cut_tr (m+1) (fun i => line (m+1) (tr v i))
    unfold tr at h2 h4 h3
    push_cast
    linarith

#print axioms Mesh.One.maximin
end Mesh.One

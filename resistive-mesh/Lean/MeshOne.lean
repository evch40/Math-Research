import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One-drive encoding on actual lattice edges.  The network-to-gradient
identity is separated from this file's exact polynomial evaluation. -/
namespace Mesh.One

/-- Edge at the lower (for vertical) or left (for horizontal) vertex (i,j). -/
structure Branch (n : ℕ) where
  vert : Bool
  i : ℕ
  j : ℕ
  hi : i < n
  hj : j < n
  up : if vert then j+1 < n else i+1 < n

variable {n : ℕ}

theorem Branch.pos (e : Branch n) : 0 < (n : ℝ) := by
  exact_mod_cast Nat.zero_lt_of_lt e.hi

noncomputable def X (e : Branch n) : ℝ :=
  ((e.i : ℝ) + (if e.vert then 1/2 else 1) - n/2) / n

noncomputable def Y (e : Branch n) : ℝ :=
  ((e.j : ℝ) + (if e.vert then 1 else 1/2) - n/2) / n

private theorem center_bound {i : ℕ} (hi : i < n)
    {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    |((i : ℝ) + a - n/2) / n| ≤ 1/2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hi
  have hu : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  rw [abs_div, abs_of_pos hn, div_le_iff₀ hn, abs_le]
  constructor <;> linarith

theorem X_bound (e : Branch n) : |X e| ≤ 1/2 := by
  apply center_bound e.hi <;> split <;> norm_num

theorem Y_bound (e : Branch n) : |Y e| ≤ 1/2 := by
  apply center_bound e.hj <;> split <;> norm_num

private theorem center_gap {i j : ℕ} (hn : (0 : ℝ) < n) (hij : i ≠ j) (a : ℝ) :
    1 / (n : ℝ) ≤ |((i : ℝ) + a - n/2) / n - ((j : ℝ) + a - n/2) / n| := by
  rw [← sub_div, abs_div, abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  rcases Nat.lt_or_gt_of_ne hij with hij | hij
  · have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    linarith [neg_le_abs (((i : ℝ) + a - n/2) - ((j : ℝ) + a - n/2))]
  · have h : (j : ℝ) + 1 ≤ i := by exact_mod_cast hij
    linarith [le_abs_self (((i : ℝ) + a - n/2) - ((j : ℝ) + a - n/2))]

theorem grid_gap {e f : Branch n} (h : e ≠ f) (hv : e.vert = f.vert) :
    1 / (n : ℝ) ≤ |X e - X f| ∨ 1 / (n : ℝ) ≤ |Y e - Y f| := by
  by_cases hi : e.i = f.i
  · have hj : e.j ≠ f.j := by
      intro hj
      apply h
      cases e
      cases f
      simp_all
    right
    unfold Y
    rw [hv]
    exact center_gap e.pos hj _
  · left
    unfold X
    rw [hv]
    exact center_gap e.pos hi _

theorem grid_offsets {e f : Branch n} (hv : e.vert = f.vert) :
    (n : ℝ) * (X e - X f) = (((e.i : ℤ) - f.i : ℤ) : ℝ) ∧
    (n : ℝ) * (Y e - Y f) = (((e.j : ℤ) - f.j : ℤ) : ℝ) := by
  have hn := e.pos.ne'
  unfold X Y
  rw [hv]
  push_cast
  constructor <;> field_simp <;> ring

/-- Current field and three summary fields, before normalization. -/
def p₀ (x y : ℝ) := x + y
def p₁ (x y : ℝ) := x - y
noncomputable def p₂ (x y : ℝ) := (x^2 - y^2)/2
def p₃ (x y : ℝ) := x * y

/-- Exact positive-endpoint minus negative-endpoint voltage on this edge. -/
noncomputable def grad (e : Branch n) (p : ℝ → ℝ → ℝ) :=
  if e.vert then p (X e) (Y e + 1/(2*n)) - p (X e) (Y e - 1/(2*n))
  else p (X e + 1/(2*n)) (Y e) - p (X e - 1/(2*n)) (Y e)

abbrev Triple := ℝ × ℝ × ℝ

noncomputable def code (e : Branch n) (A : ℝ) : Triple :=
  if e.vert then (-A, -(A * Y e), A * X e) else (A, A * X e, A * Y e)

noncomputable def amp (n : ℕ) (t ρ : ℝ) := t / (4 * (n : ℝ)^2 * (1 - t*ρ))

/-- The baseline-subtracted readings, on applying the single-branch
rank-one inverse identity with both current and sense normalized by 2. -/
noncomputable def read (e : Branch n) (t ρ : ℝ) : Triple :=
  let q := fun p => (t / (1 - t*ρ)) * (grad e p₀ / 2) * (grad e p / 2)
  (q p₁, q p₂, q p₃)

theorem read_eq (e : Branch n) (t ρ : ℝ) :
    read e t ρ = code e (amp n t ρ) := by
  rcases Bool.eq_false_or_eq_true e.vert with h | h <;>
    simp [read, grad, code, h, p₀, p₁, p₂, p₃, amp, div_eq_mul_inv] <;>
    constructor <;> first | ring1 | constructor <;> ring1

theorem amp_lower {t₀ t ρ : ℝ} (hn : 0 < (n : ℝ))
    (h₀ : 0 < t₀) (ht : t₀ ≤ t) (hu : t ≤ 1) (hr : 0 ≤ ρ) (hs : ρ ≤ 3/4) :
    t₀ / (4 * (n : ℝ)^2) ≤ amp n t ρ := by
  have htt := h₀.trans_le ht
  have htr := mul_nonneg htt.le hr
  have h1 : t * ρ ≤ 1 * ρ := mul_le_mul_of_nonneg_right hu hr
  have hd : 0 < 1 - t*ρ := by linarith
  have hn2 : 0 < 4 * (n : ℝ)^2 := by positivity
  unfold amp
  rw [div_le_div_iff₀ hn2 (mul_pos hn2 hd)]
  calc
    _ ≤ t₀ * (4 * n^2 * 1) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith) hn2.le) h₀.le
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right ht hn2.le

#print axioms Mesh.One.read_eq
#print axioms Mesh.One.grid_gap
#print axioms Mesh.One.amp_lower
end Mesh.One

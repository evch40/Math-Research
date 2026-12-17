import MeshOneRamp
/-! Self-adjointness and one-bond response from the vertex Kirchhoff equations. -/
namespace Mesh.One
open Finset
variable {n : ℕ} {u v w : Field} {τ : ℝ}

noncomputable def dot (n : ℕ) (u v : Field) := total n (fun i j => u i j * v i j)

theorem dot_comm (n : ℕ) (u v : Field) : dot n u v = dot n v u := by
  simp only [dot, mul_comm]

theorem dot_tr (n : ℕ) (u v : Field) : dot n (tr u) (tr v) = dot n u v :=
  total_tr n (fun i j => u i j * v i j)

theorem dot_add (n : ℕ) (u v w : Field) :
    dot n u (fun i j => v i j + w i j) = dot n u v + dot n u w := by
  simp [dot, mul_add, total_add]

theorem dot_scale (n : ℕ) (u v : Field) (c : ℝ) :
    dot n u (fun i j => c * v i j) = c * dot n u v := by
  simp only [dot, total, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem dot_congr (u : Field) (h : ∀ i j, i < n → j < n → v i j = w i j) :
    dot n u v = dot n u w := by
  unfold dot total
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  exact congrArg (u i j * ·) (h i j (mem_range.mp hi) (mem_range.mp hj))

theorem parts (n m : ℕ) (f g : ℕ → ℝ) :
    ∑ i ∈ range (m+1), f i * line n g i =
      (∑ i ∈ range m, jump n f i * jump n g i) - f m * jump n g m := by
  induction m with
  | zero => simp [line]
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ _ m, line,
        ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]
    unfold jump
    split_ifs <;> ring

theorem line_comm (n : ℕ) (f g : ℕ → ℝ) :
    ∑ i ∈ range n, f i * line n g i = ∑ i ∈ range n, g i * line n f i := by
  cases n with
  | zero => rfl
  | succ m =>
    rw [parts, parts, show jump (m+1) f m = 0 by simp [jump],
        show jump (m+1) g m = 0 by simp [jump]]
    simp only [mul_zero, mul_comm]

theorem dot_line (n : ℕ) (u v : Field) :
    dot n u (fun i => line n (v i)) = dot n v (fun i => line n (u i)) := by
  unfold dot total
  refine sum_congr rfl fun i _ => ?_
  exact line_comm n (u i) (v i)

theorem green (n : ℕ) (u v : Field) :
    dot n u (lap n v) = dot n v (lap n u) := by
  unfold lap
  rw [dot_add, dot_add, dot_line]
  congr 1
  exact (dot_tr n (tr u) (fun i => line n (tr v i))).trans
    ((dot_line n (tr u) (tr v)).trans (dot_tr n (tr v) (fun i => line n (tr u i))).symm)

def point (x y : ℕ) : Field := fun i j => if x=i ∧ y=j then 1 else 0

theorem dot_point (u : Field) {x y : ℕ} (hx : x < n) (hy : y < n) :
    dot n u (point x y) = u x y := by
  simp [dot, total, point, ite_and, mul_ite, hx, hy]

def headX (e : Branch n) := if e.vert then e.i else e.i+1
def headY (e : Branch n) := if e.vert then e.j+1 else e.j

def drop (e : Branch n) (f : Field) := f (headX e) (headY e) - f e.i e.j

def bond (e : Branch n) : Field :=
  fun i j => point (headX e) (headY e) i j + (-1)*point e.i e.j i j

theorem dot_bond (u : Field) (e : Branch n) : dot n u (bond e) = drop e u := by
  have hup := e.up
  have hx : headX e < n := by
    unfold headX
    split
    · exact e.hi
    · simp_all
  have hy : headY e < n := by
    unfold headY
    split
    · simp_all
    · exact e.hj
  unfold bond drop
  rw [dot_add, dot_scale, dot_point u hx hy, dot_point u e.hi e.hj]
  ring

/-- Postfault node equations for current (L u)/2, including boundaries.
No gauge convention is needed. -/
def State (e : Branch n) (τ : ℝ) (u v : Field) : Prop :=
  ∀ i j, i < n → j < n → lap n v i j =
    (1/2) * lap n u i j + (τ * drop e v) * bond e i j

/-- Intact unit dipole solution; its own voltage drop is effective resistance. -/
def Dipole (e : Branch n) (w : Field) : Prop :=
  ∀ i j, i < n → j < n → lap n w i j = bond e i j

theorem State.test {e : Branch n} (h : State e τ u v) (f : Field) :
    dot n v (lap n f) = (1/2) * dot n u (lap n f) + (τ * drop e v) * drop e f := by
  rw [green n v, dot_congr f h, dot_add, dot_scale, dot_scale,
      green n f u, dot_bond]

theorem State.dipole {e : Branch n} (h : State e τ u v) (hw : Dipole e w) :
    (1 - τ * drop e w) * drop e v = drop e u / 2 := by
  have ht := h.test w
  rw [dot_congr v hw, dot_congr u hw, dot_bond, dot_bond] at ht
  linarith

theorem rank_one {e : Branch n} (h : State e τ u v) (hw : Dipole e w)
    (hd : 1 - τ * drop e w ≠ 0) (f : Field) :
    dot n v (lap n f) / 2 = dot n u (lap n f) / 4 +
      (τ / (1 - τ * drop e w)) * (drop e u / 2) * (drop e f / 2) := by
  rw [h.test, ← h.dipole hw]
  field_simp
  ring

#print axioms Mesh.One.green
#print axioms Mesh.One.rank_one
end Mesh.One

import MeshOneNull
/-! Each of the four polynomial fields gives a balanced perimeter vector
with positive part at most one after division by two. -/
namespace Mesh.One
open Finset
variable {m n : ℕ}

private theorem loc_bound {i : ℕ} (hi : i < n) : |loc n i| ≤ 1/2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hi
  have hu : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  rw [loc, abs_div, abs_of_pos hn, div_le_iff₀ hn, abs_le]
  constructor <;> linarith

private noncomputable def poly (n : ℕ) (a b c : ℝ) (i : ℕ) :=
  a * (loc n i)^2/2 + b * loc n i + c

private theorem poly_jump (a b c : ℝ) {j : ℕ} (h : j+1 < n) :
    jump n (poly n a b c) j =
      a*((j:ℝ)+1)/n^2 + (b - a/2)/n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt h
  rw [jump, ite_eq_left h]
  unfold poly loc
  push_cast
  field_simp
  ring

private theorem poly_at (a b c : ℝ) (hm : 1 ≤ m) {j : ℕ} (hj : j<m+1) :
    line (m+1) (poly (m+1) a b c) j =
      -a/((m:ℝ)+1)^2 + (a/2 * |pole m j| + b * pole m j) / ((m:ℝ)+1) := by
  cases j with
  | zero =>
    rw [line, ite_eq_left rfl, poly_jump _ _ _ (by omega)]
    simp only [pole, ite_eq_right (show 0 ≠ m by omega), ite_true, zero_sub, abs_neg,
      abs_one, Nat.cast_succ, Nat.cast_zero]
    ring
  | succ j =>
    rw [line, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel,
        poly_jump _ _ _ (by omega)]
    by_cases h : j+1=m
    · rw [show jump (m+1) (poly (m+1) a b c) (j+1) = 0 by simp [jump, h]]
      subst m
      simp only [pole, ite_eq_right (Nat.succ_ne_zero _), ite_true, sub_zero, abs_one]
      push_cast
      field_simp
      ring
    · rw [poly_jump _ _ _ (by omega)]
      simp only [pole, ite_eq_right (Nat.succ_ne_zero _), ite_eq_right h, sub_zero, abs_zero]
      push_cast
      ring

private theorem poly_bound (a b c : ℝ) (hm : 1 ≤ m)
    (hb : |a|/2+|b| ≤ 1) {j : ℕ} (hj : j<m+1) :
    |line (m+1) (poly (m+1) a b c) j + a/((m:ℝ)+1)^2| ≤
      |pole m j| / ((m:ℝ)+1) := by
  have hn : 0 < (m:ℝ)+1 := by positivity
  rw [poly_at a b c hm hj, neg_div, neg_add_cancel_comm, abs_div, abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2), ← add_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (abs_nonneg (pole m j))

/-- Conditions for one row and column of each harmonic polynomial. -/
private def Harmonic (n : ℕ) (p : ℝ → ℝ → ℝ) :=
  ∀ x y : ℝ, |x| ≤ 1/2 → |y| ≤ 1/2 →
    ∃ a b c d e : ℝ, |a|/2+|b| ≤ 1 ∧ |-a|/2+|d| ≤ 1 ∧
      (∀ i, p x (loc n i) = poly n a b c i) ∧
      (∀ i, p (loc n i) y = poly n (-a) d e i)

private theorem lap_bound {p : ℝ → ℝ → ℝ} (hm : 1 ≤ m)
    (hp : Harmonic (m+1) p) {i j : ℕ} (hi : i<m+1) (hj : j<m+1) :
    |lap (m+1) (grid (m+1) p) i j| ≤
      (|pole m i| + |pole m j|) / ((m:ℝ)+1) := by
  obtain ⟨a,b,c,d,e,hb,hd,ht,hs⟩ := hp _ _ (loc_bound hi) (loc_bound hj)
  have hrow : grid (m+1) p i = poly (m+1) a b c := funext ht
  have hcol : tr (grid (m+1) p) j = poly (m+1) (-a) d e := funext hs
  rw [lap, hrow, hcol, add_comm, add_div]
  apply le_trans _ (add_le_add (poly_bound (-a) d e hm hd hi) (poly_bound a b c hm hb hj))
  apply le_trans _ (abs_add_le _ _)
  apply le_of_eq
  congr 1
  ring

/-- The applied vector L(grid p)/2 has zero sum, vanishes off the perimeter
and has half-L1 norm at most one. -/
def Admissible (n : ℕ) (p : ℝ → ℝ → ℝ) : Prop :=
  total n (lap n (grid n p)) = 0 ∧
  (∀ i j, 0 < i → i+1 < n → 0 < j → j+1 < n → lap n (grid n p) i j = 0) ∧
  budget n (grid n p) ≤ 2

private theorem permitted {p : ℝ → ℝ → ℝ} (hn : 2 ≤ n) (hp : Harmonic n p) :
    Admissible n p := by
  cases n with
  | zero => omega
  | succ m =>
    have hm : 1 ≤ m := by omega
    refine ⟨balanced _ _,?_,?_⟩
    · intro i j hi hi' hj hj'
      have h := lap_bound hm hp (show i<m+1 by omega) (show j<m+1 by omega)
      have h1 : pole m i = 0 := by
        simp [pole, show i ≠ m by omega, hi.ne']
      have h2 : pole m j = 0 := by
        simp [pole, show j ≠ m by omega, hj.ne']
      simpa [h1,h2] using h
    · unfold budget total
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      apply le_trans (b := ∑ i ∈ range (m+1), ∑ j ∈ range (m+1),
           (|pole m i|+|pole m j|)/((m:ℝ)+1))
      · exact sum_le_sum fun _ hi => sum_le_sum fun _ hj => lap_bound hm hp
          (mem_range.mp hi) (mem_range.mp hj)
      · simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, pole_abs hm, sum_const,
          nsmul_eq_mul, card_range, ← mul_sum]
        push_cast
        apply le_of_eq
        field_simp
        ring

theorem all_perimeter (hn : 2 ≤ n) :
    Admissible n p₀ ∧ Admissible n p₁ ∧ Admissible n p₂ ∧ Admissible n p₃ := by
  refine ⟨permitted hn ?_,permitted hn ?_,permitted hn ?_,permitted hn ?_⟩
  · intro x y _ _
    refine ⟨0,1,x,1,y,by norm_num,by norm_num,?_,?_⟩ <;>
      intro i <;> unfold poly p₀ <;> ring
  · intro x y _ _
    refine ⟨0,-1,x,1,-y,by norm_num,by norm_num,?_,?_⟩ <;>
      intro i <;> unfold poly p₁ <;> ring
  · intro x y _ _
    refine ⟨-1,0,x^2/2,0,-y^2/2,by norm_num,by norm_num,?_,?_⟩ <;>
      intro i <;> unfold poly p₂ <;> ring
  · intro x y hx hy
    refine ⟨0,x,0,y,0,?_,?_,?_,?_⟩
    · rw [abs_zero]
      linarith
    · rw [neg_zero, abs_zero]
      linarith
    · intro i
      unfold poly p₃
      ring
    · intro i
      unfold poly p₃
      ring

#print axioms Mesh.One.all_perimeter
end Mesh.One

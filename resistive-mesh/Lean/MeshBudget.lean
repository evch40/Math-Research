import MeshCircuit

/-! Boundary support and absolute budgets for the two-drive code.
At each boundary vertex the grid Laplacian is a sum of the missed
one-step differences of a harmonic polynomial. We bound those differences
at their midpoints, up to and including the four corners. -/
namespace Mesh.Two
open Mesh.One Finset
noncomputable section
variable {n m : ℕ} {p : ℝ → ℝ → ℝ} {r a b : ℝ}

/-- The actual source or voltage weight is the Laplacian of v. -/
def Permitted (n : ℕ) (v : Field) (M : ℝ) :=
  total n (lap n v) = 0 ∧
  (∀ i j, 0<i → i+1<n → 0<j → j+1<n → lap n v i j = 0) ∧
  budget n v ≤ M

private def central (f : ℝ → ℝ) (x h : ℝ) := 2*f x-f (x-h)-f (x+h)

private def Controlled (p : ℝ → ℝ → ℝ) (a b : ℝ) :=
  (∀ x y h, central (fun z => p z y) x h + central (p x) y h = 0) ∧
  ∀ x y h : ℝ, |x|+|h|/2≤1/2 → |y|+|h|/2≤1/2 → |h|≤1/2 →
    |p (x+h) y-p x y| ≤ a*|h| ∧ |p x (y+h)-p x y| ≤ b*|h|

private theorem next (n i : ℕ) : loc n (i+1) = loc n i + 1/(n:ℝ) := by
  unfold loc
  push_cast
  ring

private theorem valid {i : ℕ} (hi : i<n) : |loc n i|+1/(n:ℝ)/2 ≤ 1/2 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hi
  have hu : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
  rw [← le_sub_iff_add_le,loc,abs_div,abs_of_pos hn,div_le_iff₀ hn,abs_le]
  constructor <;> field_simp <;> nlinarith

private theorem line_bound (f : ℝ → ℝ) (hm : 1 ≤ m) {i : ℕ} (hi : i<m+1)
    (hd : ∀ h : ℝ, |h|=1/((m:ℝ)+1) →
      |f (loc (m+1) i+h)-f (loc (m+1) i)| ≤ a*|h|) :
    |line (m+1) (fun k => f (loc (m+1) k)) i -
      central f (loc (m+1) i) (1/((m:ℝ)+1))| ≤
      (a*|pole m i|)/((m:ℝ)+1) := by
  let h := 1/((m:ℝ)+1)
  have hh : 0 < h := by unfold h; positivity
  have plus (j : ℕ) : loc (m+1) (j+1) = loc (m+1) j + h := by
    rw [next,Nat.cast_add,Nat.cast_one]
  change |line _ _ _ - central _ _ h| ≤ _
  cases i with
  | zero =>
    have hz := hd (-h) (by rw [abs_neg,abs_of_pos hh])
    rw [abs_neg,abs_of_pos hh,← sub_eq_add_neg] at hz
    simp only [line,jump,ite_true,ite_eq_left (show 0+1<m+1 by omega),central,
      pole,ite_eq_right (show 0≠m by omega),zero_sub,abs_neg,abs_one,mul_one]
    rw [plus 0]
    convert hz using 1
    · congr 1; ring1
    · unfold h; ring
  | succ i =>
    have hback : loc (m+1) (i+1)-h = loc (m+1) i := by rw [plus,add_sub_cancel_right]
    simp only [line,jump,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,
      ite_eq_left hi,central,hback,pole,sub_zero]
    by_cases he : i+1=m
    · rw [ite_eq_right (show ¬i+1+1<m+1 by omega),ite_eq_left he,abs_one,mul_one]
      have hz := hd h (abs_of_pos hh)
      rw [abs_of_pos hh] at hz
      convert hz using 1
      · congr 1; ring1
      · unfold h; ring
    · rw [ite_eq_left (show i+1+1<m+1 by omega),ite_eq_right he,abs_zero,mul_zero,
          zero_div,plus (i+1)]
      apply le_of_eq
      simp only [abs_eq_zero]
      ring

private theorem ghost_bound (hp : Controlled p a b) (hm : 1≤m)
    {i j : ℕ} (hi : i<m+1) (hj : j<m+1) :
    |lap (m+1) (grid (m+1) p) i j| ≤
      (a*|pole m i|+b*|pole m j|)/((m:ℝ)+1) := by
  let x := loc (m+1) i
  let y := loc (m+1) j
  have sx := valid hi
  have sy := valid hj
  rw [Nat.cast_succ] at sx sy
  have sh : 1/((m:ℝ)+1) ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
                                               linarith)
  have hd (h : ℝ) (hh : |h|=1/((m:ℝ)+1)) :=
    hp.2 x y h (by rw [hh]; exact sx) (by rw [hh]; exact sy) (hh.le.trans sh)
  have hx := line_bound (fun z => p z y) hm hi (fun h hh => (hd h hh).1)
  have hy := line_bound (p x) hm hj (fun h hh => (hd h hh).2)
  rw [lap, add_comm, add_div]
  refine le_trans ?_ (add_le_add hx hy)
  refine le_trans ?_ (abs_add_le _ _)
  rw [sub_add_sub_comm,hp.1 x y,sub_zero]
  exact le_refl _

private theorem budget_of (hp : Controlled p a b) (hn : 2≤n) :
    Permitted n (grid n p) (a+b) := by
  cases n with
  | zero => omega
  | succ m =>
    have hm : 1≤m := by omega
    refine ⟨balanced _ _,?_,?_⟩
    · intro i j hi hi' hj hj'
      have h := ghost_bound hp hm (show i<m+1 by omega) (show j<m+1 by omega)
      have hz : pole m i = 0 := by simp [pole, show i ≠ m by omega, hi.ne']
      have hw : pole m j = 0 := by simp [pole, show j ≠ m by omega, hj.ne']
      simpa [hz,hw] using h
    · unfold budget total
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      apply le_trans (b := ∑ i ∈ range (m+1), ∑ j ∈ range (m+1),
           (a*|pole m i|+b*|pole m j|)/((m:ℝ)+1))
      · exact sum_le_sum fun _ hi => sum_le_sum fun _ hj => ghost_bound hp hm
          (mem_range.mp hi) (mem_range.mp hj)
      · simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, pole_abs hm, sum_const,
          nsmul_eq_mul, card_range, ← mul_sum]
        push_cast
        apply le_of_eq
        field_simp

private theorem step_abs {d h a : ℝ} (g : ℝ) (he : d=g*h) (hb : |g|≤a) :
    |d| ≤ a*|h| := by
  rw [he,abs_mul]
  exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)

private theorem shift_bound {x h:ℝ} (hx : |x|+|h|/2≤1/2) :
    |x+h/2|≤1/2 := by
  refine (abs_add_le _ _).trans ?_
  simpa only [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)] using hx

private theorem small {x h:ℝ} (hx : |x|+|h|/2≤1/2) : |x|≤1/2 := by
  linarith [abs_nonneg h]

private theorem prod2 {x y : ℝ} (hx : |x|≤1/2) (hy : |y|≤1/2) :
    |2*x*y|≤1 := by
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hh := mul_le_mul hx hy (abs_nonneg _) (by norm_num)
  linarith

private theorem cubic {x y h : ℝ} (hx : |x|≤1/2) (hy : |y|≤1/2) (hh : |h|≤1/2) :
    |x^2-y^2+h^2/12|≤1 ∧ |x^2-y^2-h^2/12|≤1 := by
  have bound (z : ℝ) (hz : |z|≤1/2) : z^2≤1/4 := by
    have h₀ := mul_le_mul hz hz (abs_nonneg _) (by norm_num)
    rw [← sq,sq_abs] at h₀
    linarith
  have h₁ := bound x hx
  have h₂ := bound y hy
  have h₃ := bound h hh
  simp only [abs_le]
  constructor <;> constructor <;> linarith [sq_nonneg x,sq_nonneg y,sq_nonneg h]

private theorem moment_bound (i : Moment) : Controlled (field i) 1 1 := by
  constructor
  · intro x y h
    cases i <;> dsimp only [central,field,p₂,p₃,cRe,cIm] <;> ring
  intro x y h hx hy hh
  have ax := small hx
  have ay := small hy
  have mx := shift_bound hx
  have my := shift_bound hy
  cases i <;> dsimp only [field,p₂,p₃,cRe,cIm]
  · simp [abs_nonneg]
  · simp [abs_nonneg]
  · exact ⟨step_abs (x+h/2) (by ring) (by linarith),
      step_abs (-(y+h/2)) (by ring) (by rw [abs_neg]; linarith)⟩
  · exact ⟨step_abs y (by ring) (by linarith),step_abs x (by ring) (by linarith)⟩
  · exact ⟨step_abs ((x+h/2)^2-y^2+h^2/12) (by ring) (cubic mx ay hh).1,
      step_abs (-(2*x*(y+h/2))) (by ring) (by rw [abs_neg]; exact prod2 ax my)⟩
  · exact ⟨step_abs (2*y*(x+h/2)) (by ring) (prod2 ay mx),
      step_abs (x^2-(y+h/2)^2-h^2/12) (by ring) (cubic ax my hh).2⟩

private theorem slope_bound (hr : r^2=2) : Controlled (tilt r) (3/2) (11/2) := by
  constructor
  · intro x y h
    dsimp only [central,tilt,p₂]
    ring
  intro x y h hx hy _
  have hr' : |r|≤2 := by rw [abs_le]; constructor <;> nlinarith
  have rp (s : ℝ) (hs : |s|≤1/2) : |r*s|≤1 := by
    rw [abs_mul]
    linarith [mul_le_mul hr' hs (abs_nonneg _) (by norm_num)]
  dsimp only [tilt,p₂]
  constructor
  · apply step_abs (x+h/2+r*y) (by ring)
    exact (abs_add_le _ _).trans (by linarith [shift_bound hx,rp y (small hy)])
  · apply step_abs (-(y+h/2)+r*x+4) (by ring)
    apply (abs_add_le _ _).trans
    rw [abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith [abs_add_le (-(y+h/2)) (r*x),abs_neg (y+h/2),shift_bound hy,rp x (small hx)]

theorem perimeter_sense (hn : 2≤n) (i : Moment) :
    Permitted n (grid n (field i)) 2 := by
  simpa only [one_add_one_eq_two] using budget_of (moment_bound i) hn

theorem perimeter_drive (hn : 2≤n) (hr : r^2=2) (j : Bool) :
    Permitted n (drive n r j) 7 := by
  cases j
  · have hm : Controlled p₀ 1 1 := by
      constructor
      · intro x y h; unfold central p₀; ring
      · intro x y h _ _ _
        unfold p₀
        exact ⟨step_abs 1 (by ring) (by norm_num),step_abs 1 (by ring) (by norm_num)⟩
    obtain ⟨h₁,h₂,h₃⟩ := budget_of hm hn
    exact ⟨h₁,h₂,h₃.trans (by norm_num)⟩
  · simpa only [drive,ite_true,show (3:ℝ)/2+11/2=7 by norm_num] using
      budget_of (slope_bound hr) hn

#print axioms perimeter_sense
#print axioms perimeter_drive
end
end Mesh.Two

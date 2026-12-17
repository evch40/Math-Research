import MeshCircuit

/-! Exact solvability criterion for both experiments.

Connectivity is expressed by the equality of the energy nullspaces: a
field of zero energy on the surviving grid must have zero intact energy.
This is also necessary for the two prescribed currents to be feasible
together. No grounding convention or matrix inverse is assumed. -/
namespace Mesh.Two
open Mesh.One
noncomputable section
variable {n : ℕ} {e f : Branch n} {t u r : ℝ}

def after (e f : Branch n) (t u : ℝ) (v w : Field) :=
  form n v w - t*drop e v*drop e w - u*drop f v*drop f w

def Connected (e f : Branch n) (t u : ℝ) : Prop :=
  ∀ v, after e f t u v v = 0 → form n v v = 0

private theorem drop_lin (g : Branch n) (v : Field) (a : ℝ) (w : Field) :
    drop g (axpy v a w) = drop g v + a*drop g w := by
  unfold drop axpy
  ring

private theorem null_drops {v : Field} (h : form n v v = 0) (g : Branch n) :
    drop g v = 0 := by
  change energy n v = 0 at h
  nlinarith [drop_energy g v]

private theorem solve2 {a b c d : ℝ}
    (h : ∀ x y, a*x+b*y=0 → c*x+d*y=0 → x=0 ∧ y=0) (z w : ℝ) :
    ∃ x y, a*x+b*y=z ∧ c*x+d*y=w := by
  have hn : a*d-b*c ≠ 0 := by
    intro he
    obtain ⟨hd,hc⟩ := h d (-c) (by linarith) (by ring)
    obtain ⟨hb,ha⟩ := h b (-a) (by ring) (by linarith)
    have h1 := h 1 0 (by linarith) (by linarith)
    norm_num at h1
  refine ⟨(d*z-b*w)/(a*d-b*c),(a*w-c*z)/(a*d-b*c),?_,?_⟩ <;>
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_eq_iff hn] <;> ring

private theorem of_weak {src v : Field}
    (h : ∀ p, form n p v = form n p src +
      t*drop e v*drop e p + u*drop f v*drop f p) :
    Solves e f t u src v := by
  intro i j hi hj
  have hh := h (point i j)
  unfold form at hh
  rw [dot_comm, dot_point _ hi hj, dot_comm, dot_point _ hi hj,
      ← dot_bond (point i j) e, ← dot_bond (point i j) f, dot_comm n (point i j), dot_point _ hi hj,
      dot_comm n (point i j), dot_point _ hi hj] at hh
  exact hh

/-- Only the *intact* unit dipole solutions are needed: the remaining
correction is a nonsingular two by two system, including for opens. -/
theorem Connected.solve (h : Connected e f t u) (src : Field) :
    ∃ v, Solves e f t u src v := by
  obtain ⟨P,hp⟩ := unit_solution e
  obtain ⟨Q,hq⟩ := unit_solution f
  let A := 1-t*drop e P
  let B := -t*drop e Q
  let C := -u*drop f P
  let D := 1-u*drop f Q
  have hp' (p : Field) : form n p P = drop e p := by
    unfold form; rw [dot_congr p hp,dot_bond]
  have hq' (p : Field) : form n p Q = drop f p := by
    unfold form; rw [dot_congr p hq,dot_bond]
  have hb (x y : ℝ) (h1 : A*x+B*y=0) (h2 : C*x+D*y=0) : x=0 ∧ y=0 := by
    let Z : Field := fun _ _ => 0
    let v := axpy (axpy Z x P) y Q
    have hz (g : Branch n) : drop g Z = 0 := by simp [Z,drop]
    have hx : x=t*drop e v := by
      unfold v
      rw [drop_lin,drop_lin,hz]
      unfold A B at h1
      linarith
    have hy : y=u*drop f v := by
      unfold v
      rw [drop_lin,drop_lin,hz]
      unfold C D at h2
      linarith
    have hz' : form n v Z = 0 := by
      rw [form_sym]; simp [form,dot,total,Z]
    have hh : form n v v = 0 := by
      apply h v
      unfold after
      nth_rw 2 [show v = axpy (axpy Z x P) y Q from rfl]
      rw [form_lin,form_lin,hz',hp',hq',←hx,←hy]
      ring
    rw [null_drops hh e,mul_zero] at hx
    rw [null_drops hh f,mul_zero] at hy
    exact ⟨hx,hy⟩
  obtain ⟨a,b,ha,hb⟩ := solve2 hb (t*drop e src) (u*drop f src)
  let v := axpy (axpy src a P) b Q
  have h1 : a=t*drop e v := by
    unfold v
    rw [drop_lin,drop_lin]
    unfold A B at ha
    linarith
  have h2 : b=u*drop f v := by
    unfold v
    rw [drop_lin,drop_lin]
    unfold C D at hb
    linarith
  refine ⟨v,of_weak ?_⟩
  intro p
  rw [← h1,← h2]
  unfold v
  rw [form_lin,form_lin,hp',hq']

theorem Connected.scans (h : Connected e f t u) (r : ℝ) :
    ∃ z, Scans e f t u r z := by
  have h0 (j : Bool) := h.solve (drive n r j)
  choose z hz using h0
  exact ⟨z,hz⟩

theorem zero_or_one_connected (e : Branch n) (ht : t≤1) : Connected e e t 0 := by
  intro v h
  unfold after at h
  have hh : 4 * (drop e v)^2 ≤ 3 * form n v v := drop_energy _ _
  nlinarith only [h,hh,mul_le_mul_of_nonneg_right ht (sq_nonneg (drop e v)),form_nonneg n v]

theorem partial_connected (hd : e≠f) (ht : t≤1) (hu : u≤1)
    (hp : t<1 ∨ u<1) : Connected e f t u := by
  intro v h
  unfold after at h
  have h₁ := two_cost hd v
  have h₂ : 4*(drop e v)^2 ≤ 3*form n v v := drop_energy _ _
  have h₃ : 4*(drop f v)^2 ≤ 3*form n v v := drop_energy _ _
  rcases hp with hp | hp
  · have he : drop e v = 0 := by
      by_contra hh
      nlinarith only [h,h₁,mul_lt_mul_of_pos_right hp (sq_pos_of_ne_zero hh),
        mul_le_mul_of_nonneg_right hu (sq_nonneg (drop f v))]
    rw [he] at h
    nlinarith only [h,h₃,mul_le_mul_of_nonneg_right hu (sq_nonneg (drop f v)),form_nonneg n v]
  · have hf : drop f v = 0 := by
      by_contra hh
      nlinarith only [h,h₁,mul_lt_mul_of_pos_right hp (sq_pos_of_ne_zero hh),
        mul_le_mul_of_nonneg_right ht (sq_nonneg (drop e v))]
    rw [hf] at h
    nlinarith only [h,h₂,mul_le_mul_of_nonneg_right ht (sq_nonneg (drop e v)),form_nonneg n v]

private theorem after_sym (e f : Branch n) (t u : ℝ) (v w : Field) :
    after e f t u v w = after e f t u w v := by
  unfold after
  rw [form_sym]
  ring

private theorem after_lin (e f : Branch n) (t u : ℝ) (v : Field) :
    Linear (after e f t u v) := by
  intro w r z
  unfold after
  rw [form_lin,drop_lin,drop_lin]
  ring

private theorem after_pos (hd : e≠f) (ht : t≤1) (hu : u≤1) (v : Field) :
    0 ≤ after e f t u v v := by
  unfold after
  nlinarith only [two_cost hd v,mul_le_mul_of_nonneg_right ht (sq_nonneg (drop e v)),
    mul_le_mul_of_nonneg_right hu (sq_nonneg (drop f v))]

private theorem vanishes (hd : e≠f) (ht : t≤1) (hu : u≤1)
    {v : Field} (h : after e f t u v v = 0) (w : Field) :
    after e f t u v w = 0 := by
  let b := after e f t u v w
  let c := after e f t u w w
  let a := -(c+1)/(2*b)
  have h₀ := after_pos hd ht hu (axpy w a v)
  rw [after_lin,after_sym _ _ _ _ _ w,after_lin,after_sym _ _ _ _ (axpy _ _ _) v,
    after_lin,h,after_sym _ _ _ _ w v] at h₀
  change 0 ≤ c + a*b + a*(b+a*0) at h₀
  by_contra hn
  have hb : b≠0 := hn
  have h₁ : a*b = -(c+1)/2 := by unfold a; field_simp
  rw [mul_zero,add_zero,h₁] at h₀
  linarith

private theorem Solves.test_after {v w : Field} (h : Solves e f t u v w) (p : Field) :
    after e f t u p w = form n p v := by
  unfold after
  rw [h.test]
  ring

/-- The two drives also detect nonexistence of a joint DC state: any
nonzero field in the additional nullspace pairs nontrivially with at
least one of the two prescribed sources. -/
theorem scans_iff_connected (hr : r^2=2) (hd : e≠f) (ht : t≤1) (hu : u≤1) :
    (∃ z, Scans e f t u r z) ↔ Connected e f t u := by
  refine ⟨?_,fun h => h.scans r⟩
  rintro ⟨z,h⟩ v hv
  have pair (i : Bool) : t*drop e v*((n:ℝ)*drop e (drive n r i)) +
      u*drop f v*((n:ℝ)*drop f (drive n r i)) = 0 := by
    have hh := vanishes hd ht hu hv (z i)
    rw [(h i).test_after] at hh
    have hk := vanishes hd ht hu hv (drive n r i)
    unfold after at hk
    rw [hh] at hk
    linarith only [congrArg (fun a : ℝ => a * (n:ℝ)) hk]
  have h₀ := pair false
  have h₁ := pair true
  simp only [drive,Bool.false_eq_true,ite_false,ite_true,on_grid,(exact_columns e r).1,
    (exact_columns f r).1,(exact_columns e r).2.1,(exact_columns f r).2.1,mul_one] at h₀ h₁
  have hne : slope r e ≠ slope r f := by
    intro he
    have hg := drive_gap hd hr
    rw [he,sub_self,abs_zero,mul_zero] at hg
    norm_num at hg
  have he : t*drop e v = 0 := by
    apply (mul_eq_zero.mp (show t*drop e v * (slope r e-slope r f) = 0 by
      linarith only [h₁,congrArg (fun a : ℝ => slope r f * a) h₀])).resolve_right
    exact sub_ne_zero.mpr hne
  have hf : u*drop f v = 0 := by linarith
  unfold after at hv
  simpa only [he,hf,zero_mul,sub_zero] using hv

theorem same_data {z w : Bool → Field}
    (h : Scans e f t u r z) (k : Scans e f t u r w) (hc : Connected e f t u) :
    readings n r z = readings n r w := by
  funext i j
  let v := axpy (z j) (-1) (w j)
  have hh : form n v v = 0 := by
    apply hc
    nth_rw 2 [show v = axpy (z j) (-1) (w j) from rfl]
    rw [after_lin,(h j).test_after,(k j).test_after]
    ring
  have hk := form_zero n v hh (grid n (field i))
  rw [form_sym] at hk
  unfold v at hk
  rw [form_lin,form_sym n _ (z j), form_sym n _ (w j)] at hk
  unfold form at hk
  unfold readings
  linarith

#print axioms Connected.scans
#print axioms zero_or_one_connected
#print axioms partial_connected
#print axioms scans_iff_connected
#print axioms same_data

end
end Mesh.Two

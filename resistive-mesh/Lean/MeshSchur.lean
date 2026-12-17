import MeshMatrix
import MeshOneProject

/-! Two-loss response calculated by polarization of the measured drives.
No matrix inverse or Green's function is assumed. A correction consists
of the voltage change (scaled by n) and the two corresponding lost
currents; its input is the pair of scaled intact branch drops. -/
namespace Mesh.Two
open Mesh.One Finset
noncomputable section
variable {n : ℕ} {e f : Branch n}

private theorem two_le_sum {i j k : ℕ} (g : ℕ → ℝ)
    (hn : ∀ r, 0 ≤ g r) (hi : i<k) (hj : j<k) (hij : i≠j) :
    g i + g j ≤ ∑ r ∈ range k, g r := by
  have h : j ∈ (range k).erase i := mem_erase.mpr ⟨hij.symm,mem_range.mpr hj⟩
  rw [← add_sum_erase _ _ (mem_range.mpr hi)]
  exact add_le_add le_rfl (single_le_sum (f:=g) (fun r _ => hn r) h)

private theorem row_pos (n : ℕ) (w : ℕ → ℝ) : 0 ≤ rowCost n w :=
  sum_nonneg fun _ _ => sq_nonneg _

private theorem axis_pos (n : ℕ) (v : Field) : 0 ≤ axisCost n v :=
  sum_nonneg fun _ _ => row_pos _ _

private theorem row_le (w : ℕ → ℝ) {j : ℕ} (hj : j+1<n) :
    (w (j+1)-w j)^2 ≤ rowCost n w := by
  have h : j ∈ range (n-1) := mem_range.mpr (by omega)
  simpa [rowCost,jump,hj] using
    (single_le_sum (f:=fun j => (jump n w j)^2) (fun _ _ => sq_nonneg _) h)

private theorem axis_le (v : Field) {i j : ℕ} (hi : i<n) (hj : j+1<n) :
    (v i (j+1)-v i j)^2 ≤ axisCost n v :=
  (row_le (v i) hj).trans (single_le_sum (f:=fun i => rowCost n (v i))
    (fun _ _ => row_pos _ _) (mem_range.mpr hi))

private theorem axis_two (v : Field) {i j k l : ℕ}
    (hi : i<n) (hj : j+1<n) (hk : k<n) (hl : l+1<n)
    (hd : i≠k ∨ j≠l) :
    (v i (j+1)-v i j)^2 + (v k (l+1)-v k l)^2 ≤ axisCost n v := by
  by_cases h : i=k
  · subst k
    have h2 := two_le_sum (fun j => (jump n (v i) j)^2) (fun _ => sq_nonneg _)
      (show j<n-1 by omega) (show l<n-1 by omega) (hd.resolve_left (by simp))
    have hh : rowCost n (v i) ≤ axisCost n v :=
      single_le_sum (f:=fun i => rowCost n (v i)) (fun _ _ => row_pos _ _) (mem_range.mpr hi)
    apply le_trans _ hh
    simpa [rowCost,jump,hj,hl] using h2
  exact (add_le_add (row_le _ hj) (row_le _ hl)).trans
    (two_le_sum (fun i => rowCost n (v i)) (fun _ => row_pos _ _) hi hk h)

/-- Two distinct bonds occur once each in the intact edge energy. -/
theorem two_cost (hd : e ≠ f) (v : Field) :
    drop e v ^ 2 + drop f v ^ 2 ≤ form n v v := by
  have hah : e.vert=f.vert → e.i≠f.i ∨ e.j≠f.j := by
    intro hv
    by_contra! h
    apply hd
    cases e; cases f; simp_all
  have he := e.up
  have hf := f.up
  change _ ≤ energy n v
  rw [energy_eq]
  cases hu : e.vert <;> cases hw : f.vert <;>
    simp only [drop,headX,headY,hu,hw,ite_true,Bool.false_eq_true,ite_false] at he hf ⊢
  · apply le_trans _ (le_add_of_nonneg_left (axis_pos n v))
    exact axis_two (tr v) e.hj he f.hj hf (hah (hu.trans hw.symm)).symm
  · rw [add_comm ( (v (e.i+1) e.j - v e.i e.j)^2 )]
    exact add_le_add (axis_le v f.hi hf) (axis_le (tr v) e.hj he)
  · exact add_le_add (axis_le v e.hi he) (axis_le (tr v) f.hj hf)
  · apply le_trans _ (le_add_of_nonneg_right (axis_pos n (tr v)))
    exact axis_two v e.hi he f.hi hf (hah (hu.trans hw.symm))

variable {t u x y z w a b c d τ : ℝ}

def Corr (e f : Branch n) (t u x y a b : ℝ) : Prop :=
  ∃ v : Field, a=t*(x+drop e v) ∧ b=u*(y+drop f v) ∧
    ∀ p, form n p v = a * drop e p + b * drop f p

theorem Corr.symm (h : Corr e f t u x y a b) (k : Corr e f t u z w c d) :
    x*c + y*d = z*a + w*b := by
  obtain ⟨V,rfl,rfl,hV⟩ := h
  obtain ⟨W,rfl,rfl,hW⟩ := k
  have hg := form_sym n V W
  rw [hV,hW] at hg
  linarith only [hg]

theorem Corr.mix (h : Corr e f t u x y a b) (k : Corr e f t u z w c d)
    (r s : ℝ) :
    Corr e f t u (r*x+s*z) (r*y+s*w) (r*a+s*c) (r*b+s*d) := by
  obtain ⟨V,rfl,rfl,hV⟩ := h
  obtain ⟨W,rfl,rfl,hW⟩ := k
  let Z : Field := fun _ _ => 0
  refine ⟨axpy (axpy Z r V) s W,?_,?_,?_⟩
  · dsimp [drop,axpy,Z]; ring
  · dsimp [drop,axpy,Z]; ring
  intro p
  have hz : form n p Z = 0 := by
    rw [form_sym]
    simp [form,dot,total,Z]
  rw [form_lin,form_lin,hV,hW,hz]
  ring

/-- Passivity: compared with the diagonal lower bound, the surplus is
the energy of the voltage correction in the damaged network. -/
theorem Corr.passive (h : Corr e f t u x y a b)
    (hs : ∀ v, t*(drop e v)^2+u*(drop f v)^2 ≤ form n v v) :
    t*x^2 + u*y^2 ≤ x*a + y*b := by
  obtain ⟨v,rfl,rfl,hv⟩ := h
  have hh := hs v
  rw [hv] at hh
  linarith only [hh]

theorem Corr.strong (h : Corr e f t u x y a b) (hne : e≠f)
    (ht : τ≤t) (hu : τ≤u) (ht' : t≤1) (hu' : u≤1) :
    τ*(x^2+y^2) ≤ x*a + y*b := by
  have hh := h.passive (fun v =>
    le_trans (add_le_add (mul_le_of_le_one_left (sq_nonneg _) ht')
      (mul_le_of_le_one_left (sq_nonneg _) hu')) (two_cost hne v))
  linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg x),
            mul_le_mul_of_nonneg_right hu (sq_nonneg y)]

private theorem basis {s k : ℝ} (h : Corr e f t u 1 1 a b)
    (h' : Corr e f t u s k c d) (hne : s≠k) :
    (∃ i j, Corr e f t u 1 0 i j) ∧ (∃ i j, Corr e f t u 0 1 i j) := by
  have hm := sub_ne_zero.mpr hne
  have h₁ := h.mix h' (-k/(s-k)) (1/(s-k))
  have h₂ := h.mix h' (s/(s-k)) (-1/(s-k))
  rw [show -k/(s-k)*1+1/(s-k)*s=1 by field_simp; ring,
      show -k/(s-k)*1+1/(s-k)*k=0 by field_simp; ring] at h₁
  rw [show s/(s-k)*1+ -1/(s-k)*s=0 by field_simp; ring,
      show s/(s-k)*1+ -1/(s-k)*k=1 by field_simp; ring] at h₂
  exact ⟨⟨_,_,h₁⟩,⟨_,_,h₂⟩⟩

/-- Recover a single symmetric, uniformly coercive middle factor from
the two physical states. No separation of the two sites is assumed. -/
theorem two_schur {s k : ℝ} (h : Corr e f t u 1 1 a b)
    (h' : Corr e f t u s k c d) (hne : s≠k) (hd : e≠f)
    (ht : τ≤t) (hu : τ≤u) (ht' : t≤1) (hu' : u≤1) :
    ∃ A B C, coercive A B C τ ∧ a=A+B ∧ b=B+C ∧
      c=s*A+k*B ∧ d=s*B+k*C := by
  obtain ⟨⟨A,B,h₁⟩,⟨B',C,h₂⟩⟩ := basis h h' hne
  have hb : B'=B := by simpa using h₁.symm h₂
  subst B'
  refine ⟨A,B,C,?_,?_,?_,?_,?_⟩
  · intro x y
    have hh := (h₁.mix h₂ x y).strong hd ht hu ht' hu'
    simp only [mul_one,mul_zero,zero_add,add_zero] at hh
    linarith only [hh]
  · simpa using h₁.symm h
  · simpa using h₂.symm h
  · simpa using h₁.symm h'
  · simpa using h₂.symm h'

theorem one_schur {s : ℝ} (h : Corr e e t 0 1 1 a b)
    (h' : Corr e e t 0 s s c d) (ht : τ≤t) (ht' : t≤1) :
    τ≤a ∧ b=0 ∧ c=s*a ∧ d=0 := by
  have hb : b=0 := by obtain ⟨_,_,h₂,_⟩ := h; simpa using h₂
  have hd : d=0 := by obtain ⟨_,_,h₂,_⟩ := h'; simpa using h₂
  have ha := h.passive (by
    intro v
    have h1 := drop_energy e v
    change 4*(drop e v)^2 ≤ 3*form n v v at h1
    have h2 := mul_le_of_le_one_left (sq_nonneg (drop e v)) ht'
    linarith [sq_nonneg (drop e v)])
  refine ⟨by linarith,hb,?_,hd⟩
  simpa [hb,hd] using h.symm h'

#print axioms two_cost
#print axioms Corr.passive
#print axioms two_schur
#print axioms one_schur
end
end Mesh.Two


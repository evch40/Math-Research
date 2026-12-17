import MeshSchur
import MeshOneNull

/-! From the equations of the damaged grid to twelve moment readings.
At every vertex the data enter through the postfault Kirchhoff law. The
statements allow any voltage gauge, any conductance losses in the given
range and any post states solving those equations. No inverse, response
formula or lower bound on a Schur eigenvalue is assumed. -/
namespace Mesh.Two
open Mesh.One
noncomputable section
variable {n : ℕ} {e f : Branch n} {t u r τ : ℝ}

/-- Two loss terms, permitting an unused second term of size zero. -/
def Solves (e f : Branch n) (t u : ℝ) (src v : Field) : Prop :=
  ∀ i j, i<n → j<n → lap n v i j = lap n src i j +
    (t*drop e v)*bond e i j + (u*drop f v)*bond f i j

theorem Solves.test {src v : Field} (h : Solves e f t u src v) (p : Field) :
    form n p v = form n p src + (t*drop e v)*drop e p + (u*drop f v)*drop f p := by
  unfold form
  rw [dot_congr p h,dot_add,dot_add,dot_scale,dot_scale,dot_bond,dot_bond]

theorem Solves.correction {src v : Field} (h : Solves e f t u src v) :
    Corr e f t u ((n:ℝ)*drop e src) ((n:ℝ)*drop f src)
      ((n:ℝ)*t*drop e v) ((n:ℝ)*u*drop f v) := by
  let w := axpy v (-1) src
  refine ⟨axpy w ((n:ℝ)-1) w,?_,?_,?_⟩
  · dsimp [drop,w,axpy]; ring
  · dsimp [drop,w,axpy]; ring
  intro p
  unfold w
  rw [form_lin,form_lin,h.test]
  ring

def drive (n : ℕ) (r : ℝ) (j : Bool) :=
  grid n (if j then tilt r else p₀)

/-- The measured change relative to the known intact state. The applied
current for column j is lap n (drive n r j); the sense weight for row
i is lap n (grid n (field i)). No budget scaling is made in this file. -/
def readings (n : ℕ) (r : ℝ) (z : Bool → Field) : Response :=
  fun i j =>
    dot n (z j) (lap n (grid n (field i))) -
    dot n (drive n r j) (lap n (grid n (field i)))

def Scans (e f : Branch n) (t u r : ℝ) (z : Bool → Field) :=
  ∀ j, Solves e f t u (drive n r j) (z j)

theorem Scans.data {z : Bool → Field} (h : Scans e f t u r z) :
    readings n r z = entry
      ⟨e,f,fun j => (n:ℝ)*t*drop e (z j),fun j => (n:ℝ)*u*drop f (z j)⟩ := by
  funext i j
  have hn := e.pos.ne'
  have hcol (w : Branch n) : channel i w = (n:ℝ)*drop w (grid n (field i)) := by
    rw [on_grid,six_columns]
  unfold readings
  rw [green n (z j),green n (drive n r j)]
  change form n _ _ - form n _ _ = _
  rw [(h j).test]
  dsimp only [entry,combine]
  rw [hcol,hcol]
  field_simp
  ring

theorem Scans.corrections {z : Bool → Field} (h : Scans e f t u r z) :
    Corr e f t u 1 1 ((n:ℝ)*t*drop e (z false)) ((n:ℝ)*u*drop f (z false)) ∧
    Corr e f t u (slope r e) (slope r f)
      ((n:ℝ)*t*drop e (z true)) ((n:ℝ)*u*drop f (z true)) := by
  constructor
  · simpa only [drive,Bool.false_eq_true,ite_false,on_grid,(exact_columns e r).1,
      (exact_columns f r).1] using (h false).correction
  · simpa only [drive,ite_true,on_grid,(exact_columns e r).2.1,
      (exact_columns f r).2.1] using (h true).correction

private theorem bool_ext {a b : Bool → ℝ} (h : a false = b false) (k : a true = b true) :
    a=b := by funext j; cases j; exact h; exact k

theorem Scans.physical_pair {z : Bool → Field} (h : Scans e f t u r z)
    (hr : r^2=2) (hd : e≠f)
    (ht : τ≤t) (hu : τ≤u) (ht' : t≤1) (hu' : u≤1) :
    Physical τ r (fun g => g=e ∨ g=f) (readings n r z) := by
  have hne : slope r e ≠ slope r f := by
    intro hh
    have hg := drive_gap hd hr
    rw [hh,sub_self,abs_zero,mul_zero] at hg
    norm_num at hg
  obtain ⟨A,B,C,hA,h₁,h₂,h₃,h₄⟩ :=
    two_schur h.corrections.1 h.corrections.2 hne hd ht hu ht' hu'
  refine Or.inr (Or.inr ⟨e,f,A,B,C,hd,hA,rfl,?_⟩)
  rw [h.data]
  congr 2
  · exact bool_ext h₁ h₃
  · exact bool_ext h₂ h₄

theorem Scans.physical_single {z : Bool → Field} (h : Scans e e t 0 r z)
    (ht : τ≤t) (ht' : t≤1) :
    Physical τ r (fun g => g=e) (readings n r z) := by
  obtain ⟨ha,hb,hc,hd⟩ := one_schur h.corrections.1 h.corrections.2 ht ht'
  refine Or.inr (Or.inl ⟨e,_,ha,rfl,?_⟩)
  rw [h.data]
  congr 2
  · exact bool_ext rfl hc
  · exact bool_ext hb hd

theorem Scans.physical_empty {z : Bool → Field} (h : Scans e e 0 0 r z) :
    Physical (n:=n) τ r (fun _ => False) (readings n r z) := by
  refine Or.inl ⟨rfl,?_⟩
  rw [h.data]
  funext i j
  simp [entry,combine]

/-- Healthy, one damaged edge, or two distinct damaged edges. 'Scans'
is the pair of vertexwise Kirchhoff equations for the two applied drives. -/
def Admissible (τ r : ℝ) (S : Branch n → Prop) (z : Bool → Field) :=
  (S=(fun _ => False) ∧ ∃ e : Branch n, Scans e e 0 0 r z) ∨
  (∃ e t, τ≤t ∧ t≤1 ∧ S=(fun g => g=e) ∧ Scans e e t 0 r z) ∨
  (∃ e f t u, e≠f ∧ τ≤t ∧ t≤1 ∧ τ≤u ∧ u≤1 ∧
     S=(fun g => g=e ∨ g=f) ∧ Scans e f t u r z)

variable {S T : Branch n → Prop} {z w : Bool → Field} {ε : ℝ}

theorem Admissible.physical (h : Admissible τ r S z) (hr : r^2=2) :
    Physical τ r S (readings n r z) := by
  rcases h with ⟨rfl,e,hs⟩ | ⟨e,t,ht,ht',rfl,hs⟩ |
    ⟨e,f,t,u,hd,ht,ht',hu,hu',rfl,hs⟩
  · exact hs.physical_empty
  · exact hs.physical_single ht ht'
  · exact hs.physical_pair hr hd ht hu ht' hu'

/-- A common noisy set of twelve scalar voltage changes determines
the damaged support among all states satisfying the grid equations. -/
theorem circuit_identifies {obs : Response} (hr : r^2=2) (hτ : 0<τ)
    (hz : Admissible τ r S z) (hw : Admissible τ r T w)
    (ht : 1344*(n:ℝ)^5*ε < τ)
    (ha : Within (readings n r z) obs ε) (hb : Within (readings n r w) obs ε) :
    S=T :=
  noisy_identifies hr hτ.le (hz.physical hr) (hw.physical hr) ht ha hb

/-- At or above one explicit entrywise separation for some channel. -/
theorem circuit_separation (hr : r^2=2) (hτ : 0<τ) (hn : 0<n)
    (hz : Admissible τ r S z) (hw : Admissible τ r T w) (hd : S≠T) :
    ∃ i j, τ / (672*(n:ℝ)^5) ≤ |readings n r z i j - readings n r w i j| := by
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  let q := fun i j => |readings n r z i j - readings n r w i j|
  let vals := fun i => max (q i false) (q i true)
  let m := max (max (vals .x) (vals .y))
    (max (max (vals .u) (vals .v)) (max (vals .p) (vals .q)))
  have hh : Within (readings n r z) (readings n r w) m := by
    intro i j
    have hj : q i j ≤ vals i := by
      cases j
      · exact le_max_left _ _
      · exact le_max_right _ _
    apply hj.trans
    cases i <;> simp [m,le_max_iff]
  have h1 : τ/(672*(n:ℝ)^5) ≤ m := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    by_contra! h
    exact hd (support_margin hr hτ.le (hz.physical hr) (hw.physical hr) h hh)
  have aux {i} (hi : τ/(672*(n:ℝ)^5) ≤ vals i) :
      ∃ i j, τ / (672*(n:ℝ)^5) ≤ q i j := by
    rcases le_max_iff.mp hi with h|h
    · exact ⟨i,false,h⟩
    · exact ⟨i,true,h⟩
  simp only [m,le_max_iff] at h1
  rcases h1 with (hh|hh)|((hh|hh)|(hh|hh)) <;> exact aux hh

#print axioms Scans.physical_pair
#print axioms Admissible.physical
#print axioms circuit_identifies
#print axioms circuit_separation
end
end Mesh.Two


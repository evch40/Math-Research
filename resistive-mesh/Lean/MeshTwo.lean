import MeshOne

/-! Robust triangular projections for the two-drive mesh code.  All
quantitative constants refer to the unnormalized moments.  The distance
parameter here is lattice sup-distance rather than lattice Euclidean
distance. -/
namespace Mesh.Two
open Mesh.One
noncomputable section

variable {n : ℕ}

/-- Arithmetic part of the irrational-slope separation, by descent. -/
private theorem nonsquare_aux (N : ℕ) :
    ∀ p q : ℤ, p.natAbs + q.natAbs = N → p^2 = 2*q^2 → p = 0 ∧ q = 0 := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro p q hn h
    by_cases hp : p = 0
    · exact ⟨hp, by nlinarith⟩
    rcases Int.even_or_odd p with ⟨a,ha⟩ | ⟨a,ha⟩
    · have ht : q^2 = 2*a^2 := by rw [ha] at h; linarith
      have hsmall : q.natAbs + a.natAbs < N := by omega
      obtain ⟨_,h0⟩ := ih _ hsmall q a rfl ht
      omega
    · have hc : 2*(2*a^2+2*a-q^2) = -1 := by rw [ha] at h; linarith
      omega

theorem norm_lower {p q : ℤ} (h : p ≠ 0 ∨ q ≠ 0) :
    1 ≤ |(p:ℝ)^2 - 2*(q:ℝ)^2| := by
  have hn : p^2 ≠ 2*q^2 := by
    intro hp
    obtain ⟨h1,h2⟩ := nonsquare_aux _ p q rfl hp
    exact h.elim (fun hh => hh h1) (fun hh => hh h2)
  have hz : (1 : ℤ) ≤ |p^2 - 2*q^2| := by
    rw [le_abs]
    omega
  exact_mod_cast hz

theorem irrational_gap {p q : ℤ} {r d : ℝ}
    (h : p ≠ 0 ∨ q ≠ 0) (hr : r^2=2) (hr' : |r|≤2)
    (hp : |(p:ℝ)|≤d) (hq : |(q:ℝ)|≤d) :
    1 ≤ 3*d*|(p:ℝ)+r*q| := by
  have hu : |(p:ℝ) - r*q| ≤ 3*d := by
    rw [sub_eq_add_neg]
    apply (abs_add_le _ _).trans
    rw [abs_neg,abs_mul]
    linarith [mul_le_mul_of_nonneg_right hr' (abs_nonneg (q:ℝ))]
  calc
    1 ≤ |(p:ℝ)^2 - 2*(q:ℝ)^2| := norm_lower h
    _ = |((p:ℝ) - r*q)*((p:ℝ) + r*q)| := by
      congr 1
      rw [← hr]
      ring
    _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)

def slope (r : ℝ) (e : Branch n) : ℝ :=
  if e.vert then 4 - Y e + r * X e else X e + r * Y e

def gap (e f : Branch n) : ℝ :=
  max |X e-X f| |Y e-Y f|

def scale (e f : Branch n) : ℝ :=
  if e.vert = f.vert then n * gap e f else 1

theorem slope_range (e : Branch n) {r : ℝ} (hr : |r|≤2) :
    (e.vert = true → 5/2 ≤ slope r e ∧ slope r e ≤ 11/2) ∧
    (e.vert = false → -(3/2) ≤ slope r e ∧ slope r e ≤ 3/2) := by
  have he (a : ℝ) (h : |a|≤1/2) : |r*a| ≤ 1 := by
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_right hr (abs_nonneg a)]
  have hx := abs_le.mp (X_bound e)
  have hy := abs_le.mp (Y_bound e)
  have hX := abs_le.mp (he _ (X_bound e))
  have hY := abs_le.mp (he _ (Y_bound e))
  constructor <;> intro h <;> simp only [slope,h,ite_true, Bool.false_eq_true, ite_false]
    <;> constructor <;> linarith

theorem slope_abs (e : Branch n) {r : ℝ} (hr : |r|≤2) :
    |slope r e|≤6 := by
  obtain ⟨a,b⟩ := slope_range e hr
  rw [abs_le]
  cases ht : e.vert
  · constructor <;> linarith [b ht]
  · constructor <;> linarith [a ht]

theorem gap_lower {e f : Branch n} (h : e ≠ f) (hv : e.vert = f.vert) :
    1 ≤ (n:ℝ)*gap e f := by
  rw [mul_comm, ← div_le_iff₀ e.pos]
  exact le_max_iff.mpr (grid_gap h hv)

theorem gap_upper (e f : Branch n) : gap e f ≤ 1 := by
  unfold gap
  apply max_le
  · rw [sub_eq_add_neg]
    apply (abs_add_le _ _).trans
    rw [abs_neg]
    linarith [X_bound e,X_bound f]
  · rw [sub_eq_add_neg]
    apply (abs_add_le _ _).trans
    rw [abs_neg]
    linarith [Y_bound e,Y_bound f]

theorem scale_range {e f : Branch n} (h : e ≠ f) :
    1 ≤ scale e f ∧ scale e f ≤ (n:ℝ) := by
  unfold scale
  split
  next hv =>
    exact ⟨gap_lower h hv,by simpa using mul_le_mul_of_nonneg_left (gap_upper e f) e.pos.le⟩
  · exact ⟨le_rfl,by exact_mod_cast Nat.zero_lt_of_lt e.hi⟩

theorem drive_gap {e f : Branch n} (h : e ≠ f) {r : ℝ} (hr : r^2=2) :
    1 ≤ 3*(n:ℝ)*scale e f*|slope r e - slope r f| := by
  have hr' : |r|≤2 := by nlinarith [sq_abs r]
  by_cases hv : e.vert = f.vert
  · let p : ℤ := (e.i:ℤ) - f.i
    let q : ℤ := (e.j:ℤ) - f.j
    obtain ⟨hx,hy⟩ := grid_offsets hv
    have hp : |(p:ℝ)| ≤ scale e f := by
      dsimp [p]
      rw [← hx, abs_mul,abs_of_pos e.pos,scale,ite_eq_left hv]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) e.pos.le
    have hq : |(q:ℝ)| ≤ scale e f := by
      dsimp [q]
      rw [← hy, abs_mul,abs_of_pos e.pos,scale,ite_eq_left hv]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) e.pos.le
    have hn : p ≠ 0 ∨ q ≠ 0 := by
      by_contra! hh
      have hxi : e.i = f.i := by unfold p at hh; omega
      have hyi : e.j = f.j := by unfold q at hh; omega
      apply h
      cases e; cases f; simp_all
    have hf : 1 ≤ 3*scale e f*|(n:ℝ)*(slope r e - slope r f)| := by
      unfold slope
      rw [hv]
      split
      · have eq : (n:ℝ)*(4-Y e + r*X e - (4-Y f + r*X f)) = ((-q:ℤ):ℝ)+r*p := by
          rw [Int.cast_neg]; dsimp [p,q]; rw [← hx, ← hy]; ring
        rw [eq]
        have hn' : -q ≠ 0 ∨ p ≠ 0 := by omega
        exact irrational_gap hn' hr hr' (by rw [Int.cast_neg,abs_neg]; exact hq) hp
      · have eq : (n:ℝ)*(X e + r*Y e - (X f + r*Y f)) = (p:ℝ)+r*q := by
          dsimp [p,q]; rw [← hx, ← hy]; ring
        rw [eq]
        exact irrational_gap hn hr hr' hp hq
    rw [abs_mul,abs_of_pos e.pos] at hf
    linarith
  · obtain ⟨a,b⟩ := slope_range e hr'
    obtain ⟨c,d⟩ := slope_range f hr'
    have h1 : 1 ≤ |slope r e - slope r f| := by
      cases ht : e.vert
      · have ht' : f.vert = true := by cases hf : f.vert <;> simp_all
        linarith [b ht,c ht', neg_le_abs (slope r e - slope r f)]
      · have ht' : f.vert = false := by cases hf : f.vert <;> simp_all
        linarith [a ht,d ht', le_abs_self (slope r e - slope r f)]
    have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt e.hi
    rw [scale,ite_eq_right hv,mul_one]
    nlinarith


/-- Cubic real and imaginary harmonic rows, and the second drive. -/
def cRe (x y : ℝ) := x^3/3-x*y^2
def cIm (x y : ℝ) := x^2*y-y^3/3
def tilt (r x y : ℝ) := p₂ x y + r * x*y + 4*y
def bias (n : ℕ) : ℝ := 1/(12*(n:ℝ)^2)

theorem exact_columns (e : Branch n) (r : ℝ) :
    (n:ℝ) * grad e p₀ = 1 ∧ (n:ℝ) * grad e (tilt r) = slope r e ∧
    (n:ℝ) * grad e cRe =
      (if e.vert then -2*X e*Y e else (X e)^2-(Y e)^2+bias n) ∧
    (n:ℝ) * grad e cIm =
      (if e.vert then (X e)^2-(Y e)^2-bias n else 2*X e*Y e) := by
  have hn := e.pos.ne'
  cases hv : e.vert <;> simp only [grad, hv, slope, Bool.false_eq_true, ite_true,
    ite_false, p₀, tilt, p₂, cRe, cIm, bias] <;>
    refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

def coercive (a b c τ : ℝ) : Prop :=
  ∀ x y, τ*(x^2 + y^2) ≤ x*(a*x+b*y) + y*(b*x+c*y)

private theorem inv_one {s t u v M : ℝ} (ht : |t| ≤ 6)
    (h₀ : |u + v| ≤ M) (h₁ : |s*u+t*v| ≤ M) :
    |s-t| *|u| ≤ 7*M := by
  rw [← abs_mul]
  have h : (s-t)*u = s*u+t*v + -(t*(u+v)) := by ring
  rw [h]
  apply (abs_add_le _ _).trans
  rw [abs_neg,abs_mul]
  linarith [mul_le_mul_of_nonneg_left h₀ (abs_nonneg t),
            mul_le_mul_of_nonneg_right ht (le_trans (abs_nonneg _) h₀)]

private theorem push_back {n d ε s t u v : ℝ} (hn : 0<n) (hd : 0<d)
    (hg : 1 ≤ 3*n*d*|s-t|) (ht : |t|≤6)
    (h₀ : |u + v| ≤ n^2*ε) (h₁ : |s*u+t*v| ≤ n^2*ε) :
    |u| ≤ 21*n^3*d*ε := by
  calc
    |u| ≤ (3*n*d*|s-t|)*|u| := by simpa using mul_le_mul_of_nonneg_right hg (abs_nonneg u)
    _ = 3*n*d*(|s-t| *|u|) := by ring
    _ ≤ 3*n*d*(7*(n^2*ε)) :=
      mul_le_mul_of_nonneg_left (inv_one ht h₀ h₁) (by positivity)
    _ = _ := by ring

private theorem pairing {x u M K : ℝ} (hx : |x| ≤ M) (hu : |u| ≤ K) :
    x * u ≤ M * K := by
  have hm := le_trans (abs_nonneg _) hx
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul hx hu (abs_nonneg _) hm)

/-- No spectral formula needed: explicit two-by-two back-substitution
and the coercivity of the true inverse-update factor.  The annihilator
witness is a single real row (or one component of a complex row). -/
theorem transport {n d ε τ s t x y a b c : ℝ} (hn : 0<n) (hd : 0<d)
    (hτ : 0≤τ) (hA : coercive a b c τ)
    (hg : 1 ≤ 3*n*d*|s-t|) (hs : |s|≤6) (ht : |t|≤6)
    (hw : d ≤ 4*n^2*max |x| |y|)
    (h₀ : |(a*x+b*y) + (b*x+c*y)| ≤ n^2*ε)
    (h₁ : |s*(a*x+b*y)+t*(b*x+c*y)| ≤ n^2*ε) :
    τ ≤ 168*n^5*ε := by
  have hu := push_back hn hd hg ht h₀ h₁
  have hv : |b*x+c*y| ≤ 21*n^3*d*ε := by
    apply push_back hn hd (s:=t) (t:=s) (v:=a*x+b*y)
    · rw [abs_sub_comm]; exact hg
    · exact hs
    · rwa [add_comm]
    · rwa [add_comm]
  let M := max |x| |y|
  have hx : |x|≤M := le_max_left _ _
  have hy : |y|≤M := le_max_right _ _
  have hm : 0<M := by
    by_contra! hz
    have hz' := mul_nonpos_of_nonneg_of_nonpos (show 0≤4*n^2 by positivity) hz
    change d ≤ 4*n^2*M at hw
    linarith
  have hsq : M^2 ≤ x^2+y^2 := by
    unfold M
    rcases le_total |x| |y| with h | h
    · rw [max_eq_right h,sq_abs]; linarith [sq_nonneg x]
    · rw [max_eq_left h,sq_abs]; linarith [sq_nonneg y]
  have hc : τ*M ≤ 42*n^3*d*ε := by
    apply le_of_mul_le_mul_right _ hm
    calc
      τ*M*M = τ*M^2 := by ring
      _ ≤ τ*(x^2+y^2) := mul_le_mul_of_nonneg_left hsq hτ
      _ ≤ _ := hA x y
      _ ≤ M*(21*n^3*d*ε)+M*(21*n^3*d*ε) :=
         add_le_add (pairing hx hu) (pairing hy hv)
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ hd
  calc
    τ*d ≤ τ*(4*n^2*M) := mul_le_mul_of_nonneg_left hw hτ
    _ = (4*n^2)*(τ*M) := by ring
    _ ≤ (4*n^2)*(42*n^3*d*ε) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

theorem robust_row {e f : Branch n} (hne : e ≠ f)
    {r ε τ x y a b c : ℝ} (hr : r^2=2)
    (hτ : 0≤τ) (hA : coercive a b c τ)
    (hw : scale e f ≤ 4*(n:ℝ)^2*max |x| |y|)
    (h₀ : |(a*x+b*y) + (b*x+c*y)| ≤ (n:ℝ)^2*ε)
    (h₁ : |slope r e*(a*x+b*y)+slope r f*(b*x+c*y)| ≤ (n:ℝ)^2*ε) :
    τ ≤ 168*(n:ℝ)^5*ε := by
  have h := (scale_range hne).1
  have hr' : |r|≤2 := by nlinarith [sq_abs r]
  exact transport e.pos (by linarith : 0<scale e f) hτ hA (drive_gap hne hr)
    (slope_abs e hr') (slope_abs f hr') hw h₀ h₁

#print axioms drive_gap
#print axioms exact_columns
#print axioms robust_row
end
end Mesh.Two

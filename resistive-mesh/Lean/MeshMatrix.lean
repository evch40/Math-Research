import MeshWitness

/-! Separation of the actual six-by-two moment matrices.

Rows are the real and imaginary parts of z, z²/2, z³/3, differentiated
by exact lattice differences and multiplied by n. The two drive vectors
are the columns of 'exact_columns'. Candidate columns may use arbitrary
real coefficients, so a competing support need not be physically realizable.
The Schur factor, its coercivity, and the network-to-matrix identity remain
inputs; the margin here is for the unnormalized twelve scalar changes. -/

namespace Mesh.Two
open Mesh.One
noncomputable section
variable {n : ℕ}

inductive Moment
  | x | y | u | v | p | q

def channel (j : Moment) (e : Branch n) : ℝ :=
  match j with
  | .x => indicator false e
  | .y => indicator true e
  | .u => if e.vert then -Y e else X e
  | .v => if e.vert then X e else Y e
  | .p => if e.vert then -2*X e*Y e else X e^2-Y e^2+bias n
  | .q => if e.vert then X e^2-Y e^2-bias n else 2*X e*Y e

def field : Moment → ℝ → ℝ → ℝ
  | .x => fun x _ => x
  | .y => fun _ y => y
  | .u => p₂
  | .v => p₃
  | .p => cRe
  | .q => cIm

theorem six_columns (j : Moment) (e : Branch n) :
    (n:ℝ) * grad e (field j) = channel j e := by
  have hn := e.pos.ne'
  cases j
  case p => exact (exact_columns e 0).2.2.1
  case q => exact (exact_columns e 0).2.2.2
  all_goals
    cases hv : e.vert <;> simp [grad, field, channel, indicator, p₂, p₃, hv] <;>
      field_simp <;> ring

/-- Two sets of coefficients for the support (e,f), before division by n². -/
structure Model (n : ℕ) where
  e : Branch n
  f : Branch n
  A : Bool → ℝ
  B : Bool → ℝ

def combine (D : Model n) (j : Bool) (r : Branch n → ℝ) :=
  D.A j * r D.e + D.B j * r D.f

def entry (D : Model n) (i : Moment) (j : Bool) :=
  combine D j (channel i) / (n:ℝ)^2

/-- True support, Schur matrix ((a,b),(b,c)), second-drive parameter r. -/
def pair (e f : Branch n) (r a b c : ℝ) : Model n :=
  ⟨e,f, fun j => if j then slope r e*a+slope r f*b else a+b,
        fun j => if j then slope r e*b+slope r f*c else b+c⟩

def close (D G : Model n) (ε : ℝ) :=
  ∀ (i : Moment) (j : Bool), |entry D i j - entry G i j| ≤ ε

/-- A row has bounded error after the common n² scaling. -/
def Fit (D G : Model n) (ε : ℝ) (r : Branch n → ℝ) :=
  ∀ j, |combine D j r - combine G j r| ≤ (n:ℝ)^2*ε

variable {D G : Model n} {p q : Branch n → ℝ} {ε δ : ℝ}

theorem close.fit (h : close D G ε) (i : Moment) : Fit D G ε (channel i) := by
  intro j
  specialize h i j
  unfold entry at h
  have hn := D.e.pos
  rwa [← sub_div, abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)^2),
    div_le_iff₀ (by positivity), mul_comm ε] at h

private theorem Fit.plus (hp : Fit D G ε p) (hq : Fit D G δ q) :
    Fit D G (ε+δ) (fun e => p e + q e) := by
  intro j
  rw [show combine D j (fun e => p e + q e) - combine G j (fun e => p e + q e) =
    (combine D j p - combine G j p) + (combine D j q - combine G j q) by
      unfold combine; ring, mul_add]
  exact (abs_add_le _ _).trans (add_le_add (hp j) (hq j))

private theorem Fit.mul (hp : Fit D G ε p) {s : ℝ} (hs : |s| ≤ 1) :
    Fit D G ε (fun e => s * p e) := by
  intro j
  rw [show combine D j (fun e => s * p e) - combine G j (fun e => s * p e) =
    s * (combine D j p - combine G j p) by unfold combine; ring, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (hp j)

private theorem Fit.mono (hp : Fit D G ε p) (h : ε ≤ δ) :
    Fit D G δ p := fun j =>
  (hp j).trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))

private theorem Fit.replace (hp : Fit D G ε p)
    (he : p D.e = q D.e) (hf : p D.f = q D.f)
    (hu : p G.e = q G.e) (hv : p G.f = q G.f) : Fit D G ε q := by
  intro j
  simpa only [combine,he,hf,hu,hv] using hp j

private theorem Fit.zero {e f : Branch n} {r a b c : ℝ}
    (hp : Fit (pair e f r a b c) G ε p) (hu : p G.e=0) (hv : p G.f=0) :
    quiet e f r a b c ε (p e) (p f) := by
  have hz (j : Bool) : |combine (pair e f r a b c) j p| ≤ (n:ℝ)^2*ε := by
    simpa only [combine,hu,hv,mul_zero,add_zero,sub_zero] using hp j
  constructor
  · convert hz false using 2
    simp only [pair,combine,Bool.false_eq_true,ite_false]
    ring
  · convert hz true using 2
    simp only [pair,combine,ite_true]
    ring

private theorem coordc {a : ℝ} (h : |a| ≤ 1/2) : |a| ≤ 1 := by linarith

private theorem mixed_rows {u v : Branch n}
    (_hu : u.vert=false) (_hv : v.vert=true)
    (h : close D G ε) (he : 0 ≤ ε) :
    Fit D G (4*ε) (fun w => (linear w u v).1) ∧
    Fit D G (4*ε) (fun w => (linear w u v).2) := by
  have HX := h.fit .x
  have HY := h.fit .y
  have hX : |-X u| ≤ 1 := by rw [abs_neg]; exact coordc (X_bound u)
  have hY : |-Y u| ≤ 1 := by rw [abs_neg]; exact coordc (Y_bound u)
  have hx : |-X v| ≤ 1 := by rw [abs_neg]; exact coordc (X_bound v)
  have hy := coordc (Y_bound v)
  have ht : ε+ε+ε ≤ 4*ε := by linarith
  have ha := (((h.fit .u).plus (HX.mul hX)).plus (HY.mul hy)).mono ht
  have hb := (((h.fit .v).plus (HX.mul hY)).plus (HY.mul hx)).mono ht
  constructor
  · convert ha using 1
    funext w
    cases h : w.vert <;> simp [channel,indicator,linear,h] <;> ring
  · convert hb using 1
    funext w
    cases h : w.vert <;> simp [channel,indicator,linear,h] <;> ring

private theorem mixed_pass {e f u v : Branch n} {r a b c : ℝ}
    (hu : u.vert=false) (hv : v.vert=true)
    (hs : (G.e=u ∧ G.f=v) ∨ (G.e=v ∧ G.f=u))
    (h : close (pair e f r a b c) G ε) (he : 0 ≤ ε) :
    both e f r a b c (4*ε) (fun w => linear w u v) := by
  obtain ⟨ha,hb⟩ := mixed_rows hu hv h he
  have hz : linear G.e u v = (0,0) ∧ linear G.f u v = (0,0) := by
    rcases hs with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [h₁,h₂,linear,hu,hv]
  exact ⟨ha.zero (by rw [hz.1]) (by rw [hz.2]),
         hb.zero (by rw [hz.1]) (by rw [hz.2])⟩

private theorem sumc {a b : ℝ} (h : |a| ≤ 1/2) (k : |b| ≤ 1/2) :
    |a+b| ≤ 1 := (abs_add_le _ _).trans (by linarith)

private theorem negc {a : ℝ} (h : |a| ≤ 1) : |-a| ≤ 1 := by rwa [abs_neg]

private theorem mulc {a b : ℝ} (h : |a| ≤ 1/2) (k : |b| ≤ 1/2) :
    |a*b| ≤ 1/4 := by
  rw [abs_mul]
  exact (mul_le_mul h k (abs_nonneg b) (by norm_num : (0:ℝ)≤1/2)).trans (by norm_num)

private theorem biasc (e : Branch n) : |bias n| ≤ 1/2 := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (Nat.zero_lt_of_lt e.hi)
  unfold bias
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  nlinarith

/-- Rotate all columns back to horizontal coordinates if they are vertical. -/
private theorem straight {o : Bool} (he : D.e.vert=o) (hf : D.f.vert=o)
    (hu : G.e.vert=o) (hv : G.f.vert=o) (h : close D G ε) :
    Fit D G ε (fun _ => 1) ∧ Fit D G ε X ∧ Fit D G ε Y ∧
    (∃ t : ℝ, |t|≤1/2 ∧ Fit D G ε (fun w => X w^2-Y w^2+t)) ∧
    Fit D G ε (fun w => 2*X w*Y w) := by
  cases o
  · refine ⟨?_,?_,?_,⟨bias n,biasc D.e,?_⟩,?_⟩
    · apply (h.fit .x).replace <;> simp [channel,indicator,he,hf,hu,hv]
    · apply (h.fit .u).replace <;> simp [channel,he,hf,hu,hv]
    · apply (h.fit .v).replace <;> simp [channel,he,hf,hu,hv]
    · apply (h.fit .p).replace <;> simp [channel,he,hf,hu,hv]
    · apply (h.fit .q).replace <;> simp [channel,he,hf,hu,hv]
  · have hn : |-(1:ℝ)|≤1 := by norm_num
    refine ⟨?_,?_,?_,⟨-bias n,by rw [abs_neg]; exact biasc D.e,?_⟩,?_⟩
    · apply (h.fit .y).replace <;> simp [channel,indicator,he,hf,hu,hv]
    · apply (h.fit .v).replace <;> simp [channel,he,hf,hu,hv]
    · apply ((h.fit .u).mul hn).replace <;> simp [channel,he,hf,hu,hv]
    · apply (h.fit .q).replace <;> simp [channel,he,hf,hu,hv,sub_eq_add_neg]
    · apply ((h.fit .p).mul hn).replace <;> simp [channel,he,hf,hu,hv]

private theorem quad_rows {o : Bool} (he : D.e.vert=o) (hf : D.f.vert=o)
    (hu : G.e.vert=o) (hv : G.f.vert=o) (h : close D G ε) (u v : Branch n) :
    Fit D G (4*ε) (fun w => (quad w u v).1) ∧
    Fit D G (4*ε) (fun w => (quad w u v).2) := by
  obtain ⟨h₀,hx,hy,⟨t,ht,hr⟩,hi⟩ := straight he hf hu hv h
  have hX := sumc (X_bound u) (X_bound v)
  have hY := sumc (Y_bound u) (Y_bound v)
  have hc : |X u*X v-Y u*Y v-t| ≤ 1 := by
    apply (abs_sub _ _).trans
    have hxy := abs_sub (X u*X v) (Y u*Y v)
    linarith [mulc (X_bound u) (X_bound v),mulc (Y_bound u) (Y_bound v)]
  have hd : |X u*Y v+Y u*X v| ≤ 1 := by
    apply (abs_add_le _ _).trans
    linarith [mulc (X_bound u) (Y_bound v),mulc (Y_bound u) (X_bound v)]
  have hε : ε+ε+ε+ε ≤ 4*ε := by linarith
  constructor
  · have h1 := (((hr.plus (hx.mul (negc hX))).plus (hy.mul hY)).plus (h₀.mul hc)).mono hε
    convert h1 using 1
    funext w
    dsimp [quad,prod,root]
    ring
  · have h1 := (((hi.plus (hx.mul (negc hY))).plus (hy.mul (negc hX))).plus
      (h₀.mul hd)).mono hε
    convert h1 using 1
    funext w
    dsimp [quad,prod,root]
    ring

/-- Entrywise residual against any two-column representation implies
the smaller collection of annihilator inequalities. -/
theorem matrix_pass {e f : Branch n} {r a b c : ℝ}
    (h : close (pair e f r a b c) G ε) (he : 0 ≤ ε) :
    passes e f G.e G.f r a b c (4*ε) := by
  unfold passes
  split
  next hv =>
    have hi : Fit (pair e f r a b c) G ε (indicator (!G.e.vert)) := by
      cases h' : G.e.vert
      · exact h.fit .y
      · exact h.fit .x
    constructor
    · apply (hi.mono (show ε ≤ 4*ε by linarith)).zero
      · simp [indicator]
      · simp [indicator,hv]
    intro h₁ h₂
    obtain ⟨ha,hb⟩ := quad_rows (D:=pair e f r a b c) h₁ h₂ rfl hv.symm h G.e G.f
    have hz : quad G.e G.e G.f = (0,0) ∧ quad G.f G.e G.f = (0,0) := by
      simp [quad,prod,root]
    exact ⟨ha.zero (by rw [hz.1]) (by rw [hz.2]),
           hb.zero (by rw [hz.1]) (by rw [hz.2])⟩
  next hv =>
    split
    next hu =>
      have hf : G.f.vert=false := by cases h' : G.f.vert <;> simp_all
      exact mixed_pass hf hu (Or.inr ⟨rfl,rfl⟩) h he
    next hu =>
      have ha : G.e.vert=false := by cases h' : G.e.vert <;> simp_all
      have hb : G.f.vert=true := by cases h' : G.f.vert <;> simp_all
      exact mixed_pass ha hb (Or.inl ⟨rfl,rfl⟩) h he

/-- Uniform, no-spacing, pointwise separation of a true two-loss
moment matrix from every matrix on a different support of size at
most two.  A singleton is represented by repeating its index. -/
theorem matrix_identifies {e f : Branch n} (hne : e ≠ f)
    {r a b c τ : ℝ} (hr : r^2=2) (hτ : 0 ≤ τ) (hA : coercive a b c τ)
    (ht : 672*(n:ℝ)^5 * ε < τ) (h : close (pair e f r a b c) G ε) :
    (e=G.e ∧ f=G.f) ∨ (e=G.f ∧ f=G.e) := by
  have hε := (abs_nonneg _).trans (h .x false)
  apply accepted_identifies hne hr hτ hA _ (matrix_pass h hε)
  linarith

#print axioms six_columns
#print axioms matrix_pass
#print axioms matrix_identifies

def single (e : Branch n) (r a : ℝ) : Model n :=
  ⟨e,e,fun j => if j then slope r e*a else a,fun _ => 0⟩

@[simp] private theorem entry_zero (e : Branch n) (r : ℝ) (i : Moment) (j : Bool) :
    entry (single e r 0) i j = 0 := by simp [entry,combine,single]

private theorem one_diff {x y a b M : ℝ}
    (hm : 0 ≤ M) (h : |a-b| ≤ M) (hxy : |a*x-b*y| ≤ M) (hy : |y| ≤ 1/2) :
    |a| * |x-y| ≤ 2*M := by
  rw [← abs_mul,show a*(x-y)=(a*x-b*y)-(a-b)*y by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  linarith [mul_le_mul h hy (abs_nonneg y) hm]

private theorem single_drop {e u : Branch n} {r a b : ℝ}
    (h : close (single e r a) (single u r b) ε) (j : Moment) :
    |a*channel j e-b*channel j u| ≤ (n:ℝ)^2*ε := by
  simpa only [combine,single,Bool.false_eq_true,ite_false,zero_mul,add_zero]
    using h.fit j false

theorem single_identifies {e u : Branch n} {r a b τ : ℝ} (ha : τ ≤ a)
    (ht : 2*(n:ℝ)^3*ε < τ) (h : close (single e r a) (single u r b) ε) :
    e=u := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (Nat.zero_lt_of_lt e.hi)
  have hε := (abs_nonneg _).trans (h .x false)
  let M := (n:ℝ)^2*ε
  have hm : 0≤M := by unfold M; positivity
  have hu : M<τ := by
    calc
      _ ≤ 2*(n:ℝ)*M := by nlinarith
      _ = 2*(n:ℝ)^3*ε := by unfold M; ring
      _ < τ := ht
  have hi := single_drop h .x
  have hj := single_drop h .y
  have hor : e.vert=u.vert := by
    cases h1 : e.vert <;> cases h2 : u.vert <;> try rfl
    all_goals
      simp [channel,indicator,h1,h2] at hi hj
      unfold M at hu
      linarith [le_abs_self a]
  have h₀ : |a-b| ≤ M := by
    cases h2 : u.vert
    · simpa [channel,indicator,hor,h2] using hi
    · simpa [channel,indicator,hor,h2] using hj
  have hx : |a*X e-b*X u| ≤ M := by
    cases h2 : u.vert
    · simpa [channel,hor,h2] using single_drop h .u
    · simpa [channel,hor,h2] using single_drop h .v
  have hy : |a*Y e-b*Y u| ≤ M := by
    cases h2 : u.vert
    · simpa [channel,hor,h2] using single_drop h .v
    · have hz := single_drop h .u
      simp only [channel,hor,h2,ite_true] at hz
      rwa [show a*(-Y e)-b*(-Y u) = -(a*Y e-b*Y u) by ring, abs_neg] at hz
  by_contra hne
  have hg : |a| * gap e u ≤ 2*M := by
    rw [gap,mul_max_of_nonneg _ _ (abs_nonneg _)]
    exact max_le (one_diff hm h₀ hx (X_bound u)) (one_diff hm h₀ hy (Y_bound u))
  have hf : a ≤ 2*(n:ℝ)^3*ε := by
    calc
      _ ≤ |a| * ((n:ℝ)*gap e u) := (le_abs_self _).trans
        (le_mul_of_one_le_right (abs_nonneg _) (gap_lower hne hor))
      _ = (n:ℝ) * (|a| * gap e u) := by ring
      _ ≤ (n:ℝ)*(2*M) := mul_le_mul_of_nonneg_left hg e.pos.le
      _ = _ := by unfold M; ring
  linarith

abbrev Response := Moment → Bool → ℝ

/-- The matrix model including the empty support.
'Physical τ r S P' means P is an ideal matrix for support S. The
positive lower bounds allow every coercive Schur factor, not just
those obtained by inverting the network. -/
def Physical (τ r : ℝ) (S : Branch n → Prop) (P : Response) : Prop :=
  (S=(fun _ => False) ∧ P=(fun _ _ => 0)) ∨
  (∃ e a, τ≤a ∧ S=(fun g => g=e) ∧ P=entry (single e r a)) ∨
  (∃ e f a b c, e≠f ∧ coercive a b c τ ∧ S=(fun g => g=e ∨ g=f) ∧
     P=entry (pair e f r a b c))

def Within (P Q : Response) (ε : ℝ) : Prop :=
  ∀ i j, |P i j-Q i j| ≤ ε

private theorem Within.rev {P Q : Response} (h : Within P Q ε) : Within Q P ε := by
  intro i j
  rw [abs_sub_comm]
  exact h i j

private theorem single_nonzero {e : Branch n} {r a τ : ℝ} (ha : τ ≤ a)
    (ht : 2*(n:ℝ)^3*ε < τ)
    (h : Within (entry (single e r a)) (fun _ _ => 0) ε) : False := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (Nat.zero_lt_of_lt e.hi)
  have hε := (abs_nonneg _).trans (h .x false)
  have h1 : close (single e r a) (single e r 0) ε := by
    intro i j
    rw [entry_zero]
    exact h i j
  have hx : |a| ≤ (n:ℝ)^2*ε := by
    cases he : e.vert
    · simpa [channel,he,indicator] using single_drop h1 .x
    · simpa [channel,he,indicator] using single_drop h1 .y
  have hm : (n:ℝ)^2*ε ≤ 2*(n:ℝ)^3*ε := by
    have hh : (n:ℝ)^2 ≤ 2*(n:ℝ)^3 := by
      nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg (n:ℝ))]
    exact mul_le_mul_of_nonneg_right hh hε
  linarith [le_abs_self a]

private theorem double_nonzero {e f : Branch n} {r a b c τ : ℝ} (hne : e ≠ f)
    (hr : r^2=2) (hτ : 0 ≤ τ) (hA : coercive a b c τ)
    (ht : 672*(n:ℝ)^5 * ε < τ)
    (h : Within (entry (pair e f r a b c)) (fun _ _ => 0) ε) : False := by
  have h1 : close (pair e f r a b c) (single e r 0) ε := by
    intro i j
    rw [entry_zero]
    exact h i j
  have hi := matrix_identifies hne hr hτ hA ht h1
  simp [single,hne.symm] at hi

/-- Explicit margin of the full analytic matrix, uniform over all
Schur blocks satisfying the supplied coercivity threshold. -/
theorem support_margin {τ r : ℝ} {S T : Branch n → Prop} {P Q : Response}
    (hr : r^2=2) (hτ : 0 ≤ τ) (hp : Physical τ r S P) (hq : Physical τ r T Q)
    (ht : 672*(n:ℝ)^5*ε < τ) (hd : Within P Q ε) : S=T := by
  have hε := (abs_nonneg _).trans (hd .x false)
  have ht₁ (e : Branch n) : 2*(n:ℝ)^3*ε < τ := by
    have hn : (1:ℝ) ≤ n := by exact_mod_cast (Nat.zero_lt_of_lt e.hi)
    have hh : 2*(n:ℝ)^3 ≤ 672*(n:ℝ)^5 := by
      nlinarith [mul_le_mul_of_nonneg_left (show 1≤(n:ℝ)^2 by nlinarith)
        (show 0≤(n:ℝ)^3 by positivity)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hh hε) ht
  rcases hp with ⟨rfl,rfl⟩ | ⟨e,a,ha,rfl,rfl⟩ | ⟨e,f,a,b,c,hef,ha,rfl,rfl⟩ <;>
    rcases hq with ⟨rfl,rfl⟩ | ⟨u,d,hd',rfl,rfl⟩ | ⟨u,v,d,l,g,huv,hd',rfl,rfl⟩
  · rfl
  · exact False.elim (single_nonzero hd' (ht₁ u) hd.rev)
  · exact False.elim (double_nonzero huv hr hτ hd' ht hd.rev)
  · exact False.elim (single_nonzero ha (ht₁ e) hd)
  · have eq := single_identifies ha (ht₁ e) (show close (single e r a) (single u r d) ε from hd)
    rw [eq]
  · have h := matrix_identifies huv hr hτ hd' ht
      (show close (pair u v r d l g) (single e r a) ε from hd.rev)
    simp only [single] at h
    rcases h with h|h <;> exact False.elim (huv (h.1.trans h.2.symm))
  · exact False.elim (double_nonzero hef hr hτ ha ht hd)
  · have h := matrix_identifies hef hr hτ ha ht
      (show close (pair e f r a b c) (single u r d) ε from hd)
    simp only [single] at h
    rcases h with h|h <;> exact False.elim (hef (h.1.trans h.2.symm))
  · have h := matrix_identifies hef hr hτ ha ht
      (show close (pair e f r a b c) (pair u v r d l g) ε from hd)
    change (e=u ∧ f=v) ∨ (e=v ∧ f=u) at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · funext w; exact propext or_comm

/-- No noisy observation of twelve readings is compatible with two
different supports below the indicated radius. -/
theorem noisy_identifies {τ r : ℝ} {S T : Branch n → Prop} {P Q obs : Response}
    (hr : r^2=2) (hτ : 0 ≤ τ) (hp : Physical τ r S P) (hq : Physical τ r T Q)
    (ht : 1344*(n:ℝ)^5*ε < τ) (ha : Within P obs ε) (hb : Within Q obs ε) : S=T := by
  apply support_margin (ε:=ε+ε) hr hτ hp hq
  · linarith
  · intro i j
    exact (abs_sub_le _ (obs i j) _).trans (add_le_add (ha i j) (hb.rev i j))

#print axioms single_identifies
#print axioms support_margin
#print axioms noisy_identifies
end
end Mesh.Two


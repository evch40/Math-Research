import MeshAcquire

/-! A finite, severity-free decoder using interpolation at two rows.
First divide the drives by 7 and each of the six readouts by 2, as in
MeshAcquire. All tests below use the rescaled matrix, raw obs = 14 obs.
For two edges check the 36 possible pivot pairs of rows; division by
the largest minor is stable in the required residual norm. No inversion
of an n²-by-n² Laplacian or search over fault strengths is needed. -/
namespace Mesh.Two
open Mesh.One Finset
noncomputable section
variable {n : ℕ} {e f : Branch n} {t u r τ ε : ℝ} {P Q O : Response}

/-- Oriented two-row minor of the proposed support columns. -/
def minor (e f : Branch n) (i k : Moment) :=
  channel i e*channel k f - channel k e*channel i f

private theorem minor_nonzero (hd : e≠f) : ∃ i k, minor e f i k ≠ 0 := by
  by_contra! h
  have hor : e.vert=f.vert := by
    have hc := h .x .y
    cases he : e.vert <;> cases hf : f.vert <;> try rfl
    all_goals simp [minor,channel,indicator,he,hf] at hc
  have hu := gap_lower hd hor
  have hx : X e=X f := by
    cases hv : f.vert
    · have h1 := h .x .u
      simp [minor,channel,indicator,hor,hv] at h1
      linarith
    · have h1 := h .y .v
      simp [minor,channel,indicator,hor,hv] at h1
      linarith
  have hy : Y e=Y f := by
    cases hv : f.vert
    · have h1 := h .x .v
      simp [minor,channel,indicator,hor,hv] at h1
      linarith
    · have h1 := h .y .u
      simp [minor,channel,indicator,hor,hv] at h1
      linarith
  norm_num [gap,hx,hy] at hu

private theorem best (f : Moment → ℝ) : ∃ i, ∀ j, f j ≤ f i := by
  let I : Finset Moment := by
    classical
    exact {.x,.y,.u,.v,.p,.q}
  have hall (i : Moment) : i∈I := by
    classical
    simp only [I,Finset.mem_insert,Finset.mem_singleton]
    cases i <;> simp
  obtain ⟨i,_,hi⟩ := exists_max_image I f ⟨_,hall .x⟩
  exact ⟨i,fun j => hi _ (hall j)⟩

private theorem anchor (hd : e≠f) :
    ∃ i k, minor e f i k≠0 ∧ ∀ l m, |minor e f l m| ≤ |minor e f i k| := by
  have hb (i : Moment) := best (fun k => |minor e f i k|)
  choose g hg using hb
  obtain ⟨i,hi⟩ := best (fun j => |minor e f j (g j)|)
  have hm (l m : Moment) : |minor e f l m| ≤ |minor e f i (g i)| :=
    (hg l m).trans (hi l)
  obtain ⟨l,m,hne⟩ := minor_nonzero hd
  exact ⟨i,g i,abs_pos.mp ((abs_pos.mpr hne).trans_le (hm l m)),hm⟩

def fitTwo (e f : Branch n) (i k : Moment) (O : Response) : Model n :=
  ⟨e,f,fun j => (n:ℝ)^2*(O i j*channel k f-O k j*channel i f)/minor e f i k,
       fun j => (n:ℝ)^2*(O k j*channel i e-O i j*channel k e)/minor e f i k⟩

theorem interpolate {i k : Moment} (hd : minor e f i k≠0) (O : Response)
    (l : Moment) (j : Bool) :
    entry (fitTwo e f i k O) l j =
      (minor e f l k / minor e f i k)*O i j + (minor e f i l / minor e f i k)*O k j := by
  have hn := e.pos.ne'
  dsimp only [fitTwo, entry, combine]
  field_simp
  unfold minor
  ring

private theorem fixed_pair {i k : Moment} (hd : minor e f i k≠0)
    (a b : Bool → ℝ) (l : Moment) (j : Bool) :
    let P := entry (n:=n) ⟨e,f,a,b⟩
    (minor e f l k/minor e f i k)*P i j + (minor e f i l/minor e f i k)*P k j = P l j := by
  have hn := e.pos.ne'
  dsimp only [entry,combine]
  field_simp
  unfold minor
  ring

theorem interpolation_bound {i k : Moment} (hd : minor e f i k≠0)
    (hi : ∀ l m, |minor e f l m| ≤ |minor e f i k|)
    {a b : Bool → ℝ} (h : Within (entry ⟨e,f,a,b⟩) O ε) :
    Within (entry (fitTwo e f i k O)) O (3*ε) := by
  intro l j
  let P := entry (n:=n) ⟨e,f,a,b⟩
  have hu (ii kk w : Moment) :
      |(minor e f ii kk/minor e f i k)*(O w j-P w j)| ≤ ε := by
    have hc : |minor e f ii kk/minor e f i k|≤1 := by
      rw [abs_div, div_le_iff₀ (abs_pos.mpr hd),one_mul]
      exact hi _ _
    rw [abs_mul,abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (h w j)
  rw [interpolate hd]
  let U := minor e f l k/minor e f i k
  let V := minor e f i l/minor e f i k
  have h₀ : U*P i j + V*P k j = P l j := fixed_pair hd a b l j
  have h₁ := (abs_add_le (U*(O i j-P i j)+V*(O k j-P k j)) (P l j-O l j)).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (hu l k i) (hu i l k))) (h l j))
  change |U*O i j + V*O k j-O l j| ≤ _
  rw [show U*O i j + V*O k j-O l j =
        U*(O i j-P i j)+V*(O k j-P k j)+(P l j-O l j) by linarith]
  exact h₁.trans (by linarith)

def pivot (e : Branch n) : Moment := if e.vert then .y else .x

private theorem pivot_self (e : Branch n) : channel (pivot e) e = 1 := by
  cases he : e.vert <;> simp [pivot,channel,indicator,he]

private theorem channel_abs (i : Moment) (e : Branch n) : |channel i e|≤1 := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.zero_lt_of_lt e.hi
  have hk : 0 ≤ bias n := by unfold bias; positivity
  have hu : bias n ≤ 1/2 := by
    unfold bias
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hx := X_bound e
  have hy := Y_bound e
  have hp (z : ℝ) (h : |z|≤1/2) : z^2≤1/4 := by
    have hh := mul_le_mul h h (abs_nonneg _) (by norm_num)
    rw [←sq,sq_abs] at hh
    linarith
  have hx' := hp _ hx
  have hy' := hp _ hy
  cases i <;> cases he : e.vert <;>
    simp only [channel,indicator,he,Bool.false_eq_true,Bool.true_eq_false,
      ite_true,ite_false,abs_neg,abs_zero,abs_one] <;>
    norm_num1
  all_goals
    rw [abs_le]; constructor <;>
    nlinarith [sq_nonneg (X e),sq_nonneg (Y e),sq_nonneg (X e+Y e),
      sq_nonneg (X e-Y e),abs_le.mp hx,abs_le.mp hy]

def fitOne (e : Branch n) (O : Response) : Model n :=
  ⟨e,e,fun j => (n:ℝ)^2*O (pivot e) j,fun _ => 0⟩

private theorem interp_one {a : ℝ} (h : Within (entry (single e r a)) O ε) :
    Within (entry (fitOne e O)) O (2*ε) := by
  intro i j
  have hn := e.pos.ne'
  let P := entry (single e r a)
  have hm : P (pivot e) j * channel i e = P i j := by
    dsimp only [P,entry,single,combine]
    rw [pivot_self]
    ring
  have hb : |O (pivot e) j - P (pivot e) j| ≤ ε := by
    rw [abs_sub_comm]
    exact h _ _
  have hg : |O (pivot e) j * channel i e - P i j| ≤ ε := by
    rw [←hm, ←sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (channel_abs i e)).trans hb
  have hl : entry (fitOne e O) i j = O (pivot e) j * channel i e := by
    dsimp only [entry,combine,fitOne]
    field_simp
    ring
  rw [hl,two_mul]
  exact (abs_sub_le _ (P i j) _).trans (add_le_add hg (h i j))

private theorem single_gap {a b M : ℝ} (ha : τ ≤ a) (ht : 2*(n:ℝ)*M < τ)
    (h : ∀ i, |a * channel i e - b * channel i f| ≤ M) : e=f := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.zero_lt_of_lt e.hi
  have hm := (abs_nonneg _).trans (h .x)
  have hu : M < τ := by nlinarith
  have hor : e.vert=f.vert := by
    have hi := h .x
    have hj := h .y
    cases h1 : e.vert <;> cases h2 : f.vert <;> try rfl
    all_goals
      simp [channel,indicator,h1,h2] at hi hj
      linarith [le_abs_self a]
  have h₀ : |a-b| ≤ M := by
    cases h2 : f.vert
    · simpa [channel,indicator,hor,h2] using h .x
    · simpa [channel,indicator,hor,h2] using h .y
  have hc (x y : ℝ) (hy : |y|≤1) (hh : |a*x-b*y| ≤ M) : |a| * |x-y| ≤ 2*M := by
    rw [←abs_mul,show a*(x-y) = (a*x-b*y)-(a-b)*y by ring,two_mul]
    refine (abs_sub _ _).trans (add_le_add hh ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans h₀
  have gx : |a| * |X e-X f| ≤ 2*M := by
    apply hc _ _ (by linarith [X_bound f])
    cases h2 : f.vert
    · simpa [channel,hor,h2] using h .u
    · simpa [channel,hor,h2] using h .v
  have gy : |a| * |Y e-Y f| ≤ 2*M := by
    apply hc _ _ (by linarith [Y_bound f])
    cases h2 : f.vert
    · simpa [channel,hor,h2] using h .v
    · have hz := h .u
      simp only [channel,hor,h2,ite_true] at hz
      rwa [show a*(-Y e)-b*(-Y f) = -(a*Y e-b*Y f) by ring,abs_neg] at hz
  by_contra hd
  have hub : |a| * gap e f ≤ 2*M := by
    rw [gap,mul_max_of_nonneg _ _ (abs_nonneg _)]
    exact max_le gx gy
  have hlow := le_mul_of_one_le_right (abs_nonneg a) (gap_lower hd hor)
  linarith [mul_le_mul_of_nonneg_left hub e.pos.le,le_abs_self a]

/-- A candidate consists of zero rows of support, a singleton, or a
pair of distinct edges with an invertible two-row pivot. -/
inductive Pass (n : ℕ) (O : Response) (ε : ℝ) : ℕ → (Branch n → Prop) → Prop
  | empty (h : Within (fun _ _ => 0) O ε) : Pass n O ε 0 (fun _ => False)
  | one (e : Branch n) (h : Within (entry (fitOne e O)) O (2*ε)) :
      Pass n O ε 1 (fun g => g=e)
  | two (e f : Branch n) (hd : e≠f) (i k : Moment) (hm : minor e f i k≠0)
      (h : Within (entry (fitTwo e f i k O)) O (3*ε)) :
      Pass n O ε 2 (fun g => g=e ∨ g=f)

private theorem match_close {D G : Model n} {δ : ℝ}
    (h : Within (entry D) O ε) (k : Within (entry G) O δ) : close D G (ε+δ) := by
  intro i j
  refine (abs_sub_le _ (O i j) _).trans (add_le_add (h i j) ?_)
  rw [abs_sub_comm]
  exact k i j

private theorem read_first {a : ℝ} {G : Model n}
    (h : close (single e r a) G ε) (i : Moment) :
    |a * channel i e - combine G false (channel i)| ≤ (n:ℝ)^2*ε := by
  simpa only [combine,single,Bool.false_eq_true,ite_false,zero_mul,add_zero] using h.fit i false

private theorem no_zero_single {a : ℝ} (ha : τ≤a)
    (h : Within (entry (single e r a)) O ε)
    (hz : Within (fun _ _ => 0) O ε)
    (ht : 672*(n:ℝ)^5*(4*ε)<τ) : False := by
  have hm : close (single e r a) (single e r 0) (ε+ε) := by
    exact match_close h (by simpa only [Within,entry,combine,single,mul_zero,ite_self,
      zero_mul,add_zero,zero_div] using hz)
  have h₁ := read_first hm (pivot e)
  simp only [combine,single,Bool.false_eq_true,ite_false,pivot_self,
    add_zero,mul_one,sub_zero] at h₁
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.zero_lt_of_lt e.hi
  have he := (abs_nonneg _).trans (hz .x false)
  have h₂ : (n:ℝ)^2 ≤ (n:ℝ)^5 := by
    rw [show 5=2+3 by norm_num,pow_add]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hn)
  nlinarith only [mul_le_mul_of_nonneg_right h₂ he, h₁,abs_nonneg a,le_abs_self a,ht,
    ha,mul_nonneg (sq_nonneg (n:ℝ)) he]

private theorem no_other_single {a : ℝ} (ha : τ≤a)
    (h : Within (entry (single e r a)) O ε)
    (hs : Within (entry (fitOne f O)) O (2*ε))
    (ht : 672*(n:ℝ)^5*(4*ε)<τ) : e=f := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.zero_lt_of_lt e.hi
  have he := (abs_nonneg _).trans (h .x false)
  have h₁ : (n:ℝ)^3 ≤ (n:ℝ)^5 := by
    rw [show 5=3+2 by norm_num,pow_add]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hn)
  apply single_gap (b:=(n:ℝ)^2*O (pivot f) false)
    (M:=(n:ℝ)^2*(ε+2*ε)) ha
  · linarith only [mul_le_mul_of_nonneg_right h₁ he,ht,
      mul_nonneg (show (0:ℝ)≤(n:ℝ)^3 by positivity) he]
  intro i
  simpa only [fitOne,combine,zero_mul,add_zero] using read_first (match_close h hs) i

def Smallest (n : ℕ) (O : Response) (ε : ℝ) (S : Branch n → Prop) :=
  ∃ k, Pass n O ε k S ∧ ∀ l T, Pass n O ε l T → k≤l

variable {S T : Branch n → Prop}

/-- For the true support of size k every passing candidate of size at
most k has the same size and the same support. -/
theorem certificate (hr : r^2=2) (hτ : 0<τ) (hp : Physical τ r S P)
    (ht : 672*(n:ℝ)^5*(4*ε)<τ) (h : Within P O ε) :
    ∃ k, Pass n O ε k S ∧ ∀ l T, Pass n O ε l T → l≤k → k=l ∧ S=T := by
  have he := (abs_nonneg _).trans (h .x false)
  rcases hp with ⟨rfl,rfl⟩ | ⟨e,a,ha,rfl,rfl⟩ | ⟨e,f,a,b,c,hd,hA,rfl,rfl⟩
  · refine ⟨0,.empty h,?_⟩
    rintro _ _ (hz | ⟨e,hs⟩ | ⟨e,f,_,_,_,_,_⟩) hl
    · exact ⟨rfl,rfl⟩
    · omega
    · omega
  · refine ⟨1,.one e (interp_one h),?_⟩
    intro l T hh hl
    cases hh with
    | empty hz => exact False.elim (no_zero_single ha h hz ht)
    | one u hs =>
      have hh := no_other_single ha h hs ht
      exact ⟨rfl, by rw [hh]⟩
    | two => omega
  · obtain ⟨i,k,hm,hi⟩ := anchor hd
    have htwo : Within (entry (fitTwo e f i k O)) O (3*ε) :=
      interpolation_bound hm hi (a:=(pair e f r a b c).A) (b:=(pair e f r a b c).B) h
    refine ⟨2,.two e f hd i k hm htwo,?_⟩
    have uniq {G : Model n} {δ : ℝ} (hG : Within (entry G) O δ) (hδ : δ≤3*ε) :
        (e=G.e ∧ f=G.f) ∨ (e=G.f ∧ f=G.e) := by
      apply matrix_identifies hd hr hτ.le hA ht
      intro m j
      exact (match_close h hG m j).trans (by linarith)
    have not_one {u : Branch n} {s t : Bool → ℝ} {δ : ℝ}
        (hG : Within (entry (n:=n) ⟨u,u,s,t⟩) O δ) (hδ : δ≤3*ε) : False := by
      rcases uniq hG hδ with ⟨he,hf⟩ | ⟨he,hf⟩ <;> exact hd (he.trans hf.symm)
    intro l T hh _
    cases hh with
    | empty hz =>
      exfalso
      apply not_one (u:=e) (s:=fun _ => 0) (t:=fun _ => 0) (δ:=ε) _ (by linarith)
      simpa only [Within,entry,combine,zero_mul,add_zero,zero_div] using hz
    | one u hs =>
      exact False.elim (not_one hs (by linarith))
    | two s t _ j l _ hp =>
      have hh := uniq hp le_rfl
      change (e=s ∧ f=t) ∨ (e=t ∧ f=s) at hh
      rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨rfl,rfl⟩
      · exact ⟨rfl,funext (fun _ => propext or_comm)⟩

theorem smallest_iff (hr : r^2=2) (hτ : 0<τ) (hp : Physical τ r S P)
    (ht : 672*(n:ℝ)^5*(4*ε)<τ) (h : Within P O ε) :
    Smallest n O ε T ↔ S=T := by
  obtain ⟨k,hk,hh⟩ := certificate hr hτ hp ht h
  constructor
  · rintro ⟨l,hl,hmin⟩
    exact (hh l T hl (hmin _ _ hk)).2
  rintro rfl
  refine ⟨k,hk,?_⟩
  intro l T hl
  rcases le_total k l with h1 | h1
  · exact h1
  · exact (hh l T hl h1).1.le

/-- End-to-end finite test on a noisy, unit-budget acquisition. Choose
the first size (0,1,2) at which a passing candidate occurs. -/
theorem decode {z : Bool → Field} (hr : r^2=2) (hτ : 0<τ)
    (hz : Measured τ r S z) (ht : 37632*(n:ℝ)^5*ε<τ)
    (h : Within (moments n r z) O ε) :
    Smallest n (raw O) (14*ε) T ↔ S=T :=
  smallest_iff hr hτ (hz.physical hr) (by linarith) h.raw_scale

#print axioms interpolate
#print axioms interpolation_bound
#print axioms certificate
#print axioms decode

end
end Mesh.Two

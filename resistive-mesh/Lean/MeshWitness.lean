import MeshTwo

/-! Explicit annihilator rows for robust two-drive support testing.
A repeated candidate index denotes a singleton.  A pair of reals
denotes the two components of a complex linear functional. -/
namespace Mesh.Two
open Mesh.One
noncomputable section
variable {n : ℕ}

def size (z : ℝ × ℝ) : ℝ := max |z.1| |z.2|

def root (e u : Branch n) : ℝ × ℝ := (X e-X u,Y e-Y u)

def prod (z w : ℝ × ℝ) : ℝ × ℝ :=
  (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)

def quad (e u v : Branch n) : ℝ × ℝ := prod (root e u) (root e v)

theorem size_nonneg (z : ℝ × ℝ) : 0 ≤ size z :=
  (abs_nonneg _).trans (le_max_left _ _)

private theorem upper_sq (z : ℝ × ℝ) : z.1^2+z.2^2 ≤ 2*size z ^ 2 := by
  have h1 : z.1^2 ≤ size z ^ 2 := by
    rw [sq_le_sq,abs_of_nonneg (size_nonneg z)]; exact le_max_left _ _
  have h2 : z.2^2 ≤ size z ^ 2 := by
    rw [sq_le_sq,abs_of_nonneg (size_nonneg z)]; exact le_max_right _ _
  linarith

private theorem lower_sq (z : ℝ × ℝ) : size z ^ 2 ≤ z.1^2+z.2^2 := by
  unfold size
  rcases le_total |z.1| |z.2| with h | h
  · rw [max_eq_right h,sq_abs]; linarith [sq_nonneg z.1]
  · rw [max_eq_left h,sq_abs]; linarith [sq_nonneg z.2]

theorem prod_lower (z w : ℝ × ℝ) : size z * size w ≤ 2*size (prod z w) := by
  have h : (size z*size w)^2 ≤ (2*size (prod z w))^2 := by
    calc
      _ = size z^2 * size w^2 := mul_pow _ _ _
      _ ≤ (z.1^2+z.2^2)*(w.1^2+w.2^2) :=
        mul_le_mul (lower_sq _) (lower_sq _) (by positivity) (by positivity)
      _ = (prod z w).1^2+(prod z w).2^2 := by unfold prod; dsimp; ring
      _ ≤ 2*size (prod z w)^2 := upper_sq _
      _ ≤ _ := by nlinarith [sq_nonneg (size (prod z w))]
  exact le_trans (le_abs_self _) (by
    rw [← abs_of_nonneg (show 0≤2*size (prod z w) by linarith [size_nonneg (prod z w)])]
    exact sq_le_sq.mp h)

theorem gap_comm (e f : Branch n) : gap e f = gap f e := by
  unfold gap
  rw [abs_sub_comm (X e),abs_sub_comm (Y e)]

theorem gap_tri (e f u : Branch n) :
    gap e f ≤ gap e u + gap f u := by
  rw [gap_comm f u]
  apply max_le
  · exact (abs_sub_le _ (X u) _).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (abs_sub_le _ (Y u) _).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem remote {e f u v : Branch n} (hne : e ≠ f)
    (diff : ¬ ((e=u ∧ f=v) ∨ (e=v ∧ f=u))) :
    ∃ w, (w=e ∨ w=f) ∧ w≠u ∧ w≠v ∧
      gap e f ≤ 2 * max (gap w u) (gap w v) := by
  have hn := size_nonneg (root e f)
  change 0 ≤ gap e f at hn
  by_cases heu : e=u
  · subst u
    refine ⟨f,Or.inr rfl,Ne.symm hne,by tauto,?_⟩
    rw [gap_comm e f] at hn ⊢
    linarith [le_max_left (gap f e) (gap f v)]
  by_cases hev : e=v
  · subst v
    refine ⟨f,Or.inr rfl,by tauto,Ne.symm hne,?_⟩
    rw [gap_comm e f] at hn ⊢
    linarith [le_max_right (gap f u) (gap f e)]
  by_cases hfu : f=u
  · subst u
    refine ⟨e,Or.inl rfl,heu,hev,?_⟩
    linarith [le_max_left (gap e f) (gap e v)]
  by_cases hfv : f=v
  · subst v
    refine ⟨e,Or.inl rfl,heu,hev,?_⟩
    linarith [le_max_right (gap e u) (gap e f)]
  have hh := gap_tri e f u
  rcases le_total (gap e u) (gap f u) with hl | hl
  · refine ⟨f,Or.inr rfl,hfu,hfv,?_⟩
    linarith [le_max_left (gap f u) (gap f v)]
  · refine ⟨e,Or.inl rfl,heu,hev,?_⟩
    linarith [le_max_left (gap e u) (gap e v)]

private theorem scattered {w u v : Branch n} (hwu : w≠u) (hwv : w≠v)
    (hu : w.vert=u.vert) (hv : w.vert=v.vert) :
    max (gap w u) (gap w v) ≤ (n:ℝ)*(gap w u * gap w v) := by
  have h1 : 0 ≤ gap w u := size_nonneg (root w u)
  have h2 : 0 ≤ gap w v := size_nonneg (root w v)
  apply max_le
  · linarith [mul_le_mul_of_nonneg_left (gap_lower hwv hv) h1]
  · linarith [mul_le_mul_of_nonneg_left (gap_lower hwu hu) h2]

/-- Two true parallel edges versus two false parallel edges in the same
orientation. The explicit quadratic row is the corrected cubic minus
a linear combination of the first two complex rows. -/
theorem quad_witness {e f u v : Branch n} (hne : e ≠ f)
    (hef : e.vert=f.vert) (heu : e.vert=u.vert) (hev : e.vert=v.vert)
    (diff : ¬ ((e=u ∧ f=v) ∨ (e=v ∧ f=u))) :
    scale e f ≤ 4*(n:ℝ)^2 * max (size (quad e u v)) (size (quad f u v)) := by
  obtain ⟨w,hw,hu,hv,hgap⟩ := remote hne diff
  have hwe : w.vert=e.vert := by rcases hw with rfl|rfl <;> simp_all
  have ha := scattered hu hv (hwe.trans heu) (hwe.trans hev)
  have hb : gap w u * gap w v ≤ 2 * size (quad w u v) :=
    prod_lower (root w u) (root w v)
  have hz : size (quad w u v) ≤ max (size (quad e u v)) (size (quad f u v)) := by
    rcases hw with rfl|rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  rw [scale,ite_eq_left hef]
  calc
    _ ≤ (n:ℝ)*(2*((n:ℝ)*(gap w u * gap w v))) :=
       mul_le_mul_of_nonneg_left (hgap.trans (by linarith)) e.pos.le
    _ ≤ (n:ℝ)*(2*((n:ℝ)*(2 * size (quad w u v)))) := by
       exact mul_le_mul_of_nonneg_left
         (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb e.pos.le)
           (by norm_num)) e.pos.le
    _ = 4*(n:ℝ)^2 * size (quad w u v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)

/-- A candidate with one edge per orientation is tested using the
two linear coordinates after subtracting the corresponding candidate
coordinate for each orientation. -/
def linear (e u v : Branch n) : ℝ × ℝ :=
  if e.vert then (-(Y e-Y v),X e-X v) else (X e-X u,Y e-Y u)

theorem linear_size (e u v : Branch n) :
    size (linear e u v) = if e.vert then gap e v else gap e u := by
  cases h : e.vert <;> simp [size,linear,h,gap,max_comm,abs_sub_comm]

private theorem parallel_linear {e f u : Branch n} (hef : e.vert=f.vert) :
    scale e f ≤ 4*(n:ℝ)^2 * max (gap e u) (gap f u) := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt e.hi
  have hq : 2*(n:ℝ) ≤ 4*(n:ℝ)^2 := by nlinarith
  have hm : 0 ≤ gap e u := size_nonneg (root e u)
  have hu : gap e f ≤ 2 * max (gap e u) (gap f u) := by
    linarith [gap_tri e f u, le_max_left (gap e u) (gap f u),
      le_max_right (gap e u) (gap f u)]
  rw [scale,ite_eq_left hef]
  calc
    _ ≤ (n:ℝ)*(2*max (gap e u) (gap f u)) :=
      mul_le_mul_of_nonneg_left hu e.pos.le
    _ = 2*(n:ℝ)*max (gap e u) (gap f u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hq (hm.trans (le_max_left _ _))

private theorem mixed_linear {e f u v : Branch n} (hef : e.vert≠f.vert)
    (heu : e.vert=u.vert) (hfv : f.vert=v.vert)
    (diff : ¬ (e=u ∧ f=v)) :
    scale e f ≤ 4*(n:ℝ)^2 * max (gap e u) (gap f v) := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt e.hi
  have hl : 1 ≤ (n:ℝ) * max (gap e u) (gap f v) := by
    by_cases he : e=u
    · have hf : f≠v := fun h => diff ⟨he,h⟩
      exact (gap_lower hf hfv).trans (mul_le_mul_of_nonneg_left
        (le_max_right _ _) e.pos.le)
    exact (gap_lower he heu).trans (mul_le_mul_of_nonneg_left
        (le_max_left _ _) e.pos.le)
  have hm : 0 ≤ gap e u := size_nonneg (root e u)
  rw [scale,ite_eq_right hef]
  exact hl.trans (mul_le_mul_of_nonneg_right (by nlinarith : (n:ℝ) ≤ 4*(n:ℝ)^2)
    (hm.trans (le_max_left _ _)))

theorem mixed_witness {e f u v : Branch n} (hu : u.vert=false) (hv : v.vert=true)
    (diff : ¬ ((e=u ∧ f=v) ∨ (e=v ∧ f=u))) :
    scale e f ≤ 4*(n:ℝ)^2 * max (size (linear e u v)) (size (linear f u v)) := by
  rw [linear_size,linear_size]
  cases he : e.vert <;> cases hf : f.vert <;>
    simp only [Bool.false_eq_true,ite_true,ite_false]
  · exact parallel_linear (he.trans hf.symm)
  · apply mixed_linear (by simp [he,hf]) (he.trans hu.symm)
      (hf.trans hv.symm) (by tauto)
  · apply mixed_linear (by simp [he,hf]) (he.trans hv.symm)
      (hf.trans hu.symm) (by tauto)
  · exact parallel_linear (he.trans hf.symm)


/-- Bound on one real row of the two-drive residual after scaling by n². -/
def quiet (e f : Branch n) (r a b c ε x y : ℝ) : Prop :=
  |(a*x+b*y) + (b*x+c*y)| ≤ (n:ℝ)^2*ε ∧
  |slope r e*(a*x+b*y)+slope r f*(b*x+c*y)| ≤ (n:ℝ)^2*ε

def both (e f : Branch n) (r a b c ε : ℝ) (T : Branch n → ℝ × ℝ) : Prop :=
  quiet e f r a b c ε (T e).1 (T f).1 ∧ quiet e f r a b c ε (T e).2 (T f).2

private theorem robust_either {e f : Branch n} (hne : e ≠ f)
    {r a b c ε τ : ℝ} (hr : r^2=2) (hτ : 0 ≤ τ) (hA : coercive a b c τ)
    (T : Branch n → ℝ × ℝ)
    (hw : scale e f ≤ 4*(n:ℝ)^2 * max (size (T e)) (size (T f)))
    (hq : both e f r a b c ε T) :
    τ ≤ 168*(n:ℝ)^5 * ε := by
  have hu : max (size (T e)) (size (T f)) =
      max (max |(T e).1| |(T f).1|) (max |(T e).2| |(T f).2|) := by
    unfold size; ac_rfl
  rw [hu] at hw
  rcases le_total (max |(T e).1| |(T f).1|) (max |(T e).2| |(T f).2|) with h|h
  · rw [max_eq_right h] at hw
    exact robust_row hne hr hτ hA hw hq.2.1 hq.2.2
  · rw [max_eq_left h] at hw
    exact robust_row hne hr hτ hA hw hq.1.1 hq.1.2

def indicator (o : Bool) (e : Branch n) : ℝ :=
  if e.vert = o then 1 else 0

/-- Necessary inequalities for passing a nonempty candidate. A singleton
is used twice as a repeated polynomial root. For a parallel candidate,
the quadratic is needed only in the matching orientation case; otherwise
the missing-orientation row suffices. -/
def passes (e f u v : Branch n) (r a b c ε : ℝ) : Prop :=
  if u.vert = v.vert then
    quiet e f r a b c ε (indicator (!u.vert) e) (indicator (!u.vert) f) ∧
    (e.vert=u.vert → f.vert=u.vert → both e f r a b c ε (fun w => quad w u v))
  else if u.vert then both e f r a b c ε (fun w => linear w v u)
  else both e f r a b c ε (fun w => linear w u v)

/-- For a true pair and an accepted candidate the only possibility at
small residual is equality of the supports up to order. -/
theorem accepted_identifies {e f u v : Branch n} (hne : e ≠ f)
    {r a b c ε τ : ℝ} (hr : r^2=2) (hτ : 0 ≤ τ) (hA : coercive a b c τ)
    (ht : 168*(n:ℝ)^5 * ε < τ) (hq : passes e f u v r a b c ε) :
    (e=u ∧ f=v) ∨ (e=v ∧ f=u) := by
  by_contra diff
  apply (not_le.mpr ht)
  unfold passes at hq
  split at hq
  next hor =>
    by_cases hh : e.vert=u.vert ∧ f.vert=u.vert
    · have he := hh.1.trans hh.2.symm
      exact robust_either hne hr hτ hA (fun w => quad w u v) (quad_witness hne he hh.1
        (hh.1.trans hor) diff) (hq.2 hh.1 hh.2)
    · have hm : 1 ≤ max |indicator (!u.vert) e| |indicator (!u.vert) f| := by
        cases h : e.vert <;> cases h' : f.vert <;> cases h'' : u.vert <;>
          simp [h,h',h'',indicator] at hh ⊢
      have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt e.hi
      have hw : scale e f ≤ 4*(n:ℝ)^2 * max |indicator (!u.vert) e| |indicator (!u.vert) f| := by
        calc
          _ ≤ (n:ℝ) := (scale_range hne).2
          _ ≤ 4*(n:ℝ)^2 := by nlinarith
          _ ≤ _ := by simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 4*(n:ℝ)^2 by positivity)
      exact robust_row hne hr hτ hA hw hq.1.1 hq.1.2
  next hor =>
    split at hq
    next hu =>
      have hv : v.vert=false := by cases h : v.vert <;> simp [hu,h] at hor ⊢
      exact robust_either hne hr hτ hA (fun w => linear w v u) (mixed_witness hv hu (by tauto)) hq
    next hu =>
      have hu' : u.vert=false := by cases h : u.vert <;> simp [h] at hu ⊢
      have hv : v.vert=true := by cases h : v.vert <;> simp [hu',h] at hor ⊢
      exact robust_either hne hr hτ hA (fun w => linear w u v) (mixed_witness hu' hv diff) hq

#print axioms quad_witness
#print axioms mixed_witness
#print axioms accepted_identifies
end
end Mesh.Two

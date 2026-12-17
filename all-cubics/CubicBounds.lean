import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Local soundness lemmas for the checker in
"Cross-Wigner zeros for arbitrary cubic pairs and a uniform separation criterion".
The grid generation, execution and analytic results are separate from this file.
-/

namespace CubicBounds

/-- The modulus plus the real part is monotone in both components
on the closed upper half-plane. The squared radii are given. -/
theorem tilt {x y u v l h : ℝ} (hx : x ≤ u) (hy : 0 ≤ y) (hv : y ≤ v)
    (hh : 0 ≤ h) (hl2 : l^2 = x^2+y^2) (hh2 : h^2 = u^2+v^2) :
    l+x ≤ h+u := by
  have hu : 0 ≤ h+u := by
    by_contra! e
    have k := mul_pos_of_neg_of_neg e (show u-h < 0 by linarith)
    linarith [sq_nonneg v]
  have hk := mul_nonneg (sub_nonneg.mpr hx) hu
  have hj := mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ v+y by linarith)
  by_contra! m
  have a := mul_pos (show 0 < l-(h+u-x) by linarith)
    (show 0 < l+(h+u-x) by linarith)
  linarith

/-- Closest-pair pruning. The checker takes q = 1024 times its
square denominator. The supplied s and b are lower bounds for
q times the modulus and q times (modulus + real part), respectively.
Here t is the absolute real part of a square root of the parameter. -/
theorem keep {a t m V E q s b : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (htm : t^2 ≤ m)
    (h : 3*m+2*a*t ≤ a^2) (hv : E*a ≤ V) (he : 0 ≤ E) (hq : 0 ≤ q)
    (hs : s ≤ q*m) (hb : b ≤ 2*t^2*q) :
    0 ≤ V^2*q-3*E^2*s ∧ (V^2*q-3*E^2*s)^2 ≥ 2*V^2*E^2*b*q := by
  have hat : t ≤ a := by
    by_contra! hn
    linarith [mul_pos (sub_pos.mpr hn) (show 0 < t+a by linarith),
      mul_nonneg ha ht, sq_nonneg t]
  have h1 : 0 ≤ V+E*a-2*E*t := by
    linarith [mul_nonneg he (sub_nonneg.mpr hat)]
  have h2 := mul_nonneg (sub_nonneg.mpr hv) h1
  have h3 := mul_nonneg (sq_nonneg E) (sub_nonneg.mpr h)
  have h4 : 2*V*E*t+3*E^2*m ≤ V^2 := by linarith
  have h5 : 2*V*E*t*q ≤ V^2*q-3*E^2*s := by
    linarith [mul_le_mul_of_nonneg_right h4 hq, mul_le_mul_of_nonneg_left hs (sq_nonneg E)]
  have h6 : 0 ≤ 2*V*E*t*q := by
    have hV := (mul_nonneg he ha).trans hv
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hV) he) ht) hq
  refine ⟨h6.trans h5, ?_⟩
  have h7 := mul_nonneg (sub_nonneg.mpr h5)
    (add_nonneg (h6.trans h5) h6)
  have h8 := mul_nonneg (mul_nonneg (sq_nonneg V) (sq_nonneg E))
    (mul_nonneg (sub_nonneg.mpr hb) hq)
  linarith

private theorem absDiag (a b : ℝ) : |a+b| + |a-b| = 2*max |a| |b| := by
  rcases le_total |b| |a| with h|h
  · rw [max_eq_left h]
    rcases le_total 0 a with x|x
    · rw [abs_of_nonneg x] at h ⊢
      rcases abs_le.mp h with ⟨k,l⟩
      rw [abs_of_nonneg (show 0 ≤ a+b by linarith),
        abs_of_nonneg (show 0 ≤ a-b by linarith)]
      ring
    · rw [abs_of_nonpos x] at h ⊢
      rcases abs_le.mp h with ⟨k,l⟩
      rw [abs_of_nonpos (show a+b ≤ 0 by linarith),
        abs_of_nonpos (show a-b ≤ 0 by linarith)]
      ring
  · rw [max_eq_right h]
    rcases le_total 0 b with x|x
    · rw [abs_of_nonneg x] at h ⊢
      rcases abs_le.mp h with ⟨k,l⟩
      rw [abs_of_nonneg (show 0 ≤ a+b by linarith),
        abs_of_nonpos (show a-b ≤ 0 by linarith)]
      ring
    · rw [abs_of_nonpos x] at h ⊢
      rcases abs_le.mp h with ⟨k,l⟩
      rw [abs_of_nonpos (show a+b ≤ 0 by linarith),
        abs_of_nonneg (show 0 ≤ a-b by linarith)]
      ring

/-- One pair of error coefficients for any normal (u,v)
in the square [-1,1]^2, in particular any of the eight normals.
The column a+ib is multiplied by a variable complex coefficient. -/
theorem reserve {a b u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |u*a+v*b| + |v*a-u*b| ≤ 2*max |a| |b| := by
  have h1 (x : ℝ) : |u*x| ≤ |x| := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hu (abs_nonneg x)
  have h2 (x : ℝ) : |v*x| ≤ |x| := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hv (abs_nonneg x)
  have h3 : |(u*a+v*b)+(v*a-u*b)| ≤ 2*max |a| |b| := by
    rw [show (u*a+v*b)+(v*a-u*b)=u*(a-b)+v*(a+b) by ring, ← absDiag]
    linarith [abs_add_le (u*(a-b)) (v*(a+b)), h1 (a-b), h2 (a+b)]
  have h4 : |(u*a+v*b)-(v*a-u*b)| ≤ 2*max |a| |b| := by
    rw [show (u*a+v*b)-(v*a-u*b)=u*(a+b)+v*(b-a) by ring, ← absDiag]
    have r := h2 (b-a)
    rw [abs_sub_comm b a] at r
    linarith [abs_add_le (u*(a+b)) (v*(b-a)), h1 (a+b)]
  generalize u*a+v*b = c at *
  generalize v*a-u*b = d at *
  have h := absDiag (c+d) (c-d)
  rw [show (c+d)+(c-d)=2*c by ring, show (c+d)-(c-d)=2*d by ring,
      abs_mul, abs_mul, abs_of_pos (show (0:ℝ)<2 by norm_num)] at h
  linarith [max_le h3 h4]


/-- The new compressed affine margin, in units of the vertex compressor.
The two reserves e,h exclude truncation, and the two multipliers l,r
specify a test map l*W + r*H (or l*W + i*r*Im H). -/
theorem margin {l r e h w w' : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (x m d a c : Fin 6 → ℝ) (hx : ∀ j, |x j| ≤ 1)
    (hm : ∀ j, |m j-x j| ≤ d j) (hc : ∀ j, |a j-c j| ≤ 2)
    (hw : |w'-w| ≤ 1)
    (pass : l*(e+1)+r*(h+12) < l*w' + r*∑ j, (a j*m j - |a j| * d j)) :
    l*e+r*h < l*w + r*∑ j, c j*x j := by
  have hj (j : Fin 6) : a j*m j - |a j| * d j - c j*x j ≤ 2 := by
    have h1 : a j * (m j-x j) ≤ |a j| * d j := by
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hm j) (abs_nonneg _)
    have h2 : (a j-c j)*x j ≤ 2 := by
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      exact (mul_le_mul (hc j) (hx j) (abs_nonneg _) (by norm_num)).trans_eq (mul_one 2)
    linarith
  have ht : ∑ j, (a j*m j - |a j| * d j - c j*x j) ≤ ∑ _j : Fin 6, (2 : ℝ) :=
    Finset.sum_le_sum fun j _ => hj j
  rw [Finset.sum_sub_distrib] at ht
  norm_num at ht
  rw [Finset.sum_sub_distrib] at pass
  linarith [mul_le_mul_of_nonneg_left ht hr, mul_le_mul_of_nonneg_left (abs_le.mp hw).2 hl]

def radial (a b c d x y : ℝ) : ℝ := a+b*x+c*y+d*(x^2+y^2)

private theorem mix {p q t e : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hp : e < p) (hq : e < q) : e < (1-t)*p+t*q := by
  have h1 := mul_le_mul_of_nonneg_left (min_le_left p q) (sub_nonneg.mpr ht')
  have h2 := mul_le_mul_of_nonneg_left (min_le_right p q) ht
  linarith [lt_min hp hq]

/-- Every scalar projection is affine plus a coefficient times squared
modulus, after the origin of the gamma-square is shifted to the origin.
This is the extra 1/2 reserve over bilinear interpolation. -/
theorem square {a b c d x y : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (k0 : 0 ≤ y) (k1 : y ≤ 1)
    (ll : |d|/2 < radial a b c d 0 0)
    (lr : |d|/2 < radial a b c d 0 1)
    (rl : |d|/2 < radial a b c d 1 0)
    (rr : |d|/2 < radial a b c d 1 1) :
    0 < radial a b c d x y := by
  have h := mix h0 h1 (mix k0 k1 ll lr) (mix k0 k1 rl rr)
  have s : 0 ≤ x*(1-x)+y*(1-y) :=
    add_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (mul_nonneg k0 (sub_nonneg.mpr k1))
  have u : x*(1-x)+y*(1-y) ≤ 1/2 := by
    linarith [sq_nonneg (x-1/2), sq_nonneg (y-1/2)]
  have r := mul_le_mul (le_abs_self d) u s (abs_nonneg d)
  unfold radial at h ⊢
  linarith

/-- The normalized Bernstein control at (s,t) has a measured
departure from the four vertex values p,q,r,w. -/
theorem corner {s t d h p q r w v : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hp : h+|d|/2 < p) (hq : h+|d|/2 < q)
    (hr : h+|d|/2 < r) (hw : h+|d|/2 < w)
    (err : |(1-s)*((1-t)*p+t*q)+s*((1-t)*r+t*w)-v| ≤ h) :
    |d|/2 < v := by
  linarith [mix hs hs' (mix ht ht' hp hq) (mix ht ht' hr hw), (abs_le.mp err).2]

/-- Combines the gamma-square tests at each of the 35 controls into
a positivity certificate over the entire parameter and grid edge.
The weights are arbitrary nonnegative, nontrivial Bernstein weights. -/
theorem edge {x y : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (k0 : 0 ≤ y) (k1 : y ≤ 1)
    (a b c d : Fin 7 → Fin 5 → ℝ) (u : Fin 7 → ℝ) (v : Fin 5 → ℝ)
    (test : ∀ i j, ∀ s t : ℝ, (s=0 ∨ s=1) → (t=0 ∨ t=1) →
      |d i j|/2 < radial (a i j) (b i j) (c i j) (d i j) s t)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (su : ∃ i, 0 < u i) (sv : ∃ j, 0 < v j) :
    0 < ∑ i, ∑ j, u i*v j*radial (a i j) (b i j) (c i j) (d i j) x y := by
  have pos (i : Fin 7) (j : Fin 5) :
      0 < radial (a i j) (b i j) (c i j) (d i j) x y :=
    square h0 h1 k0 k1 (test i j _ _ (.inl rfl) (.inl rfl))
      (test i j _ _ (.inl rfl) (.inr rfl))
      (test i j _ _ (.inr rfl) (.inl rfl)) (test i j _ _ (.inr rfl) (.inr rfl))
  obtain ⟨i,hi⟩ := su
  obtain ⟨j,hj⟩ := sv
  have h (i : Fin 7) (j : Fin 5) :
      0 ≤ u i*v j*radial (a i j) (b i j) (c i j) (d i j) x y :=
    mul_nonneg (mul_nonneg (hu _) (hv _)) (pos i j).le
  refine Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => h a b) ?_
  refine ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun b _ => h i b) ?_⟩
  exact ⟨j, Finset.mem_univ _, mul_pos (mul_pos hi hj) (pos i j)⟩

#print axioms tilt
#print axioms keep
#print axioms reserve
#print axioms margin
#print axioms square
#print axioms corner
#print axioms edge

end CubicBounds

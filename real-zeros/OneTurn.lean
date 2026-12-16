import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

/-!
# Uniform disk test for the one-turn quartic

The paper uses Rouché's theorem. Here we prove the whole single-disk
test by a contraction instead. Hypotheses are the centre tests and the
arc displacement bound. The mesh inequalities themselves are checked
in integer arithmetic by OneTurn.py, not by this file.
-/

open Complex

noncomputable section
namespace OneTurn
set_option maxHeartbeats 900000

def a : ℂ := -2 + I/2
def b : ℂ := -3*I/2
def c : ℂ := -I/2

def F (x z : ℂ) := x^4 + (a*z^2-3)*x^2 + b*z^3*x + c*z^4-a*z^2/2+3/4
def D (x z : ℂ) := 4*x^3 + 2*(a*z^2-3)*x + b*z^3

private lemma abound : ‖a‖ ≤ 5/2 := by
  unfold a
  refine le_trans (norm_add_le _ _) ?_
  norm_num [norm_div]
private lemma bbound : ‖b‖ ≤ 3/2 := by
  norm_num [b, norm_div, norm_mul]
private lemma cbound : ‖c‖ ≤ 1/2 := by
  norm_num [c, norm_div]

private lemma diffPow {u v : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (m : ℕ) :
    ‖u^(m+1)-v^(m+1)‖ ≤ (m+1 : ℝ)*R^m*‖u-v‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show u^(m+1+1)-v^(m+1+1) =
      u*(u^(m+1)-v^(m+1))+(u-v)*v^(m+1) by ring]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul, norm_mul, norm_pow]
    calc
      _ ≤ R*((m+1 : ℝ)*R^m*‖u-v‖)+‖u-v‖*R^(m+1) := by gcongr
      _ = _ := by push_cast; ring

private lemma powArc {z t : ℂ} (hz : ‖z‖ ≤ 1) (ht : ‖t‖ ≤ 1)
    (hs : ‖z-t‖ ≤ 1/2000) (m : ℕ) :
    ‖z^(m+1)-t^(m+1)‖ ≤ (m+1 : ℝ)/2000 := by
  have h := diffPow (by norm_num) hz ht m
  rw [one_pow, mul_one] at h
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ (m:ℝ)+1 by positivity)])

private lemma data {z t w : ℂ} {L : ℝ} (hz : ‖z‖ ≤ 1) (ht : ‖t‖ ≤ 1)
    (hs : ‖z-t‖ ≤ 1/2000) (hw : ‖w‖ ≤ L) (hf : ‖F w t‖ ≤ 1/10000) :
    ‖F w z‖ ≤ (1+L^2)*(3/800) ∧ ‖D w z-D w t‖ ≤ (1+L^2)/200 ∧
    ‖6*w^2+a*z^2-3‖ ≤ 6*(1+L^2) ∧ ‖4*w‖ ≤ 2*(1+L^2) := by
  have hl := (norm_nonneg w).trans hw
  have d2 : ‖z^2-t^2‖ ≤ 2/2000 := by have h := powArc hz ht hs 1; norm_num at h ⊢; exact h
  have d3 : ‖z^3-t^3‖ ≤ 3/2000 := by have h := powArc hz ht hs 2; norm_num at h ⊢; exact h
  have d4 : ‖z^4-t^4‖ ≤ 4/2000 := by have h := powArc hz ht hs 3; norm_num at h ⊢; exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show F w z = F w t + a*(z^2-t^2)*w^2 + b*(z^3-t^3)*w + c*(z^4-t^4)
        + (-a/2)*(z^2-t^2) by unfold F; ring]
    have h2 : ‖-a/2‖ ≤ 5/4 := by rw [norm_div, norm_neg]; norm_num; linarith [abound]
    calc
      _ ≤ ‖F w t‖ + ‖a*(z^2-t^2)*w^2‖ + ‖b*(z^3-t^3)*w‖ + ‖c*(z^4-t^4)‖
          + ‖(-a/2)*(z^2-t^2)‖ := by
        grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le]
      _ ≤ 1/10000 + 5/2*(2/2000)*L^2 + 3/2*(3/2000)*L + 1/2*(4/2000)
          + 5/4*(2/2000) := by
        simp only [norm_mul, norm_pow]
        have := abound; have := bbound; have := cbound
        gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (L-1)]
  · rw [show D w z - D w t = 2*a*(z^2-t^2)*w + b*(z^3-t^3) by unfold D; ring]
    refine le_trans (norm_add_le _ _) ?_
    simp only [norm_mul]
    norm_num
    calc
      _ ≤ 2*(5/2)*(2/2000)*L + 3/2*(3/2000) := by
        have := abound; have := bbound
        gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (L-1)]
  · refine le_trans (norm_sub_le _ _) ?_
    grw [norm_add_le]
    simp only [norm_mul, norm_pow]
    norm_num
    calc
      _ ≤ 6*L^2 + 5/2*1^2 + 3 := by have := abound; gcongr
      _ ≤ _ := by norm_num; linarith
  · rw [norm_mul]; norm_num; nlinarith [sq_nonneg (L-1)]


private def sec (z t w h k : ℂ) :=
  (D w z - D w t) + (6*w^2+a*z^2-3)*(h+k) +
  4*w*(h^2 + h*k + k^2) + (h+k)*(h^2+k^2)

private lemma sec_id (z t w h k : ℂ) :
    (F (w+h) z - D w t*h) - (F (w+k) z - D w t*k) = sec z t w h k * (h-k) := by
  unfold sec F D
  ring

private lemma sec_bound {z t w h k : ℂ} {L : ℝ}
    (hd : ‖D w z-D w t‖ ≤ (1+L^2)/200)
    (h2 : ‖6*w^2+a*z^2-3‖ ≤ 6*(1+L^2)) (h3 : ‖4*w‖ ≤ 2*(1+L^2))
    (hh : ‖h‖ ≤ 1/50) (hk : ‖k‖ ≤ 1/50) :
    ‖sec z t w h k‖ ≤ (1+L^2)/100 + 6*(1+L^2)*(‖h‖+‖k‖) := by
  have hw : ‖h^2+h*k+k^2‖ ≤ 3/2500 := by
    grw [norm_add_le, norm_add_le, norm_pow, norm_pow, norm_mul, hh, hk]
    norm_num
  have hx : ‖(h+k)*(h^2+k^2)‖ ≤ 1/30000 := by
    grw [norm_mul, norm_add_le, norm_add_le, norm_pow, norm_pow, hh, hk, hh, hk]
    norm_num
  unfold sec
  grw [norm_add_le, norm_add_le, norm_add_le, hd, norm_mul, norm_mul,
    h2, h3, norm_add_le, hw, hx]
  nlinarith [sq_nonneg L]

private lemma min_zero {E : ℂ → ℂ} (hc : Continuous E)
    (hs : ∀ h, ‖h‖ ≤ 1/50 → ‖E h‖ < 1/50)
    (hk : ∀ h k, ‖h‖ ≤ 1/50 → ‖k‖ ≤ 1/50 → ‖E h-E k‖ ≤ 4/5*‖h-k‖) :
    ∃ h, ‖h‖ < 1/50 ∧ E h = h := by
  have ic := isCompact_closedBall (0 : ℂ) (1/50)
  obtain ⟨h, hh, hm⟩ := ic.exists_isMinOn (f := fun v => ‖E v-v‖)
    (by exact ⟨0, by simp⟩) (hc.sub continuous_id).norm.continuousOn
  have h1 : ‖h‖ ≤ 1/50 := by simpa [Metric.mem_closedBall] using hh
  have h2 := hs h h1
  have aux : ‖E h-h‖ ≤ ‖E (E h)-E h‖ := hm (show E h ∈ Metric.closedBall (0 : ℂ) (1/50) by
    simpa [Metric.mem_closedBall] using h2.le)
  have eq : E h = h := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    linarith [hk (E h) h h2.le h1, norm_nonneg (E h-h)]
  exact ⟨h, eq ▸ h2, eq⟩

/-- Each successful disk test gives a unique simple root for EVERY
parameter in the prescribed neighbourhood, including arc endpoints. -/
theorem disk_test {z t w : ℂ} {L : ℝ} (hz : ‖z‖ ≤ 1) (ht : ‖t‖ ≤ 1)
    (hs : ‖z-t‖ ≤ 1/2000) (hw : ‖w‖ ≤ L) (hf : ‖F w t‖ ≤ 1/10000)
    (hd : 7/20*(1+L^2) ≤ ‖D w t‖) :
    ∃ x, F x z = 0 ∧ ‖x-w‖ < 1/50 ∧ D x z ≠ 0 ∧
      ∀ y, F y z = 0 → ‖y-w‖ ≤ 1/50 → y = x := by
  obtain ⟨h0,h1,h2,h3⟩ := data hz ht hs hw hf
  have dp : 0 < ‖D w t‖ := by nlinarith [sq_nonneg L]
  have dn := norm_pos_iff.mp dp
  let E := fun h => -(F (w+h) z - D w t*h) / D w t
  have move (h k : ℂ) : E h - E k = -(sec z t w h k * (h-k)) / D w t := by
    unfold E
    rw [← sub_div, ← sec_id]; ring
  have q (h k : ℂ) (hh : ‖h‖ ≤ 1/50) (hk : ‖k‖ ≤ 1/50) :
      ‖sec z t w h k‖ ≤ 4/5*‖D w t‖ := by
    refine (sec_bound h1 h2 h3 hh hk).trans ?_
    grw [hh, hk, ← hd]
    nlinarith [sq_nonneg L]
  have m (h : ℂ) (hh : ‖h‖ ≤ 1/50) : ‖E h‖ < 1/50 := by
    have aux := sec_bound h1 h2 h3 hh (show ‖(0:ℂ)‖ ≤ 1/50 by simp)
    rw [norm_zero, add_zero] at aux
    have eq := sec_id z t w h 0
    rw [add_zero, mul_zero, sub_zero, sub_zero] at eq
    unfold E
    rw [norm_div, norm_neg, div_lt_iff₀ dp, sub_eq_iff_eq_add.mp eq]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_mul]
    grw [h0, aux, hh, ← hd]
    nlinarith [sq_nonneg L]
  have n (h k : ℂ) (hh : ‖h‖ ≤ 1/50) (hk : ‖k‖ ≤ 1/50) :
      ‖E h-E k‖ ≤ 4/5*‖h-k‖ := by
    rw [move, norm_div, norm_neg, norm_mul, div_le_iff₀ dp]
    grw [q h k hh hk]
    exact le_of_eq (by ring)
  obtain ⟨h,hh,he⟩ := min_zero (E := E) (by unfold E F; fun_prop) m n
  have iff0 (k : ℂ) : E k = k ↔ F (w+k) z = 0 := by
    unfold E
    rw [div_eq_iff dn]
    constructor
    · intro ha; linear_combination -ha
    · intro ha; linear_combination -ha
  refine ⟨w+h, (iff0 h).mp he, by simpa using hh, ?_, ?_⟩
  · have qh := q h h hh.le hh.le
    rw [show sec z t w h h = D (w+h) z - D w t by unfold sec D; ring] at qh
    intro eq
    rw [eq, zero_sub, norm_neg] at qh
    linarith
  · intro y hy hk
    have hy' : E (y-w) = y-w := (iff0 _).mpr (by simpa using hy)
    have hn := n (y-w) h hk hh.le
    rw [hy', he] at hn
    have eq : y-w = h := sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y-w-h)]))
    rw [← eq]
    ring

theorem upper_clearance {x w : ℂ} (hw : 1/32 < w.im) (hx : ‖x-w‖ < 1/50) :
    9/800 < x.im := by
  have h := abs_im_le_norm (x-w)
  rw [sub_im] at h
  linarith [(abs_le.mp h).1]


/-- A selection from these disks is continuous. The statement allows
a closed arc as the parameter set, including both endpoints. -/
theorem arc_continuous {t w : ℂ} {L : ℝ} {S : Set ℂ} {x : ℂ → ℂ}
    (ht : ‖t‖ ≤ 1) (hw : ‖w‖ ≤ L) (hf : ‖F w t‖ ≤ 1/10000)
    (hd : 7/20*(1+L^2) ≤ ‖D w t‖)
    (hS : ∀ z ∈ S, ‖z‖ ≤ 1 ∧ ‖z-t‖ ≤ 1/2000)
    (hx : ∀ z ∈ S, F (x z) z = 0 ∧ ‖x z-w‖ ≤ 1/50) :
    ContinuousOn x S := by
  intro y hy
  refine Metric.continuousWithinAt_iff.mpr ?_
  intro ε he
  have c : ContinuousAt (fun z => F (x y) z) y := by unfold F; fun_prop
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp c (ε/20) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro z hz hz'
  have small := h hz'
  rw [dist_eq_norm, (hx y hy).1, sub_zero] at small
  obtain ⟨h0,h1,h2,h3⟩ := data (hS z hz).1 ht (hS z hz).2 hw hf
  let u := x z-w
  let v := x y-w
  have hu : ‖u‖ ≤ 1/50 := (hx z hz).2
  have hv : ‖v‖ ≤ 1/50 := (hx y hy).2
  have hq := sec_bound h1 h2 h3 hu hv
  grw [hu,hv] at hq
  have hd' : 1/20 ≤ ‖D w t+sec z t w u v‖ := by
    have aux := norm_sub_le (D w t + sec z t w u v) (sec z t w u v)
    rw [add_sub_cancel_right] at aux
    nlinarith [sq_nonneg L]
  have eq : F (x y) z = (D w t+sec z t w u v) * (x y - x z) := by
    have aux := sec_id z t w u v
    rw [show w+u = x z by unfold u; ring, show w+v = x y by unfold v; ring,
      (hx z hz).1] at aux
    unfold u v at *
    linear_combination -aux
  rw [eq, norm_mul] at small
  rw [dist_comm, dist_eq_norm]
  linarith [mul_le_mul_of_nonneg_right hd' (norm_nonneg (x y-x z))]


private lemma tight {z t w x : ℂ} {L : ℝ} (hz : ‖z‖ ≤ 1) (ht : ‖t‖ ≤ 1)
    (hs : ‖z-t‖ ≤ 1/2000) (hw : ‖w‖ ≤ L) (hf : ‖F w t‖ ≤ 1/10000)
    (hd : 7/20*(1+L^2) ≤ ‖D w t‖) (hx : F x z = 0) (hx' : ‖x-w‖ ≤ 1/50) :
    ‖x-w‖ ≤ 9/500 := by
  obtain ⟨h0,h1,h2,h3⟩ := data hz ht hs hw hf
  have hq := sec_bound h1 h2 h3 hx' (show ‖(0:ℂ)‖ ≤ 1/50 by simp)
  rw [norm_zero, add_zero] at hq
  grw [hx'] at hq
  have aux := norm_sub_le (D w t + sec z t w (x-w) 0) (sec z t w (x-w) 0)
  rw [add_sub_cancel_right] at aux
  have low : 11/50*(1+L^2) ≤ ‖D w t + sec z t w (x-w) 0‖ := by linarith
  have eq : -F w z = (D w t + sec z t w (x-w) 0) * (x-w) := by
    have h := sec_id z t w (x-w) 0
    rw [add_sub_cancel, add_zero, hx] at h
    linear_combination h
  have e := congrArg norm eq
  rw [norm_neg, norm_mul] at e
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1+L^2 by positivity)
  linarith [mul_le_mul_of_nonneg_right low (norm_nonneg (x-w)), sq_nonneg L]

/-- Two disks passing their tests at the same parameter z must isolate
the same root whenever the centres move by at most 1/50. No root
permutation or simplicity hypothesis is needed here. -/
theorem glue {z t w u v x y : ℂ} {L K : ℝ} (hz : ‖z‖ ≤ 1)
    (ht : ‖t‖ ≤ 1) (hs : ‖z-t‖ ≤ 1/2000) (hw : ‖w‖ ≤ L)
    (hf : ‖F w t‖ ≤ 1/10000) (hd : 7/20*(1+L^2) ≤ ‖D w t‖)
    (hu : ‖u‖ ≤ 1) (hr : ‖z-u‖ ≤ 1/2000) (hv : ‖v‖ ≤ K)
    (hg : ‖F v u‖ ≤ 1/10000) (he : 7/20*(1+K^2) ≤ ‖D v u‖)
    (hx : F x z = 0) (hx' : ‖x-w‖ ≤ 1/50) (hy : F y z = 0) (hy' : ‖y-v‖ ≤ 1/50)
    (hm : ‖v-w‖ ≤ 1/50) : x = y := by
  have hh := tight hz ht hs hw hf hd hx hx'
  have hk : ‖y-w‖ ≤ 19/500 := by
    linarith [tight hz hu hr hv hg he hy hy', norm_sub_le_norm_sub_add_norm_sub y v w]
  obtain ⟨h0,h1,h2,h3⟩ := data hz ht hs hw hf
  let p := x-w
  let q := y-w
  have h4 : ‖p‖ ≤ 9/500 := hh
  have h5 : ‖q‖ ≤ 19/500 := hk
  have pq : ‖p^2+p*q+q^2‖ ≤ 1/400 := by
    grw [norm_add_le, norm_add_le, norm_pow, norm_pow, norm_mul, h4, h5]
    norm_num
  have pu : ‖(p+q)*(p^2+q^2)‖ ≤ 1/10000 := by
    grw [norm_mul, norm_add_le, norm_add_le, norm_pow, norm_pow, h4, h5, h4, h5]
    norm_num
  have bnd : ‖sec z t w p q‖ < ‖D w t‖ := by
    unfold sec
    grw [norm_add_le, norm_add_le, norm_add_le, h1, norm_mul, norm_mul,
      h2, h3, norm_add_le, h4, h5, pq, pu]
    nlinarith [sq_nonneg L]
  have eq : (D w t+sec z t w p q)*(p-q) = 0 := by
    have aux := sec_id z t w p q
    rw [show w+p = x by unfold p; ring, show w+q = y by unfold q; ring, hx, hy] at aux
    linear_combination -aux
  rcases mul_eq_zero.mp eq with ha|ha
  · rw [show sec z t w p q = -D w t by linear_combination ha, norm_neg] at bnd
    exact (lt_irrefl _ bnd).elim
  · unfold p q at ha
    linear_combination ha

#print axioms glue
#print axioms arc_continuous
#print axioms disk_test
#print axioms upper_clearance
end OneTurn

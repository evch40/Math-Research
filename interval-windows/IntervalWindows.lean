import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Real Set MeasureTheory
open scoped Interval Pointwise
namespace IntervalWindows


/-! The positive even signal in Theorem 1. The power convention at zero
does not affect any interval integral. -/

noncomputable def signal (x : ℝ) : ℝ := |x| ^ (-5/11 : ℝ) * Real.exp (-|x|)

private theorem even_integrable {f : ℝ → ℝ} (he : ∀ t, f (-t) = f t)
    (hi : IntegrableOn f (Ioi 0) volume) : Integrable f := by
  have hj : IntegrableOn f (Iio 0) volume := by
    have negSet : -(Ioi (0 : ℝ)) = Iio (0 : ℝ) := by
      ext x
      change 0 < -x ↔ x < 0
      simp
    simpa only [negSet, he] using hi.comp_neg
  have hk : IntegrableOn f (Iic 0) volume :=
    (integrableOn_Iic_iff_integrableOn_Iio).2 hj
  exact integrableOn_univ.1 ((Iic_union_Ioi (a := (0 : ℝ))) ▸ hk.union hi)

@[simp] theorem signal_neg (t : ℝ) : signal (-t) = signal t := by
  simp only [signal, abs_neg]

theorem signal_pos {t : ℝ} (ht : 0 < t) : 0 < signal t :=
  mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne') _) (exp_pos _)

theorem signal_l1 : Integrable signal := by
  apply even_integrable signal_neg
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (s := -5/11) (b := 1) (p := 1)
    (by norm_num) one_pos one_pos).congr_fun ?_ measurableSet_Ioi
  intro x hx
  simp [signal, abs_of_pos (show 0 < x from hx)]

theorem signal_sq_integrable : Integrable (fun t => signal t ^ 2) := by
  apply even_integrable (fun t => by rw [signal_neg])
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (s := -10/11) (b := 2) (p := 1)
    (by norm_num) one_pos (by norm_num)).congr_fun ?_ measurableSet_Ioi
  intro x hx
  have h : 0 < x := hx
  have hp := Real.rpow_mul_natCast h.le (-5/11 : ℝ) 2
  have hpow : x ^ (-10/11 : ℝ) = (x ^ (-5/11 : ℝ)) ^ 2 := by
    rw [← hp]
    norm_num
  simp only [signal, abs_of_pos h, mul_pow, Real.rpow_one, ← hpow, sq (exp _), ← exp_add]
  ring_nf

theorem signal_l2 : MemLp signal 2 volume := by
  apply (memLp_norm_rpow_iff (p := 2) (q := 2) signal_l1.aestronglyMeasurable
    (by norm_num) (by norm_num)).1
  rw [ENNReal.div_self (by norm_num) (by norm_num), memLp_one_iff_integrable]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    using signal_sq_integrable

theorem signal_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) : signal y < signal x := by
  rw [signal, signal, abs_of_pos (hx.trans hxy), abs_of_pos hx]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (Real.rpow_le_rpow_of_nonpos hx hxy.le (by norm_num))
    (exp_lt_exp.mpr (neg_lt_neg hxy)) (exp_pos _).le (Real.rpow_pos_of_pos hx _)

private theorem mono_shift {a c b : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    AntitoneOn (fun t => signal (a + t)) (Icc c b) := by
  intro x hx y _ hxy
  exact (hxy.eq_or_lt).elim (fun e => by rw [e])
    (fun h => (signal_lt (add_pos_of_nonneg_of_pos ha (hc.trans_le hx.1))
      (add_lt_add_right h a)).le)

private theorem shifted {a b d : ℝ} :
    IntervalIntegrable (fun t => signal (d+t)) volume a b := by
  simpa using (signal_l1.intervalIntegrable (a := d+a) (b := d+b)).comp_add_left d


private theorem sineInt {a b d ω : ℝ} :
    IntervalIntegrable (fun t => signal (d+t) * sin (ω*t)) volume a b :=
  shifted.mul_continuousOn ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn)

private theorem cosineInt {a b ω : ℝ} :
    IntervalIntegrable (fun t => signal t * cos (ω*t)) volume a b :=
  signal_l1.intervalIntegrable.mul_continuousOn
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)

/-- On one side, translate the left endpoint to zero.
Strict decrease prevents cancellation between the sine half-periods. -/
theorem shifted_sine_pos {d b ω : ℝ} (hd : 0 ≤ d) (hb : 0 < b) (hw : 0 < ω) :
    0 < ∫ x in (0 : ℝ)..b, signal (d+x) * sin (ω*x) := by
  let c := min b (1/ω)
  have hc : 0 < c := lt_min hb (by positivity)
  have hcb : c ≤ b := min_le_left _ _
  have cont : Continuous (fun t => sin (ω*t)) := (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hfirst : signal (d+c) * (∫ x in (0 : ℝ)..c, sin (ω*x)) <
      ∫ x in (0 : ℝ)..c, signal (d+x) * sin (ω*x) := by
    rw [← intervalIntegral.integral_const_mul, ← sub_pos,
      ← intervalIntegral.integral_sub sineInt ((cont.intervalIntegrable _ _).const_mul _)]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      (sineInt.sub ((cont.intervalIntegrable _ _).const_mul _)) _ hc
    intro t ht
    have htc : t < 1/ω := ht.2.trans_le (min_le_right _ _)
    have htn : ω*t < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hw).mp htc
    have hs := sin_pos_of_pos_of_lt_pi (mul_pos hw ht.1) (htn.trans_le (by linarith [two_le_pi]))
    exact sub_pos.mpr (mul_lt_mul_of_pos_right
      (signal_lt (add_pos_of_nonneg_of_pos hd ht.1) (add_lt_add_right ht.2 d)) hs)
  obtain ⟨u, _, hu⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn hcb
    (signal_pos (add_pos_of_nonneg_of_pos hd hb)).le (mono_shift hd hc)
    (cont.intervalIntegrable _ _)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (sineInt (b := c)) sineInt, hu]
  apply lt_of_le_of_lt _ (add_lt_add_left hfirst _)
  rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals
    (cont.intervalIntegrable _ _) (cont.intervalIntegrable _ _)]
  apply mul_nonneg (signal_pos (add_pos_of_nonneg_of_pos hd hc)).le
  rw [intervalIntegral.integral_comp_mul_left sin hw.ne', smul_eq_mul,
    integral_sin, mul_zero, cos_zero]
  exact mul_nonneg (inv_nonneg.mpr hw.le) (sub_nonneg.mpr (cos_le_one _))


/-- First-arc polynomial comparison, with ωc=7/5.
The surplus is exact and does not use numerical trigonometry. -/
theorem first_arc {c ω : ℝ} (hc : 0 < c) (hw : 0 < ω) (hwc : ω*c = 7/5) :
    signal c * (2/ω) < ∫ x in (0 : ℝ)..c, signal x * cos (ω*x) := by
  let r := (-5/11 : ℝ)
  have hi : IntervalIntegrable (fun t => t^r) volume 0 c :=
    intervalIntegral.intervalIntegrable_rpow' (by dsimp [r]; norm_num)
  have hj : IntervalIntegrable (fun t => t^(r+2)) volume 0 c :=
    intervalIntegral.intervalIntegrable_rpow' (by dsimp [r]; norm_num)
  have hij := (hi.sub (hj.div_const (c^2))).const_mul (exp (-c))
  apply lt_of_lt_of_le _ (intervalIntegral.integral_mono_on hc.le hij cosineInt
    (g := fun x => signal x * cos (ω*x)) ?_)
  · rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hi (hj.div_const _),
      intervalIntegral.integral_div, integral_rpow (Or.inl (show -1 < r by dsimp [r]; norm_num)),
      integral_rpow (Or.inl (show -1 < r+2 by dsimp [r]; norm_num)),
      Real.zero_rpow (show r+1 ≠ 0 by dsimp [r]; norm_num),
      Real.zero_rpow (show r+2+1 ≠ 0 by dsimp [r]; norm_num),
      Real.rpow_add_one hc.ne', Real.rpow_add_one hc.ne']
    have hpow := Real.rpow_add_natCast hc.ne' r 2
    simp only [Nat.cast_ofNat] at hpow
    rw [hpow]
    have hsig : signal c = c^r * exp (-c) := by simp only [signal, abs_of_pos hc, r]
    rw [hsig, show 2/ω = (10/7)*c by field_simp; linarith]
    change c ^ r * exp (-c) * (10 / 7 * c) <
      exp (-c) * ((c ^ r * c - 0) / (-5/11 + 1) -
        (c ^ r * c ^ 2 * c - 0) / (-5/11 + 2 + 1) / c ^ 2)
    have hp := Real.rpow_pos_of_pos hc r
    field_simp
    linarith [mul_pos hp (pow_pos hc 3)]
  · intro t ht
    rcases ht.1.eq_or_lt with he|hp
    · subst t
      rw [Real.zero_rpow (show r+2 ≠ 0 by dsimp [r]; norm_num)]
      simp [signal, r]
    have hpow := Real.rpow_add_natCast hp.ne' r 2
    simp only [Nat.cast_ofNat] at hpow
    have hle : 1-t^2/c^2 ≤ cos (ω*t) := by
      apply le_trans _ Real.one_sub_sq_div_two_le_cos
      rw [show ω = (7/5) / c from (eq_div_iff hc.ne').mpr hwc]
      field_simp
      nlinarith [sq_nonneg t]
    have hpos : 0 ≤ 1 - t^2/c^2 := by
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      nlinarith [ht.2]
    rw [signal, abs_of_pos hp, hpow]
    calc
      _ = t^r * exp (-c) * (1-t^2/c^2) := by ring
      _ ≤ t^r * exp (-t) * cos (ω*t) := mul_le_mul
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ht.2))
          (Real.rpow_nonneg hp.le _)) hle hpos
        (mul_nonneg (Real.rpow_nonneg hp.le _) (exp_pos _).le)


/-- Positivity of the one-sided cosine integral. -/
theorem cosine_pos {b ω : ℝ} (hb : 0 < b) (hw : 0 ≤ ω) :
    0 < ∫ x in (0 : ℝ)..b, signal x * cos (ω*x) := by
  by_cases h : ω*b ≤ 7/5
  · apply intervalIntegral.intervalIntegral_pos_of_pos_on cosineInt _ hb
    intro t ht
    apply mul_pos (signal_pos ht.1)
    have hlo : 0 ≤ ω*t := mul_nonneg hw ht.1.le
    have hhi : ω*t ≤ 7/5 := (mul_le_mul_of_nonneg_left ht.2.le hw).trans h
    apply lt_of_lt_of_le _ Real.one_sub_sq_div_two_le_cos
    nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ 7/5 + ω*t by linarith)]
  have hw' : 0 < ω := hw.lt_of_ne (fun e => h (by rw [← e]; norm_num))
  let c := (7/5)/ω
  have hc : 0 < c := by dsimp [c]; positivity
  have hwc : ω*c = 7/5 := by dsimp [c]; field_simp
  have hcb : c ≤ b := (mul_le_mul_iff_right₀ hw').mp (by rw [hwc]; linarith)
  have cont : Continuous (fun t => cos (ω*t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hm : AntitoneOn signal (Icc c b) := by
    simpa only [zero_add] using (mono_shift (a := 0) (b := b) le_rfl hc)
  obtain ⟨u, _, hu⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn hcb
    (signal_pos hb).le hm (cont.intervalIntegrable _ _)
  rw [← intervalIntegral.integral_add_adjacent_intervals (cosineInt (b := c)) cosineInt,
    hu, intervalIntegral.integral_comp_mul_left cos hw'.ne', smul_eq_mul, integral_cos]
  have hlo : -(2/ω) ≤ ω⁻¹ * (sin (ω*u)-sin (ω*c)) := by
    rw [div_eq_inv_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left
      (by linarith [neg_one_le_sin (ω*u), sin_le_one (ω*c)]) (inv_nonneg.mpr hw)
  have hh := mul_le_mul_of_nonneg_left hlo (signal_pos hc).le
  linarith [first_arc hc hw' hwc]

theorem cosine_pos_any {b : ℝ} (ω : ℝ) (hb : 0 < b) :
    0 < ∫ x in (0 : ℝ)..b, signal x * cos (ω*x) := by
  rcases le_total 0 ω with hw|hw
  · exact cosine_pos hb hw
  simpa only [neg_mul, cos_neg] using cosine_pos hb (neg_nonneg.mpr hw)


/-- The interval Fourier transform in angular frequency. -/
noncomputable def transform (a b ω : ℝ) : ℂ :=
  ∫ x in a..b, (signal x : ℂ) * Complex.exp (↑(-(ω*x)) * Complex.I)

private theorem transform_parts {a b ω : ℝ} (h : transform a b ω = 0) :
    (∫ t in a..b, signal t * cos (ω*t)) = 0 ∧
    (∫ t in a..b, signal t * sin (ω*t)) = 0 := by
  have hc : Continuous (fun x : ℝ => Complex.exp (↑(-(ω*x)) * Complex.I)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id).neg).mul continuous_const)
  have hi : IntervalIntegrable (fun x : ℝ => (signal x : ℂ) *
      Complex.exp (↑(-(ω*x)) * Complex.I)) volume a b :=
    (signal_l1.ofReal (𝕜 := ℂ)).intervalIntegrable
    (a := a) (b := b) |>.mul_continuousOn hc.continuousOn
  unfold transform at h
  constructor
  · have e := (Complex.reCLM.intervalIntegral_comp_comm hi).trans (congrArg Complex.reCLM h)
    simpa only [Complex.reCLM_apply, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      cos_neg, Complex.zero_re] using e
  · have e := (Complex.imCLM.intervalIntegral_comp_comm hi).trans (congrArg Complex.imCLM h)
    simpa only [Complex.imCLM_apply, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
      sin_neg, mul_neg, intervalIntegral.integral_neg, Complex.zero_im, neg_eq_zero] using e


private theorem side {a b ω : ℝ} (ha : 0 ≤ a) (hab : a < b) (hw : 0 ≤ ω)
    (hc : (∫ t in a..b, signal t * cos (ω*t)) = 0)
    (hs : (∫ t in a..b, signal t * sin (ω*t)) = 0) : False := by
  rcases hw.eq_or_lt with hz|hp
  · subst ω
    simp only [zero_mul, cos_zero, mul_one] at hc
    exact (intervalIntegral.intervalIntegral_pos_of_pos_on signal_l1.intervalIntegrable
      (fun _ ht => signal_pos (ha.trans_lt ht.1)) hab).ne' hc
  have hi : IntervalIntegrable (fun t => signal t * sin (ω*t)) volume a b := by
    simpa only [zero_add] using (sineInt (d := 0) (ω := ω) (a := a) (b := b))
  have hz : (∫ t in a..b, signal t * sin (ω*t-ω*a)) = 0 := by
    calc
      _ = ∫ t in a..b, ((signal t * sin (ω*t)) * cos (ω*a) -
          (signal t * cos (ω*t)) * sin (ω*a)) := by
        apply intervalIntegral.integral_congr
        intro t _
        simp only [Real.sin_sub]
        ring
      _ = 0 := by
        rw [intervalIntegral.integral_sub (hi.mul_const _) (cosineInt.mul_const _),
          intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, hs, hc]
        ring
  have h := intervalIntegral.integral_comp_add_left
    (a := 0) (b := b-a) (fun t => signal t * sin (ω*t-ω*a)) a
  simp only [add_zero, add_sub_cancel, mul_add, add_sub_cancel_left] at h
  exact (shifted_sine_pos ha (sub_pos.mpr hab) hp).ne' (h.trans hz)

private theorem right_side {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (ω : ℝ) :
    transform a b ω ≠ 0 := by
  intro h
  obtain ⟨hc,hs⟩ := transform_parts h
  rcases le_total 0 ω with hw|hw
  · exact side ha hab hw hc hs
  apply side ha hab (neg_nonneg.mpr hw)
  · simpa only [neg_mul, cos_neg] using hc
  · simpa only [neg_mul, sin_neg, mul_neg, intervalIntegral.integral_neg, neg_eq_zero] using hs

/-- Theorem 1, all endpoints and all real angular frequencies simultaneously. -/
theorem transform_ne_zero {a b : ℝ} (hab : a < b) (ω : ℝ) :
    transform a b ω ≠ 0 := by
  rcases le_or_gt 0 a with ha|ha
  · exact right_side ha hab ω
  rcases le_or_gt b 0 with hb|hb
  · have e : transform a b ω = transform (-b) (-a) (-ω) := by
      unfold transform
      have h := intervalIntegral.integral_comp_neg (a := -b) (b := -a)
        (fun x => (signal x : ℂ) * Complex.exp (↑(-(ω*x)) * Complex.I))
      simpa only [neg_neg, signal_neg, mul_neg, neg_mul] using h.symm
    rw [e]
    exact right_side (neg_nonneg.mpr hb) (neg_lt_neg hab) _
  intro h
  have hc := (transform_parts h).1
  have hs : (∫ t in a..0, signal t * cos (ω*t)) =
      ∫ t in (0 : ℝ)..-a, signal t * cos (ω*t) := by
    simpa only [neg_zero, neg_neg, signal_neg, mul_neg, cos_neg] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := -a)
        (fun t => signal t * cos (ω*t))).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cosineInt (b := 0)) cosineInt, hs] at hc
  exact (add_pos (cosine_pos_any ω (neg_pos.mpr ha)) (cosine_pos_any ω hb)).ne' hc

/-- In GJM's integral convention with J = [a,b], g = 1_J, the two
finite-interval expressions for V_g f and W(f,g) are nonzero everywhere. -/
theorem rectangular_window {a b : ℝ} (hab : a < b) (x ξ : ℝ) :
    transform (x+a) (x+b) (2*π*ξ) ≠ 0 ∧
    (2 : ℂ) * Complex.exp (↑(4*π*x*ξ) * Complex.I) *
      transform (2*x-b) (2*x-a) (4*π*ξ) ≠ 0 := by
  exact ⟨transform_ne_zero (by linarith) _, mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)) (transform_ne_zero (by linarith) _)⟩


/-- A rectangular window, with both endpoints included. -/
noncomputable def window (a b : ℝ) : ℝ → ℝ := (Icc a b).indicator (fun _ => (1 : ℝ))

theorem window_l2 (a b : ℝ) : MemLp (window a b) 2 volume :=
  memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet 1
    (Or.inr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))

/-- Real inputs, Fourier convention with cycles per unit time. -/
noncomputable def stft (f g : ℝ → ℝ) (x ξ : ℝ) : ℂ :=
  ∫ s : ℝ, (f s : ℂ) * ↑(g (s-x)) * Complex.exp (↑(-(2*π*ξ*s)) * Complex.I)

/-- The cross-Wigner integral for real inputs. -/
noncomputable def wigner (f g : ℝ → ℝ) (x ξ : ℝ) : ℂ :=
  ∫ s : ℝ, (f (x+s/2) : ℂ) * ↑(g (x-s/2)) * Complex.exp (↑(-(2*π*ξ*s)) * Complex.I)

private theorem indicator_reduce {a b l r : ℝ} {u : ℝ → ℝ} (hlr : l ≤ r)
    (hu : ∀ t, u t ∈ Icc a b ↔ t ∈ Icc l r) (f g : ℝ → ℂ) :
    (∫ t : ℝ, f t * ↑(window a b (u t)) * g t) = ∫ t in l..r, f t * g t := by
  rw [intervalIntegral.integral_of_le hlr, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Icc l r
  · rw [window, indicator_of_mem ((hu t).mpr ht), indicator_of_mem ht]
    simp
  · rw [window, indicator_of_notMem (mt (hu t).mp ht), indicator_of_notMem ht]
    simp

theorem stft_formula {a b : ℝ} (hab : a < b) (x ξ : ℝ) :
    stft signal (window a b) x ξ = transform (x+a) (x+b) (2*π*ξ) := by
  unfold stft transform
  apply indicator_reduce (by linarith)
  intro t
  exact ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩

theorem wigner_formula {a b : ℝ} (hab : a < b) (x ξ : ℝ) :
    wigner signal (window a b) x ξ =
      (2 : ℂ) * Complex.exp (↑(4*π*x*ξ) * Complex.I) * transform (2*x-b) (2*x-a) (4*π*ξ) := by
  let F := fun t : ℝ => (signal t : ℂ) * Complex.exp (↑(-(4*π*ξ*t)) * Complex.I)
  let c := Complex.exp (↑(4*π*x*ξ) * Complex.I)
  have hu : ∀ t : ℝ, x-t/2 ∈ Icc a b ↔ t ∈ Icc (2*(x-b)) (2*(x-a)) := by
    intro t
    exact ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  unfold wigner
  rw [indicator_reduce (by linarith) hu]
  calc
    _ = ∫ t in (2*(x-b))..(2*(x-a)), c * F (x+t/2) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [c,F]
      rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]
      congr 2
      push_cast
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_div (fun t => F (x+t)) (by norm_num : (2 : ℝ) ≠ 0),
        intervalIntegral.integral_comp_add_left F x, Complex.real_smul, Complex.ofReal_ofNat,
        show x + 2*(x-b)/2 = 2*x-b by ring, show x + 2*(x-a)/2 = 2*x-a by ring]
      change c * (2 * transform (2*x-b) (2*x-a) (4*π*ξ)) = 2*c*_
      ring

/-- A single positive L² example suffices for all nontrivial closed intervals. -/
theorem interval_counterexample (a b : ℝ) (hab : a < b) :
    MemLp signal 2 volume ∧ MemLp (window a b) 2 volume ∧
      ∀ x ξ : ℝ, stft signal (window a b) x ξ ≠ 0 ∧
        wigner signal (window a b) x ξ ≠ 0 := by
  refine ⟨signal_l2, window_l2 a b, fun x ξ => ?_⟩
  rw [stft_formula hab, wigner_formula hab]
  exact rectangular_window hab x ξ

#print axioms signal_l2
#print axioms shifted_sine_pos
#print axioms first_arc
#print axioms cosine_pos_any
#print axioms transform_ne_zero
#print axioms rectangular_window

#print axioms interval_counterexample
end IntervalWindows

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Real zeros of rotated wavefunctions: the finite polynomial argument

For continuous real outcome x and complex rotation z the reversed Hermite
polynomial G has a disk zero at a root of the top Hermite polynomial, but
is disk-zero-free at a large outcome. We prove that it has a circle zero.
The main lemma uses the maximum modulus principle on the reciprocal and
the intermediate value theorem, not a hypothesis about winding.

To prove domination and degree drop within Lean, compactify the positive
position ray by x = (1 - t)/t. At t = 0 only the top term survives, and
the first positive zero of the homogenized polynomial occurs successively
earlier with increasing degree. The main theorem real_quadrature_zero
is unconditional for finite complex expansions of exact positive degree
of the monic family H_n = 2^(-n) H_n^phys. No assumption on root separation
or simplicity is used. The physical basis identification and extension to
arbitrary finite energy by the Bargmann limit remain in the paper.
-/

noncomputable section
open Set Metric Topology

namespace RotationZeros

def floorNorm (K : Set ℂ) (f : ℂ → ℂ) := sInf ((fun z => ‖f z‖) '' K)

lemma attained {K : Set ℂ} (hK : IsCompact K) (ne : K.Nonempty)
    {f : ℂ → ℂ} (hf : Continuous f) :
    ∃ w ∈ K, ‖f w‖ = floorNorm K f :=
  (hK.image hf.norm).sInf_mem (ne.image _)

lemma floor_le {K : Set ℂ} (hK : IsCompact K)
    {f : ℂ → ℂ} (hf : Continuous f) {w : ℂ} (hw : w ∈ K) :
    floorNorm K f ≤ ‖f w‖ :=
  csInf_le (hK.bddBelow_image hf.norm.continuousOn) (mem_image_of_mem _ hw)

lemma reciprocal_bound {f : ℂ → ℂ} (hd : Differentiable ℂ f)
    (hn : ∀ z ∈ closedBall (0 : ℂ) 1, f z ≠ 0) :
    floorNorm (sphere 0 1) f ≤ floorNorm (closedBall 0 1) f := by
  have h : DiffContOnCl ℂ f⁻¹ (ball 0 1) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball 0 one_ne_zero]
    exact hd.differentiableOn.inv hn
  obtain ⟨z,hz,hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    isBounded_ball (nonempty_ball.mpr zero_lt_one) h
  rw [frontier_ball 0 one_ne_zero] at hz
  rw [closure_ball 0 one_ne_zero] at hm
  obtain ⟨w,hw,he⟩ := attained (isCompact_closedBall 0 1)
    (nonempty_closedBall.mpr zero_le_one) hd.continuous
  have hb : ‖(f w)⁻¹‖ ≤ ‖(f z)⁻¹‖ := hm hw
  rw [norm_inv,norm_inv, inv_le_inv₀ (norm_pos_iff.mpr (hn w hw))
    (norm_pos_iff.mpr (hn z (sphere_subset_closedBall hz)))] at hb
  rw [← he]
  exact (floor_le (isCompact_sphere 0 1) hd.continuous hz).trans hb

theorem crossing {G : ℝ → ℂ → ℂ} (hc : Continuous (Function.uncurry G))
    (hd : ∀ x, Differentiable ℂ (G x)) (a b : ℝ)
    (h0 : G a 0 = 0) (h1 : ∀ z ∈ closedBall (0 : ℂ) 1, G b z ≠ 0) :
    ∃ x z, ‖z‖ = 1 ∧ G x z = 0 := by
  by_contra! h
  let D : ℝ → ℝ := fun x => floorNorm (closedBall 0 1) (G x)
  let S : ℝ → ℝ := fun x => floorNorm (sphere 0 1) (G x)
  have hf : Continuous (Function.uncurry (fun x z => ‖G x z‖)) := hc.norm
  have dc : Continuous D := (isCompact_closedBall 0 1).continuous_sInf
    (f := fun x z => ‖G x z‖) hf
  have sc : Continuous S := (isCompact_sphere 0 1).continuous_sInf
    (f := fun x z => ‖G x z‖) hf
  have hS (x : ℝ) : 0 < S x := by
    obtain ⟨w,hw,he⟩ := attained (isCompact_sphere (0 : ℂ) 1)
      ⟨1,mem_sphere_zero_iff_norm.mpr norm_one⟩ (hd x).continuous
    exact (norm_pos_iff.mpr (h x w (mem_sphere_zero_iff_norm.mp hw))).trans_eq he
  have ha : D a ≤ 0 := by
    simpa only [h0,norm_zero] using floor_le (isCompact_closedBall (0 : ℂ) 1)
      (hd a).continuous (mem_closedBall_self zero_le_one)
  have hb : S b ≤ D b := reciprocal_bound (hd b) h1
  have ht : Continuous fun x => D x + D x - S x := (dc.add dc).sub sc
  obtain ⟨t,he⟩ := intermediate_value_univ a b ht
    (show (0 : ℝ) ∈ Icc (D a + D a - S a) (D b + D b - S b) from
      ⟨by linarith [hS a], by linarith [hS b]⟩)
  have ht0 : ∀ z ∈ closedBall (0 : ℂ) 1, G t z ≠ 0 := by
    intro z hz hz0
    have hle : D t ≤ ‖G t z‖ := floor_le (isCompact_closedBall 0 1) (hd t).continuous hz
    rw [hz0,norm_zero] at hle
    linarith [hS t]
  have hle : S t ≤ D t := reciprocal_bound (hd t) ht0
  linarith [hS t]

/-- Existence of a real outcome x and a unit complex phase z with vanishing
finite Hermite-type expansion. The coefficient hypotheses isolate the
real-variable facts: continuity, one zero of the top coefficient, and
domination of the lower coefficients at a second outcome. -/
theorem polynomial_zero (r : ℕ) (A : ℕ → ℝ → ℂ)
    (hA : ∀ j, Continuous (A j)) (a b : ℝ)
    (ha : A r a = 0)
    (hb : (∑ j ∈ Finset.range r, ‖A j b‖) < ‖A r b‖) :
    ∃ x z, ‖z‖ = 1 ∧ (∑ j ∈ Finset.range (r+1), A j x * z^j) = 0 := by
  let G : ℝ → ℂ → ℂ := fun x z => ∑ j ∈ Finset.range (r+1), A j x * z^(r-j)
  have hc : Continuous (Function.uncurry G) := by
    change Continuous fun p : ℝ × ℂ => ∑ j ∈ Finset.range (r+1), A j p.1 * p.2^(r-j)
    exact continuous_finsetSum _ (fun j _ =>
      ((hA j).comp continuous_fst).mul (continuous_snd.pow _))
  have hd (x : ℝ) : Differentiable ℂ (G x) := by
    apply Differentiable.fun_sum
    intro j hj
    exact (differentiable_const _).mul (differentiable_id.pow _)
  have h0 : G a 0 = 0 := by
    unfold G
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hjr : j = r
    · simp [hjr,ha]
    · have hn := Nat.sub_ne_zero_of_lt ((Nat.le_of_lt_succ
        (Finset.mem_range.mp hj)).lt_of_ne hjr)
      simp [zero_pow hn]
  have h1 : ∀ z ∈ closedBall (0 : ℂ) 1, G b z ≠ 0 := by
    intro z hz h
    have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    unfold G at h
    rw [Finset.sum_range_succ,Nat.sub_self,pow_zero,mul_one] at h
    have hh := eq_neg_of_add_eq_zero_left h
    have hl := norm_sum_le (Finset.range r) (fun j => A j b * z^(r-j))
    rw [hh,norm_neg] at hl
    refine hb.not_ge (hl.trans (Finset.sum_le_sum ?_))
    intro j hj
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz')
  obtain ⟨x,z,hz,h⟩ := crossing hc hd a b h0 h1
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero)
  refine ⟨x, z⁻¹, by simp [hz], ?_⟩
  apply (mul_eq_zero.mp (show z^r * (∑ j ∈ Finset.range (r+1),
      A j x * z⁻¹^j) = 0 from ?_)).resolve_left (pow_ne_zero _ hn)
  rw [Finset.mul_sum, ← h]
  apply Finset.sum_congr rfl
  intro j hj
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [mul_left_comm, inv_pow, ← pow_sub₀ _ hn hle]

/-- Homogenized monic (physicists') Hermite polynomials. -/
def Herm : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, u, _ => u
  | n+2, u, v => u * Herm (n+1) u v - ((n:ℝ)+1)/2 * v^2 * Herm n u v

def H (n : ℕ) (x : ℝ) := Herm n x 1

def K (n : ℕ) (t : ℝ) := Herm n (1-t) t

lemma K_rec (n : ℕ) (t : ℝ) :
    K (n+2) t = (1-t) * K (n+1) t - ((n:ℝ)+1)/2 * t^2 * K n t := by
  simp only [K,Herm]

lemma K_zero : ∀ n : ℕ, K n 0 = 1
  | 0 => by simp [K,Herm]
  | 1 => by simp [K,Herm]
  | n+2 => by simp [K_rec,K_zero (n+1)]

lemma K_cont : ∀ n, Continuous (K n)
  | 0 => by change Continuous (fun _ : ℝ => (1 : ℝ)); exact continuous_const
  | 1 => by change Continuous (fun t : ℝ => 1-t); exact continuous_const.sub continuous_id
  | n+2 => by
    have h : K (n+2) = fun t =>
        (1-t) * K (n+1) t - ((n:ℝ)+1)/2 * t^2 * K n t := funext (K_rec n)
    rw [h]
    exact ((continuous_const.sub continuous_id).mul (K_cont (n+1))).sub
       ((continuous_const.mul (continuous_id.pow _)).mul (K_cont n))

lemma K_scale (t : ℝ) (ht : t ≠ 0) : ∀ n, K n t = t^n * H n ((1-t)/t)
  | 0 => by simp [K,H,Herm]
  | 1 => by simp only [K,H,Herm,pow_one]; exact (mul_div_cancel₀ _ ht).symm
  | n+2 => by
    rw [K_rec,K_scale t ht (n+1),K_scale t ht n]
    have h : ∀ x, H (n+2) x = x * H (n+1) x - ((n:ℝ)+1)/2 * H n x := by
      intro x
      simp only [H,Herm,one_pow,mul_one]
    rw [h,pow_succ t (n+1),mul_sub,← mul_assoc, mul_assoc (t^(n+1)) t,
      ← mul_assoc t ((1-t)/t),mul_div_cancel₀ _ ht,pow_succ]
    ring

/-- The first zero on the segment from infinity to zero appears earlier
for each successive degree. -/
lemma K_first (n : ℕ) :
    ∃ a : ℝ, 0 < a ∧ K (n+1) a = 0 ∧ 0 < K n a ∧
      ∀ t ∈ Ico (0 : ℝ) a, 0 < K (n+1) t := by
  induction n with
  | zero =>
    refine ⟨1,zero_lt_one,by simp [K,Herm],by simp [K,Herm],?_⟩
    intro t ht
    exact sub_pos.mpr ht.2
  | succ n ih =>
    obtain ⟨b,hb,hz,hp,hbpos⟩ := ih
    have hlt : K (n+2) b < 0 := by
      rw [K_rec,hz,mul_zero,zero_sub]
      exact neg_neg_of_pos (by positivity)
    have hc := K_cont (n+2)
    have hpos : 0 < K (n+2) 0 := by rw [K_zero]; exact zero_lt_one
    obtain ⟨t,ht,hte⟩ := intermediate_value_Icc' hb.le hc.continuousOn
      (show (0:ℝ) ∈ Icc (K (n+2) b) (K (n+2) 0) from ⟨hlt.le,hpos.le⟩)
    let S := Icc 0 b ∩ {x | K (n+2) x = 0}
    have hk : IsCompact S := isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
    obtain ⟨a,⟨hat,ha0⟩,hmin⟩ :=
      hk.exists_isMinOn ⟨t,ht,hte⟩ (continuous_id.continuousOn)
    change K (n+2) a = 0 at ha0
    have ha : 0 < a := hat.1.lt_of_ne (by intro e; rw [← e] at ha0; exact hpos.ne' ha0)
    have hab : a < b := hat.2.lt_of_ne (by intro e; rw [e] at ha0; exact hlt.ne ha0)
    refine ⟨a,ha,ha0,hbpos a ⟨ha.le,hab⟩,?_⟩
    intro u hu
    by_contra! hn
    obtain ⟨v,hv,he⟩ := intermediate_value_Icc' hu.1 hc.continuousOn
      (show (0:ℝ) ∈ Icc (K (n+2) u) (K (n+2) 0) from ⟨hn,hpos.le⟩)
    have hav : a ≤ v := hmin (show v ∈ S from
      ⟨⟨hv.1,hv.2.trans (hu.2.trans hab).le⟩,he⟩)
    exact (hv.2.trans_lt hu.2).not_ge hav

/-- Every nonconstant finite Hermite expansion has a real zero for some
unit phase. The coefficients absorb all Hermite normalization factors. -/
theorem hermite_zero (n : ℕ) (c : ℕ → ℂ) (h : c (n+1) ≠ 0) :
    ∃ x : ℝ, ∃ z : ℂ, ‖z‖ = 1 ∧
      (∑ j ∈ Finset.range (n+2), c j * H j x * z^j) = 0 := by
  let A : ℕ → ℝ → ℂ := fun j t => c j * (t:ℂ)^(n+1-j) * (K j t:ℂ)
  have hc (j : ℕ) : Continuous (A j) :=
    (continuous_const.mul (Complex.continuous_ofReal.pow _)).mul
      (Complex.continuous_ofReal.comp (K_cont j))
  obtain ⟨a,_,he,_⟩ := K_first n
  have ha : A (n+1) a = 0 := by simp [A,he]
  have h0 (j : ℕ) (hj : j ∈ Finset.range (n+1)) : A j 0 = 0 := by
    simp [A,zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hj))]
  have hb : (∑ j ∈ Finset.range (n+1), ‖A j 0‖) < ‖A (n+1) 0‖ := by
    rw [Finset.sum_eq_zero (fun j hj => by rw [h0 j hj,norm_zero])]
    simp [A,K_zero,h]
  obtain ⟨t,z,hz,ht⟩ := polynomial_zero (n+1) A hc a 0 ha hb
  have hzn : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero)
  have htn : t ≠ 0 := by
    intro e
    rw [e,Finset.sum_range_succ,Finset.sum_eq_zero (fun j hj => by
      rw [h0 j hj,zero_mul])] at ht
    simp [A,K_zero,h,hzn] at ht
  refine ⟨(1-t)/t,z,hz,?_⟩
  have hmul : (t:ℂ)^(n+1) * (∑ j ∈ Finset.range (n+2),
      c j * H j ((1-t)/t) * z^j) = 0 := by
    rw [Finset.mul_sum,← ht]
    apply Finset.sum_congr rfl
    intro j hj
    have hv := Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    change (t:ℂ)^(n+1) * (c j * ↑(H j ((1 - t) / t)) * z^j) =
      c j * (t:ℂ)^(n+1-j) * ↑(K j t) * z^j
    rw [K_scale t htn,Complex.ofReal_mul,Complex.ofReal_pow]
    conv => lhs; lhs; rw [← hv,pow_add]
    ring
  exact (mul_eq_zero.mp hmul).resolve_left
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr htn))

/-- Real-angle version in the physical rotation convention. -/
theorem real_quadrature_zero (n : ℕ) (c : ℕ → ℂ) (h : c (n+1) ≠ 0) :
    ∃ x θ : ℝ, (∑ j ∈ Finset.range (n+2),
      c j * H j x * Complex.exp ((j:ℂ) * (-(θ:ℂ) * Complex.I))) = 0 := by
  obtain ⟨x,z,hz,he⟩ := hermite_zero n c h
  have hphase := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one,one_mul] at hphase
  refine ⟨x,-z.arg,?_⟩
  simpa only [Complex.ofReal_neg,neg_neg,Complex.exp_nat_mul,hphase] using he

end RotationZeros
#print axioms RotationZeros.reciprocal_bound
#print axioms RotationZeros.crossing
#print axioms RotationZeros.polynomial_zero
#print axioms RotationZeros.K_first
#print axioms RotationZeros.hermite_zero
#print axioms RotationZeros.real_quadrature_zero

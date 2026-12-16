import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Set Metric Topology Complex
open scoped ComplexConjugate

/-!
The odd-degree obstruction for `SynchronousZeros.tex` reduces to a square.
For two continuous complex fields p,q, the bottom edge has p=q, the
two vertical edges are exchanged, and the top edge obeys Re(p conj q)<0.
One of p,q must vanish. The proof here uses a finite chain of explicit
half-angles and the real intermediate value theorem, not a logarithm
or winding-number axiom.
-/

noncomputable section
namespace SynchronousZeros
abbrev interval := Set.Icc (0:ℝ) 1

lemma halfstep (z : ℂ) :
    (z + (‖z‖ : ℂ))^2 = ((2 * (z.re + ‖z‖) : ℝ) : ℂ) * z := by
  apply Complex.ext
  · have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    simp only [pow_two, Complex.mul_re,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im]
    nlinarith
  · simp only [pow_two, Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring

lemma acute {u v : ℂ} (h : dist v u < ‖u‖) : 0 < (v * conj u).re := by
  rw [dist_eq_norm] at h
  have hpos : 0 < ‖u‖ := lt_of_le_of_lt (norm_nonneg _) h
  have hb := lt_of_le_of_lt (Complex.re_le_norm ((u-v)*conj u))
    (show ‖(u-v)*conj u‖ < ‖u‖^2 by
      rw [norm_mul, Complex.norm_conj, norm_sub_rev, pow_two]
      exact mul_lt_mul_of_pos_right h hpos)
  rw [sub_mul, Complex.sub_re, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq] at hb
  linarith

lemma product_step {u v y : ℂ} {a : ℝ} (ha : 0 < a)
    (hy : y^2 = (a:ℂ)*u) (h : dist v u < ‖u‖) :
    ∃ b : ℝ, 0 < b ∧ (y * (v * conj u + (‖v * conj u‖:ℂ)))^2 = (b:ℂ)*v := by
  have hh := acute h
  have hh' : 0 < Complex.normSq u := Complex.normSq_pos.mpr
    (norm_pos_iff.mp (lt_of_le_of_lt dist_nonneg h))
  let c := 2 * ((v * conj u).re + ‖v * conj u‖)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨a*c*Complex.normSq u, by positivity, ?_⟩
  rw [mul_pow,hy,halfstep,Complex.ofReal_mul (a*c) (Complex.normSq u),
    Complex.ofReal_mul a c,←Complex.mul_conj]
  change (a:ℂ)*u*((c:ℂ)*(v*conj u)) = (a:ℂ)*(c:ℂ)*(u*conj u)*v
  ring

theorem conjugate_square (F : ℝ × ℝ → ℂ) (hc : Continuous F)
    (base : ∀ t ∈ interval, F (t,0) = ((F (t,0)).re : ℂ) ∧
      0 < (F (t,0)).re)
    (anti : ∀ s ∈ interval, F (1,s) = conj (F (0,s)))
    (top : ∀ t ∈ interval, (F (t,1)).re < 0) :
    ∃ z ∈ interval ×ˢ interval, F z = 0 := by
  by_contra h
  have h0 : ∀ z ∈ interval ×ˢ interval, F z ≠ 0 :=
    fun z hz hF => h ⟨z,hz,hF⟩
  have hI : IsCompact interval := isCompact_Icc
  have hi : (0:ℝ) ∈ interval := ⟨le_rfl,zero_le_one⟩
  have hh := hI.prod hI
  obtain ⟨w,hw,hm⟩ := hh.exists_isMinOn ⟨(0,0),hi,hi⟩ hc.norm.continuousOn
  have hwpos := norm_pos_iff.mpr (h0 w hw)
  obtain ⟨d,hd,hcont⟩ := Metric.uniformContinuousOn_iff.mp
    (hh.uniformContinuousOn_of_continuous hc.continuousOn) _ hwpos
  obtain ⟨n,hn⟩ := exists_nat_gt (1/d)
  have hnpos : 0 < (n:ℝ) := lt_trans (by positivity : (0:ℝ)<1/d) hn
  let s : ℕ → ℝ := fun i => (i:ℝ)/n
  have si {i : ℕ} (hi : i ≤ n) : s i ∈ interval :=
    ⟨div_nonneg (Nat.cast_nonneg _) hnpos.le, (div_le_iff₀ hnpos).2
      (by rw [one_mul];exact Nat.cast_le.mpr hi)⟩
  have step {i : ℕ} (hi : i+1 ≤ n) {t : ℝ} (ht : t ∈ interval) :
      dist (F (t,s (i+1))) (F (t,s i)) < ‖F (t,s i)‖ := by
    apply lt_of_lt_of_le _ (hm (show (t,s i) ∈ interval ×ˢ interval from
      ⟨ht, si (Nat.le_of_succ_le hi)⟩))
    apply hcont _ ⟨ht,si hi⟩ _ ⟨ht,si (Nat.le_of_succ_le hi)⟩
    rw [Prod.dist_eq]
    simp only [dist_self,Real.dist_eq,s,Nat.cast_add,Nat.cast_one]
    have hj : ((i:ℝ)+1)/(n:ℝ) - (i:ℝ)/n = 1/n := by ring
    rw [hj, abs_of_pos (by positivity : (0:ℝ) < 1/n)]
    apply max_lt hd
    rw [div_lt_iff₀ hnpos,mul_comm]
    exact (div_lt_iff₀ hd).mp hn
  have aux (i : ℕ) (hle : i ≤ n) :
      ∃ q : ℝ → ℂ, Continuous q ∧ q 1 = conj (q 0) ∧
        ∀ t ∈ interval, ∃ b : ℝ, 0 < b ∧ (q t)^2=(b:ℂ)*F (t,s i) := by
    induction i with
    | zero =>
      refine ⟨fun _ => 1,continuous_const,by simp,?_⟩
      intro t ht
      obtain ⟨hr,hp⟩ := base t ht
      refine ⟨((F (t,0)).re)⁻¹,inv_pos.mpr hp,?_⟩
      have hs : s 0 = 0 := by simp [s]
      rw [hs,Complex.ofReal_inv,←hr,one_pow,inv_mul_cancel₀ (h0 _ ⟨ht,hi⟩)]
    | succ i ih =>
      obtain ⟨q,hq,hend,harg⟩ := ih (Nat.le_of_succ_le hle)
      let z : ℝ → ℂ := fun t => F (t,s (i+1))*conj (F (t,s i))
      have hz : Continuous z := (hc.comp (continuous_id.prodMk continuous_const)).mul
        (Complex.continuous_conj.comp (hc.comp
         (continuous_id.prodMk continuous_const)))
      have he : z 1 = conj (z 0) := by
        unfold z
        rw [anti _ (si hle),anti _ (si (Nat.le_of_succ_le hle)),map_mul]
      refine ⟨fun t => q t*(z t+(‖z t‖:ℂ)),
        hq.mul (hz.add (Complex.continuous_ofReal.comp hz.norm)),?_,?_⟩
      · simp only [hend,he,map_mul,map_add,Complex.conj_ofReal,Complex.norm_conj]
      · intro t ht
        obtain ⟨b,hb,ha⟩ := harg t ht
        exact product_step hb ha (step hle ht)
  obtain ⟨q,hq,hend,harg⟩ := aux n le_rfl
  have hiq : Continuous (fun t => (q t).im) := Complex.continuous_im.comp hq
  have hsq : (q 1).im = -(q 0).im := by rw [hend,Complex.conj_im]
  have hz : (0:ℝ) ∈ (fun t => (q t).im) '' interval := by
    rcases le_total (q 0).im 0 with hl|hl
    · exact intermediate_value_Icc zero_le_one hiq.continuousOn ⟨hl,by simpa [hsq]⟩
    · exact intermediate_value_Icc' zero_le_one hiq.continuousOn ⟨by simpa [hsq],hl⟩
  obtain ⟨t,ht,hz⟩ := hz
  obtain ⟨b,hb,ha⟩ := harg t ht
  have sn : s n = 1 := div_self hnpos.ne'
  rw [sn] at ha
  have ht' := congrArg Complex.re ha
  change (q t).im = 0 at hz
  rw [pow_two,Complex.mul_re,hz,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im] at ht'
  nlinarith [mul_neg_of_pos_of_neg hb (top t ht)]

/-- The two fields can be the values on opposite radii, transported first in
time and then back along a path of real rotations. This is a topological
result for arbitrary continuous fields, with no polynomial approximation
or root-counting assumption. -/
theorem opposing_rays (p q : ℝ × ℝ → ℂ) (hp : Continuous p) (hq : Continuous q)
    (base : ∀ t ∈ interval, p (t,0) = q (t,0))
    (swap : ∀ s ∈ interval, p (1,s) = q (0,s) ∧ q (1,s) = p (0,s))
    (top : ∀ t ∈ interval, (p (t,1) * conj (q (t,1))).re < 0) :
    ∃ z ∈ interval ×ˢ interval, p z = 0 ∨ q z = 0 := by
  by_contra hn
  have h : ∀ t ∈ interval, q (t,0) ≠ 0 := fun t ht h0 =>
    hn ⟨(t,0),⟨ht,⟨le_rfl,zero_le_one⟩⟩,Or.inr h0⟩
  let F : ℝ × ℝ → ℂ := fun z => p z * conj (q z)
  have hc : Continuous F := hp.mul (Complex.continuous_conj.comp hq)
  have hb : ∀ t ∈ interval, F (t,0) = ((F (t,0)).re : ℂ) ∧
      0 < (F (t,0)).re := by
    intro t ht
    unfold F
    rw [base t ht,Complex.mul_conj,Complex.ofReal_re]
    exact ⟨rfl,Complex.normSq_pos.mpr (h t ht)⟩
  have hs : ∀ s ∈ interval, F (1,s) = conj (F (0,s)) := by
    intro s hₛ
    unfold F
    rw [(swap s hₛ).1,(swap s hₛ).2,map_mul,Complex.conj_conj,mul_comm]
  obtain ⟨z,hz,hF⟩ := conjugate_square F hc hb hs top
  apply hn
  refine ⟨z,hz,?_⟩
  unfold F at hF
  simpa using (mul_eq_zero.mp hF)

#print axioms halfstep
#print axioms acute
#print axioms product_step
#print axioms conjugate_square
#print axioms opposing_rays

end SynchronousZeros

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

/-!
# A row estimate for the grounded contact exchange argument

All variables are real. The finite row theorem starts at the two
row inequalities furnished by the exchange argument and deduces
the square-root penalty bound. No graph-theoretic conclusion is
asserted by this file alone.
-/

namespace ContactExchange

/-- Bound one coordinate in a row. -/
theorem scalar_coordinate {v u w s : ℝ}
    (hv : 0 < v) (hw : 0 ≤ w) (hu : w ≤ u)
    (hv2 : v^2 + u^2 = 1) (hs : 0 ≤ s)
    (quad : v^2*s^2 + 2*w^2*s ≤ w^2) :
    v*s ≤ w - 2*w^2 / (1+u+v) := by
  let a := Real.sqrt (v^2+w^2)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a^2 = v^2+w^2 := Real.sq_sqrt (by positivity)
  have haw : w ≤ a := (sq_le_sq₀ hw ha).mp (by nlinarith)
  have hau : a ≤ 1 := (sq_le_sq₀ ha (by norm_num)).mp (by nlinarith)
  have hsub : s ≤ 1 := by
    by_contra! H
    have hpos : 0 < v^2*s^2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left H.le (sq_nonneg w)]
  have hsquare : (a*s)^2 ≤ (w*(1-s))^2 := by
    rw [mul_pow, ha2]
    nlinarith
  have hc : a*s ≤ w*(1-s) :=
    (sq_le_sq₀ (mul_nonneg ha hs) (mul_nonneg hw (by linarith))).mp hsquare
  have hd := mul_le_mul_of_nonneg_left
    (show s*(a+w) ≤ w by nlinarith) (show 0 ≤ v+a-w by linarith)
  have eqn : s*a^2 = s*(v^2+w^2) := congrArg (fun z => s*z) ha2
  have prod : 2*w^2 ≤ (w-v*s)*(a+w+v) := by nlinarith only [hd,eqn]
  have hwvs : 0 ≤ w-v*s := by
    by_contra! hneg
    have hneg' := mul_neg_of_neg_of_pos hneg (show 0 < a+w+v by linarith)
    nlinarith
  rw [le_sub_comm, div_le_iff₀ (show 0 < 1+u+v by linarith)]
  exact le_trans prod (mul_le_mul_of_nonneg_left (by linarith) hwvs)

/-- The constant 1/3 follows from (1+u+v)^2 ≤ 6. -/
theorem scalar_penalty {v u t : ℝ}
    (hv : 0 < v) (hu : 0 ≤ u) (ht : u^2 = t) (hd : v^2 = 1-t) :
    v*t/3 ≤ v - 1 + 2*t/(1+u+v) := by
  let D := 1+u+v
  have hD : 0 < D := by unfold D; linarith
  have ht0 : 0 ≤ t := by nlinarith
  have ht1 : 0 ≤ v*t := mul_nonneg hv.le ht0
  have hh : D^2 ≤ 6 := by
    unfold D
    nlinarith [sq_nonneg (1-u),sq_nonneg (1-v),sq_nonneg (u-v)]
  have e1 : D^2 = 2*(1+u)*(1+v) := by unfold D; nlinarith
  have e2 : (v-1)*D^2 + 2*t*D = 2*v*t := by
    rw [e1]
    unfold D
    nlinarith only [hd,congrArg (fun z => u*z) hd]
  change v*t/3 ≤ v-1+2*t/D
  apply (mul_le_mul_iff_left₀ (show 0 < D^2 by positivity)).mp
  have he : 2*t/D*D^2 = 2*t*D := by field_simp
  rw [add_mul, he]
  nlinarith only [e2, mul_le_mul_of_nonneg_left hh ht1]

/-- The finite-set row estimate (A), with B represented by its actual sum.
Here t is the row's weighted current and d its strictly positive complement.
The s lower bound and coordinate quadratic are the hypotheses derived from
contact exchanges. The proof allows arbitrary finite index sets. -/
theorem row_bound {ι : Type*} (Y : Finset ι) (π b s : ι → ℝ)
    {d t e q ε : ℝ}
    (hp : ∀ i, 0 ≤ π i) (hb : ∀ i, 0 ≤ b i)
    (hs : ∀ i ∈ Y, 0 ≤ s i)
    (mass : ∑ i ∈ Y, π i ≤ 1)
    (current : ∑ i ∈ Y, π i * b i = t)
    (hd : d = 1-t) (hdpos : 0 < d)
    (lower : 1 - ε/e - Real.sqrt (q/e) ≤ ∑ i ∈ Y, s i)
    (quad : ∀ i ∈ Y, d*(s i)^2 + 2*(π i*b i)*s i ≤ π i*b i) :
    Real.sqrt d * t / 3 ≤ Real.sqrt (∑ i ∈ Y, b i) - 1
      + Real.sqrt d * (ε/e + Real.sqrt (q/e)) := by
  let w := fun i => Real.sqrt (π i * b i)
  let u := Real.sqrt t
  let v := Real.sqrt d
  have ht : 0 ≤ t := current ▸ Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (hb i))
  have hv : 0 < v := Real.sqrt_pos.mpr hdpos
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u^2 = t := Real.sq_sqrt ht
  have hv2 : v^2 = d := Real.sq_sqrt hdpos.le
  have hw2 : ∀ i, (w i)^2 = π i*b i := fun i =>
    Real.sq_sqrt (mul_nonneg (hp i) (hb i))
  have hws : ∑ i ∈ Y, w i ≤ Real.sqrt (∑ i ∈ Y, b i) := by
    calc
      ∑ i ∈ Y, w i = ∑ i ∈ Y, Real.sqrt (π i)*Real.sqrt (b i) :=
        Finset.sum_congr rfl (fun i _ => Real.sqrt_mul (hp i) (b i))
      _ ≤ Real.sqrt (∑ i ∈ Y, π i)*Real.sqrt (∑ i ∈ Y, b i) :=
        Real.sum_sqrt_mul_sqrt_le Y hp hb
      _ ≤ 1 * Real.sqrt (∑ i ∈ Y, b i) := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        simpa using Real.sqrt_le_sqrt mass
      _ = _ := one_mul _
  have hs1 : ∀ i ∈ Y, v*s i ≤ w i - 2*(π i*b i)/(1+u+v) := by
    intro i hi
    have hd1 : w i ≤ u := by
      apply Real.sqrt_le_sqrt
      rw [← current]
      exact Finset.single_le_sum (fun j _ => mul_nonneg (hp j) (hb j)) hi
    have bound := scalar_coordinate hv (show 0 ≤ w i from Real.sqrt_nonneg _) hd1
      (by linarith) (hs i hi) (by rw [hv2,hw2]; exact quad i hi)
    rwa [hw2] at bound
  have hsum := Finset.sum_le_sum hs1
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, current] at hsum
  have lo := mul_le_mul_of_nonneg_left lower hv.le
  have pen := scalar_penalty hv hu hu2 (by linarith)
  change v*t/3 ≤ Real.sqrt (∑ i ∈ Y, b i) - 1 + v*(ε/e+Real.sqrt (q/e))
  linarith only [lo,hsum,hws,pen]

#print axioms scalar_coordinate
#print axioms scalar_penalty
#print axioms row_bound

end ContactExchange


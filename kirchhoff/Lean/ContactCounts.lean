import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Aggregate certificate for one-for-one contact exchanges

This file treats real scalar costs. The inputs in `of_aggregate_bounds`
are the summed bounds preceding the final contradiction in Sections 3–4
of *Kirchhoff-index augmentation II*. It verifies the absolute factor
10,000 from those bounds, not their electrical derivation. The cost
normalization is that the maximum one-column improvement is one.
-/
namespace ContactExchange

open Real

/-- The aggregate estimate produces a uniform cost factor.
`F` is the current cost, `O` the comparison cost, `e₀` and `eJ` the
summed row energies, `t` the current on the ordinary rows, `h` the
heavy-row count, `A` the summed one-column gains and `r` the discarded
squared norm. -/
theorem of_aggregate_bounds {F O e₀ eJ t h A r : ℝ}
    (Fpos : 0 < F) (Onn : 0 ≤ O) (enn : 0 ≤ e₀)
    (ej_le : eJ ≤ e₀) (tnn : 0 ≤ t) (hnn : 0 ≤ h) (rnn : 0 ≤ r)
    (total : e₀ ≤ (√F + √O)^2 + F / 1000000)
    (counts : t/6 + h/8 ≤ 6*F/1000000 + 8*O + √((e₀+t)*O))
    (mass_lo : F - O ≤ A)
    (mass_hi : A ≤ eJ + t + h + 4*(e₀-eJ)/5)
    (discard : r ≤ 2*(A-F) + 3*O)
    (ordinary : eJ ≤ (√r + √t + √O)^2 + F / 1000000) :
    F ≤ 10000*O := by
  by_contra! bad
  have hF := Real.sq_sqrt Fpos.le
  have hO := Real.sq_sqrt Onn
  have hr := Real.sq_sqrt rnn
  have ht := Real.sq_sqrt tnn
  have e_bound : e₀ < 1020101*F/1000000 := by
    linarith only [total, hF, hO, bad, sq_nonneg (√F - 100*√O)]
  have young : √((e₀+t)*O) ≤ (e₀+t)/200 + 50*O := by
    rw [Real.sqrt_mul (add_nonneg enn tnn)]
    linarith only [sq_nonneg (√(e₀+t) - 100*√O),
      Real.sq_sqrt (add_nonneg enn tnn), hO]
  have t_bound : t < 68*F/1000 := by
    linarith only [counts, young, hnn, bad, e_bound, Fpos]
  have h_bound : t+h ≤ 9*F/100 - t/3 := by
    linarith only [counts, young, bad, t_bound, e_bound, Fpos]
  have A_bound : A ≤ 1110101*F/1000000 := by
    linarith only [mass_hi, h_bound, ej_le, e_bound, tnn]
  have ej_lo : 469*F/1000 + 5*t/3 < eJ := by
    linarith only [mass_lo, mass_hi, h_bound, e_bound, bad, Fpos]
  have r_bound : r < 221*F/1000 := by
    linarith only [A_bound, discard, bad, Fpos]
  have mix1 : 2*√r*√t ≤ 2*r/3 + 3*t/2 := by
    linarith only [sq_nonneg (2*√r-3*√t), hr, ht]
  have mix2 : 2*√r*√O ≤ r/50 + 50*O := by
    linarith only [sq_nonneg (√r-50*√O), hr, hO]
  have mix3 : 2*√t*√O ≤ t/25 + 25*O := by
    linarith only [sq_nonneg (√t-25*√O), ht, hO]
  have ej_hi : eJ ≤ 39*F/100 + 5*t/2 := by
    linarith only [ordinary, mix1, mix2, mix3, hr, ht, hO,
      r_bound, t_bound, bad, Fpos]
  linarith only [ej_lo, ej_hi, t_bound, Fpos]

#print axioms of_aggregate_bounds


/-- The quantity of a row retained on the ordinary part of the partition. -/
noncomputable def keep (t a : ℝ) : ℝ := if t ≤ 3/4 then a else 0

/-- Indicator of a row of small defect and unusually large total mass. -/
noncomputable def large (t B : ℝ) : ℝ := if 3/4 < t ∧ 5/4 < B then 1 else 0

/-- A single inequality that covers the ordinary, heavy and light rows. -/
theorem charge_row {t B e q ε : ℝ}
    (ht : 0 ≤ t) (ht1 : t < 1) (htB : t ≤ B)
    (hd : 1 - t ≤ e) (hq : 0 ≤ q) (hε : 0 ≤ ε)
    (row : √(1-t) * t/3 ≤ √B - 1 + √(1-t)*(ε/e + √(q/e))) :
    keep t t/6 + large t B/8 ≤
      (B-1)/2 + 6*ε + 8*q + √((e + keep t t)*q) := by
  have he : 0 < e := by linarith
  have hd' : 0 < 1-t := by linarith
  have sqrt_pos_d : 0 < √(1-t) := Real.sqrt_pos.mpr hd'
  have v_sq := Real.sq_sqrt hd'.le
  have z_sq := Real.sq_sqrt (div_nonneg hq he.le)
  have z_eq : (√(q/e))^2 * e = q := by
    rw [z_sq]
    exact div_mul_cancel₀ q he.ne'
  have sqrtB := Real.sq_sqrt (ht.trans htB)
  have sqrtB_le : √B-1 ≤ (B-1)/2 := by
    linarith only [sqrtB, sq_nonneg (√B-1)]
  by_cases h : t ≤ 3/4
  · rw [keep, ite_eq_left h, large, ite_eq_right (not_and.mpr (fun h' _ => (not_lt.mpr h) h'))]
    have vl : 1/2 ≤ √(1-t) := by nlinarith
    have vh : √(1-t) ≤ 2*e := by nlinarith
    have er : √(1-t)*(ε/e) ≤ 2*ε := by
      rw [← mul_div_assoc, div_le_iff₀ he]
      nlinarith [mul_le_mul_of_nonneg_right vh hε]
    have qr : √(1-t)*√(q/e) ≤ √((e+t)*q) := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, v_sq]
      calc
        _ ≤ e * (√(q/e))^2 := mul_le_mul_of_nonneg_right hd (sq_nonneg _)
        _ = q := by rw [mul_comm, z_eq]
        _ ≤ (e+t)*q := by nlinarith
    linarith only [row, er, qr, sqrtB_le, mul_le_mul_of_nonneg_right vl ht,
      hq, hε]
  · have ht' : 3/4 < t := lt_of_not_ge h
    rw [keep, ite_eq_right h, large]
    have hs := Real.sqrt_nonneg ((e+0)*q)
    by_cases h' : 5/4 < B
    · rw [ite_eq_left ⟨ht',h'⟩]
      linarith only [hs, hε, hq, h']
    · rw [ite_eq_right (not_and.mpr (fun _ ht'' => h' ht''))]
      by_cases hb : B ≤ 1
      · have vz : √(1-t) * (1/4) ≤ √(1-t)*(ε/e + √(q/e)) := by
          linarith only [row, hb, sqrtB_le, mul_le_mul_of_nonneg_left ht'.le sqrt_pos_d.le]
        have sl := (le_of_mul_le_mul_left vz sqrt_pos_d)
        have ep := mul_le_mul_of_nonneg_right sl he.le
        rw [add_mul, div_mul_cancel₀ _ he.ne'] at ep
        have sq := mul_nonneg (sq_nonneg (1-4*√(q/e))) he.le
        linarith only [ep, z_eq, sq, htB, hd, hq, hε, hs]
      · linarith only [hs, hq, hε, not_le.mp hb]

/-- Pair an expensive light row with its distinct dominant column.
Remaining rows can be paired arbitrarily with the unmatched columns. -/
theorem charge_column {t B e m : ℝ}
    (he : 1-t ≤ e) (ht : t < 1) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (light : 3/4 < t → B ≤ 5/4 → (3*t - 1)*m ≤ e) :
    m ≤ keep t e + keep t t + large t B + 4*(e-keep t e)/5 := by
  by_cases h : t ≤ 3/4
  · rw [keep, keep, ite_eq_left h, ite_eq_left h, large,
        ite_eq_right (not_and.mpr (fun h' _ => (not_lt.mpr h) h'))]
    linarith only [he, hm']
  · have ht' := not_le.mp h
    rw [keep, keep, ite_eq_right h, ite_eq_right h, large]
    by_cases u : 5/4 < B
    · rw [ite_eq_left ⟨ht',u⟩]
      linarith
    · rw [ite_eq_right (not_and.mpr (fun _ hu => u hu))]
      linarith only [light ht' (not_lt.mp u), mul_le_mul_of_nonneg_right ht'.le hm]

#print axioms charge_row
#print axioms charge_column

open Finset

/-- Finite row accounting with an arbitrary index type.

The columns are numbered so that every light row is matched to its
dominant column. A row whose mass exceeds 5/4 need not be matched.
The row penalty is supplied by the companion row theorem. The data
on total energy, discarded norm and retained energy remain inputs
from the electrical argument and the weighted norm estimates. -/
theorem of_finite_rows {ι : Type*} (I : Finset ι) {F O ε r : ℝ}
    (e q t B m : ι → ℝ)
    (Fpos : 0 < F) (Onn : 0 ≤ O) (rnn : 0 ≤ r) (hε : 0 ≤ ε)
    (budget : (∑ _i ∈ I, ε) ≤ F / 1000000)
    (ht : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i < 1)
    (htB : ∀ i ∈ I, t i ≤ B i)
    (hd : ∀ i, 1 - t i ≤ e i)
    (hq : ∀ i, 0 ≤ q i)
    (hm : ∀ i ∈ I, 0 ≤ m i) (hm' : ∀ i ∈ I, m i ≤ 1)
    (boundB : (∑ i ∈ I, B i) ≤ ∑ _i ∈ I, (1 : ℝ))
    (boundq : (∑ i ∈ I, q i) ≤ O)
    (row : ∀ i ∈ I, √(1-t i) * t i/3 ≤
      √(B i) - 1 + √(1-t i)*(ε/e i + √(q i/e i)))
    (paired : ∀ i ∈ I, 3/4 < t i → B i ≤ 5/4 → (3*t i - 1)*m i ≤ e i)
    (total : (∑ i ∈ I, e i) ≤ (√F + √O)^2 + F / 1000000)
    (mass_lo : F - O ≤ ∑ i ∈ I, m i)
    (discard : r ≤ 2*((∑ i ∈ I, m i)-F) + 3*O)
    (ordinary : (∑ i ∈ I, keep (t i) (e i)) ≤
      (√r + √(∑ i ∈ I, keep (t i) (t i)) + √O)^2 + F / 1000000) :
    F ≤ 10000*O := by
  have enne : ∀ i, 0 ≤ e i := by
    intro i
    linarith only [ht1 i, hd i]
  have knn : ∀ i, 0 ≤ keep (t i) (t i) := by
    intro i
    unfold keep
    split
    · exact ht i
    · exact le_rfl
  have sum_le : (∑ i ∈ I, keep (t i) (e i)) ≤ ∑ i ∈ I, e i := by
    apply sum_le_sum
    intro i _
    unfold keep
    split
    · exact le_rfl
    · exact enne i
  have lnn : 0 ≤ ∑ i ∈ I, large (t i) (B i) := by
    apply sum_nonneg
    intro i _
    unfold large
    split <;> norm_num
  apply of_aggregate_bounds Fpos Onn (sum_nonneg (fun i _ => enne i)) sum_le
    (sum_nonneg (fun i _ => knn i)) lnn rnn total _ mass_lo _ discard ordinary
  · let a := fun i => e i + keep (t i) (t i)
    have ann : ∀ i, 0 ≤ a i :=
      fun i => add_nonneg (enne i) (knn i)
    have cs : (∑ i ∈ I, √(a i * q i)) ≤ √((∑ i ∈ I, a i)*O) := by
      calc
        _ = ∑ i ∈ I, √(a i) * √(q i) :=
          sum_congr rfl (fun i _ => Real.sqrt_mul (ann i) (q i))
        _ ≤ √(∑ i ∈ I, a i) * √(∑ i ∈ I, q i) :=
          Real.sum_sqrt_mul_sqrt_le I ann hq
        _ ≤ √(∑ i ∈ I, a i) * √O :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt boundq) (Real.sqrt_nonneg _)
        _ = _ := (Real.sqrt_mul (sum_nonneg (fun i _ => ann i)) O).symm
    have z := sum_le_sum (s := I) (fun i hi =>
      charge_row (ht i) (ht1 i) (htB i hi) (hd i) (hq i) hε (row i hi))
    dsimp only [a] at cs
    rw [sum_add_distrib] at cs
    simp only [sum_add_distrib, sum_sub_distrib, ← sum_div, ← mul_sum] at z
    linarith only [z, cs, budget, boundB, boundq]
  · have u := sum_le_sum (s := I) (fun i hi =>
      charge_column (hd i) (ht1 i) (hm i hi) (hm' i hi) (paired i hi))
    simp only [sum_add_distrib, sum_sub_distrib, ← sum_div, ← mul_sum] at u
    exact u

#print axioms of_finite_rows

end ContactExchange

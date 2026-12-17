import MasterBase

/-! ## Row membership and counting for compressed Schrijver columns

For a fixed row the residues of j−q control membership. Their indicator has
an integer antiderivative whose gain over each complete period is h.
-/

namespace Shortest.Tel.Master
open Finset
open scoped Classical

namespace Legal

variable {h j : ℕ}
abbrev G (h : ℕ) : ℤ := gir h

def gap (h j : ℕ) (q : ℤ) := ((j : ℤ)-q) % G h
def hit (h j : ℕ) (q : ℤ) : Prop :=
  gap h j q < G h-1 ∧ gap h j q % 2 = 0

theorem pos (h : ℕ) : 0 < G h := by unfold G gir; omega

theorem bounds (h j : ℕ) (q : ℤ) : 0 ≤ gap h j q ∧ gap h j q < G h := by
  have hp := pos h
  have e := Int.emod_lt ((j : ℤ)-q) (show G h ≠ 0 by omega)
  exact ⟨Int.emod_nonneg _ (by omega), by unfold gap; omega⟩

theorem phase_add (hj : j < gir h) (q z : ℤ) :
    phase h (q+z) = j ↔ gap h j q = z % G h := by
  have hp := pos h
  have e : (j : ℤ) % G h = j := Int.emod_eq_of_lt (by omega) (by unfold G; omega)
  have he := Int.emod_nonneg (q+z) (show G h ≠ 0 by omega)
  change ((q+z) % G h).toNat = j ↔ ((j : ℤ)-q) % G h = z % G h
  constructor
  · intro heq
    have eq : (q+z)%G h = j := by omega
    rw [← eq, Int.emod_sub_emod,show q+z-q=z by omega]
  · intro eq
    have e' : (q+z)%G h = j := by
      rw [Int.add_comm,← Int.emod_add_emod,← eq,Int.emod_add_emod,show (j:ℤ)-q+q=j by omega,e]
    omega

theorem span_iff (hj : j < gir h) (q : ℤ) :
    (∃ u < h, phase h (q+2*(u : ℤ)) = j) ↔ hit h j q := by
  have b := bounds h j q
  have g : G h = 2*(h:ℤ)+1 := by unfold G gir; omega
  constructor
  · rintro ⟨u,hu,e⟩
    have e' := (phase_add hj _ _).mp e
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at e'
    unfold hit
    omega
  · intro x
    unfold hit at x
    refine ⟨(gap h j q/2).toNat, by omega, (phase_add hj _ _).mpr ?_⟩
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega

theorem bit_mask (hj : j < gir h) (q : ℤ) (ds : List ℤ) :
    (mask h q ds).testBit j = true ↔
    hit h j q ∧ ∀ z ∈ ds, gap h j q ≠ z % G h := by
  rw [mask,bit_col _ _ hj,Bool.and_eq_true,decide_eq_true_eq,span_iff hj]
  simp only [Bool.not_eq_true',List.any_eq_false,
    beq_iff_eq,phase_add hj]

theorem bit_empty (hj : j < gir h) (q : ℤ) :
    (mask h q []).testBit j = true ↔ hit h j q := by
  simp [bit_mask hj]

theorem gap_step (h j : ℕ) (q : ℤ) :
    gap h j (q+1) = if gap h j q = 0 then G h - 1 else gap h j q - 1 := by
  have hp := pos h
  have b := bounds h j q
  rw [show gap h j (q+1) = (gap h j q-1)%G h by
    unfold gap
    rw [Int.emod_sub_emod,show (j:ℤ)-(q+1)=j-q-1 by omega]]
  split
  · rw [← Int.add_emod_right (gap h j q-1) (G h),
      Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · exact Int.emod_eq_of_lt (by omega) (by omega)

theorem gap_forward (h j : ℕ) (q : ℤ) :
    gap h ((j+1)%gir h) q = (gap h j q + 1)%G h := by
  unfold gap
  rw [Int.natCast_emod]
  change (((j+1 : ℕ):ℤ) % G h - q) % G h = _
  rw [Int.emod_sub_emod,Int.emod_add_emod,show ((j+1 : ℕ):ℤ)-q=j-q+1 by omega]

theorem independent (h : ℕ) (q : ℤ) (ds : List ℤ) (j : ℕ) (hj : j < gir h)
    (h1 : (mask h q ds).testBit j = true) :
    (mask h q ds).testBit ((j+1)%gir h) = false := by
  have a := ((bit_mask hj q ds).mp h1).1
  have b := bounds h j q
  have hp : 0 < gir h := by unfold gir; omega
  apply Bool.eq_false_iff.mpr
  intro h2
  have c := ((bit_mask (Nat.mod_lt _ hp) q ds).mp h2).1
  unfold hit at a c
  rw [gap_forward,Int.emod_eq_of_lt (by omega) (by omega)] at c
  omega

theorem conflict {q : ℤ} (a : hit h j q) (b : hit h j (q+1)) : False := by
  unfold hit at a b
  rw [gap_step] at b
  split at b <;> omega

theorem gap_period (h j : ℕ) (q : ℤ) : gap h j (q + G h) = gap h j q := by
  unfold gap
  rw [show (j:ℤ)-(q+G h)=j-q-G h by omega,Int.sub_emod_right]

theorem hit_period (h j : ℕ) (q : ℤ) : hit h j (q + G h) ↔ hit h j q := by
  simp only [hit,gap_period]

noncomputable def occ (h j : ℕ) (q : ℤ) : ℤ := if hit h j q then 1 else 0

theorem period (h j : ℕ) (q : ℤ) : occ h j (q+G h) = occ h j q := by
  simp only [occ,hit_period]

theorem pair (h j : ℕ) (q : ℤ) :
    occ h j q + occ h j (q+1) =
      1 - if gap h j q = G h-1 then 1 else 0 := by
  have b := bounds h j q
  have e : G h = 2*(h:ℤ)+1 := by unfold G gir; omega
  unfold occ hit
  simp only [gap_step]
  split_ifs <;> omega

theorem pair_next (h j : ℕ) (q : ℤ) :
    occ h j (q+1) + occ h j (q+2) =
      1 - if gap h j q = 0 then 1 else 0 := by
  have b := bounds h j q
  have a := pair h j (q+1)
  rw [show q+1+1=q+2 by omega,gap_step] at a
  split_ifs at a ⊢ <;> omega

theorem gap_shift (h j : ℕ) (q t : ℤ) (ha : 0 ≤ t) (hb : t < G h) :
    gap h j (q+t) =
      if gap h j q < t then gap h j q - t + G h else gap h j q - t := by
  have b := bounds h j q
  rw [show gap h j (q+t) = (gap h j q-t)%G h by
    unfold gap
    rw [Int.emod_sub_emod,show (j:ℤ)-(q+t)=j-q-t by omega]]
  split
  · rw [← Int.add_emod_right (gap h j q-t) (G h),
      Int.emod_eq_of_lt (by omega) (by omega)]
  · exact Int.emod_eq_of_lt (by omega) (by omega)

noncomputable def K (h j : ℕ) (q : ℤ) : ℤ :=
  (∑ a ∈ range q.toNat, occ h j a) - ∑ a ∈ range (-q).toNat, occ h j (-1-(a : ℤ))

theorem K_step (h j : ℕ) (q : ℤ) : K h j (q+1) = K h j q + occ h j q := by
  unfold K
  by_cases e : 0 ≤ q
  · rw [show (q+1).toNat=q.toNat+1 by omega,
      show (-(q+1)).toNat=0 by omega,show (-q).toNat=0 by omega,sum_range_succ,
      show (q.toNat:ℤ)=q by omega]
    omega
  · rw [show (-q).toNat=(-(q+1)).toNat+1 by omega,show (q+1).toNat=0 by omega,
      show q.toNat=0 by omega,sum_range_succ,show -1-((-(q+1)).toNat:ℤ)=q by omega]
    omega

theorem K_length (h j : ℕ) (q : ℤ) (m : ℕ) :
    K h j (q+m) - K h j q = ∑ a ∈ range m, occ h j (q+a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show q+((m+1:ℕ):ℤ)=q+m+1 by omega,K_step,sum_range_succ,← ih]
    omega

private theorem unit_sum (h j : ℕ) (q : ℤ) :
    (∑ a ∈ range (gir h), if gap h j (q+a) = 0 then (1 : ℤ) else 0) = 1 := by
  let m := (gap h j q).toNat
  have bm := bounds h j q
  have hm : m < gir h := by unfold m; unfold G at bm; omega
  rw [sum_eq_single m]
  · rw [gap_shift h j q m (by omega) (by unfold G; omega)]
    unfold m
    split_ifs <;> omega
  · intro i hi hx
    have hi' := mem_range.mp hi
    rw [gap_shift h j q i (by omega) (by unfold G; omega)]
    unfold m at hx
    have hi'' : (i:ℤ) < G h := by unfold G; omega
    split_ifs <;> omega
  · exact fun hn => (hn (mem_range.mpr hm)).elim

theorem K_period (h j : ℕ) (q : ℤ) : K h j (q+G h) = K h j q + h := by
  have aux : (∑ a ∈ range (gir h), (occ h j (q+a) + occ h j (q+1+a))) =
      ∑ a ∈ range (gir h), (1 - if gap h j (q-1+a) = 0 then (1 : ℤ) else 0) := by
    refine sum_congr rfl ?_
    intro a _
    have e := pair_next h j (q-1+a)
    rwa [show q-1+a+1=q+a by omega,show q-1+a+2=q+1+a by omega] at e
  rw [sum_add_distrib,← K_length,← K_length,sum_sub_distrib,unit_sum,
    sum_const,card_range,nsmul_eq_mul,mul_one,
    show q+1+(gir h:ℤ)=q+G h+1 by unfold G; omega,K_step,K_step,period] at aux
  have hg : (gir h:ℤ)=2*(h:ℤ)+1 := by unfold gir; omega
  unfold G at *
  omega

theorem K_back (h j : ℕ) (q : ℤ) : K h j (q-G h) = K h j q - h := by
  have e := K_period h j (q-G h)
  rw [show q-G h+G h=q by omega] at e
  omega

end Legal
end Shortest.Tel.Master

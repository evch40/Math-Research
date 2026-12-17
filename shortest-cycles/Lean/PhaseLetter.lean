import BitLetter

/-!
# Three adjacent mask bits from a relative phase

All arithmetic is with arbitrary odd periods, including the wrap at zero.
With a relative phase in 1,...,2h+1 and an offset between 0 and 2h-2,
at most two translates of any tested row index can be reached.
-/

namespace Shortest.Tel.Master

variable {h j : ℕ} {q d : ℤ} {drops : List ℤ}

private theorem hit {i a : ℤ} (hh : 3 ≤ h)
    (hd : 1 ≤ d) (hd' : d ≤ (gir h : ℤ)) (z : ℤ)
    (hz : q - j = d + z * (gir h : ℤ))
    (hi : -1 ≤ i ∧ i ≤ 1) (ha : 0 ≤ a ∧ a ≤ (gir h : ℤ) - 3) :
    phase h (q + a) = phase h ((j : ℤ)+i) ↔
    d+a=i ∨ d+a=i+gir h ∨ d+a=i+2*(gir h : ℤ) := by
  have hg : (0 : ℤ) < gir h := by unfold gir; omega
  unfold phase
  rw [eq_comm, ← Int.ofNat_inj,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hg)),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hg))]
  change ((j:ℤ)+i ≡ q+a [ZMOD (gir h : ℤ)]) ↔ _
  rw [Int.modEq_iff_dvd,Int.dvd_iff_emod_eq_zero,
    show q+a-(j+i) = d+a-i+z*(gir h:ℤ) by omega,Int.add_mul_emod_self_right]
  by_cases e : d+a-i < (gir h : ℤ)
  · rw [Int.emod_eq_of_lt (by omega) e]
    omega
  · rw [show d+a-i = d+a-i-(gir h:ℤ)+1*(gir h:ℤ) by omega,
      Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

private theorem base_bit {i : ℤ} (hh : 3 ≤ h)
    (hd : 1 ≤ d) (hd' : d ≤ (gir h : ℤ)) (z : ℤ)
    (hz : q - j = d + z * (gir h : ℤ))
    (hi : -1 ≤ i ∧ i ≤ 1) :
    decide (∃ u < h, phase h (q + 2*(u:ℤ)) = phase h ((j:ℤ)+i)) =
      decide (d=i ∨ (i+3 ≤ d ∧ (d-i)%2=1)) := by
  rw [decide_eq_decide]
  have hg : (gir h:ℤ) = 2*h+1 := by unfold gir; omega
  constructor
  · rintro ⟨u,hu,e⟩
    rw [hit hh hd hd' z hz hi (by omega)] at e
    omega
  · rintro (e | e)
    · refine ⟨0,by omega,?_⟩
      rw [hit hh hd hd' z hz hi (by omega)]
      omega
    · refine ⟨((i+(gir h:ℤ)-d)/2).toNat,by omega,?_⟩
      rw [hit hh hd hd' z hz hi (by omega)]
      omega

private theorem drop_bit {i : ℤ} (hh : 3 ≤ h)
    (hd : 1 ≤ d) (hd' : d ≤ (gir h : ℤ)) (z : ℤ)
    (hz : q - j = d + z * (gir h : ℤ)) (hi : -1 ≤ i ∧ i ≤ 1)
    (he : ∀ a ∈ drops, 0 ≤ a ∧ a ≤ (gir h : ℤ) - 3) :
    (drops.any fun a => phase h (q+a) == phase h ((j:ℤ)+i)) =
    (drops.any fun a => d+a==i || d+a==i+(gir h:ℤ) || d+a==i+2*(gir h:ℤ)) := by
  rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
  simp only [Bool.or_eq_true,beq_iff_eq,or_assoc]
  exact exists_congr (fun a => and_congr_right (fun ha => hit hh hd hd' z hz hi (he a ha)))

private theorem letter_bits (hd : 1 ≤ d) :
    (decide (d=(-1:ℤ) ∨ (-1+3 ≤ d ∧ (d-(-1))%2=1)),
      decide (d=(0:ℤ) ∨ (0+3 ≤ d ∧ (d-0)%2=1)),
      decide (d=(1:ℤ) ∨ (1+3 ≤ d ∧ (d-1)%2=1))) = letter d := by
  unfold letter neutral
  split
  · next he => subst d; decide
  split
  · next he => subst d; decide
  rw [Prod.mk.injEq,Prod.mk.injEq,decide_eq_decide,decide_eq_decide, Bool.eq_iff_iff
    (a:=decide (d=(0:ℤ) ∨ (0+3 ≤ d ∧ (d-0)%2=1)))]
  simp
  omega

theorem proj_mask (hh : 3 ≤ h) (hj : j < gir h) (hd : 1 ≤ d)
    (hd' : d ≤ (gir h : ℤ)) (z : ℤ) (hz : q - j = d + z * (gir h : ℤ))
    (he : ∀ a ∈ drops, 0 ≤ a ∧ a ≤ (gir h : ℤ) - 3) :
    proj (gir h) j [mask h q drops] = [remove (gir h) d drops (letter d)] := by
  have hg : 0 < gir h := by omega
  have em : (j + gir h - 1) % gir h = phase h ((j:ℤ)+(-1)) := by
    rw [phase,show (j:ℤ)+(-1) = ((j+gir h-1:ℕ):ℤ) + (-1)*(gir h:ℤ) by omega,
      Int.add_mul_emod_self_right,← Int.natCast_emod,Int.toNat_natCast]
  have ez : j = phase h ((j:ℤ)+0) := by
    rw [phase,add_zero,← Int.natCast_emod, Nat.mod_eq_of_lt hj,Int.toNat_natCast]
  have ep : (j + 1) % gir h = phase h ((j:ℤ)+1) := by
    rw [phase,show (j:ℤ)+1 = ((j+1:ℕ):ℤ) by omega,
      ← Int.natCast_emod,Int.toNat_natCast]
  simp only [proj, List.map_cons,List.map_nil,mask,
    bit_col _ _ (Nat.mod_lt _ hg),bit_col _ _ hj]
  rw [em,ep]
  conv_lhs =>
    arg 1; arg 2; arg 1
    rw [ez]
  rw [base_bit hh hd hd' z hz (i:=-1) (by omega),
    base_bit hh hd hd' z hz (i:=0) (by omega),
    base_bit hh hd hd' z hz (i:=1) (by omega),
    drop_bit hh hd hd' z hz (i:=-1) (by omega) he,
    drop_bit hh hd hd' z hz (i:=0) (by omega) he,
    drop_bit hh hd hd' z hz (i:=1) (by omega) he,← letter_bits hd]
  rfl

#print axioms proj_mask
end Shortest.Tel.Master

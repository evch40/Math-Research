import MasterFrame

/-! ## The three column compressions

A triple loses one unit in each row on compression to U, five columns
lose two on compression to D, and six lose two in the exceptional pair R.
-/
namespace Shortest.Tel.Master.Legal

open scoped Classical

variable {h j : ℕ}

theorem U (hh : 3 ≤ h) (q : ℤ) :
    Frame h [mask h q [0]] q (q+2) 1 (fun j => K h j (q+3)-K h j q-1) := by
  have le : 7 ≤ G h := by unfold G gir; omega
  refine (Frame.point q [0] (q+2) ?_).edit rfl ?_
  · intro j hj h1
    simp only [bit_mask hj,List.mem_singleton,forall_eq,Int.zero_emod,hit] at h1
    have b := bounds h j q
    unfold hit
    rw [gap_shift h j q 2 (by omega) (by omega)]
    split <;> omega
  · intro j hj
    have w : weight h q [0] j = occ h j q - if gap h j q = 0 then 1 else 0 := by
      simp only [weight,bit_mask hj,List.mem_singleton,forall_eq,Int.zero_emod,occ,hit]
      split_ifs <;> omega
    have p := pair_next h j q
    rw [w,show q+3=q+2+1 by omega,K_step,show q+2=q+1+1 by omega,K_step,K_step]
    rw [show q+2=q+1+1 by omega] at p
    omega

theorem double_loss (hh : 3 ≤ h) (q : ℤ) (j : ℕ) :
    K h j (q+5)-K h j q-2 = occ h j q - (if gap h j q = 0 then 1 else 0)
      - (if gap h j q = 2 then 1 else 0) := by
  have le : 7 ≤ G h := by unfold G gir; omega
  have b := bounds h j q
  have e : gap h j (q+2) = 0 ↔ gap h j q = 2 := by
    rw [gap_shift h j q 2 (by omega) (by omega)]; split <;> omega
  have p := pair_next h j q
  have z := pair_next h j (q+2)
  rw [show q+2+1=q+3 by omega, show q+2+2=q+4 by omega] at z
  simp only [e] at z
  have k1 := K_step h j q
  have k2 := K_step h j (q+1)
  have k3 := K_step h j (q+2)
  have k4 := K_step h j (q+3)
  have k5 := K_step h j (q+4)
  rw [show q+1+1=q+2 by omega] at k2
  rw [show q+2+1=q+3 by omega] at k3
  rw [show q+3+1=q+4 by omega] at k4
  rw [show q+4+1=q+5 by omega] at k5
  omega

theorem D (hh : 3 ≤ h) (q : ℤ) :
    Frame h [mask h q [0,2]] q (q+4) 1 (fun j => K h j (q+5)-K h j q-2) := by
  have le : 7 ≤ G h := by unfold G gir; omega
  have rm : (2:ℤ) % G h = 2 := Int.emod_eq_of_lt (by omega) (by omega)
  refine (Frame.point q [0,2] (q+4) ?_).edit rfl ?_
  · intro j hj h1
    simp [bit_mask hj,hit,rm] at h1
    have b := bounds h j q
    unfold hit
    rw [gap_shift h j q 4 (by omega) (by omega)]
    split <;> omega
  · intro j hj
    rw [double_loss hh]
    simp [weight,bit_mask hj,occ,hit,rm]
    split_ifs <;> omega

theorem R (hh : 3 ≤ h) :
    Frame h [mask h 0 [2], mask h 5 [G h-5]] 0 5 2 (fun j => K h j 6-K h j 0-2) := by
  have g : G h = 2*(h:ℤ)+1 := by unfold G gir; omega
  have le : 7 ≤ G h := by omega
  have rm : (2:ℤ) % G h = 2 := Int.emod_eq_of_lt (by omega) (by omega)
  have rn : (G h-5) % G h = G h-5 := Int.emod_eq_of_lt (by omega) (by omega)
  have sh (j : ℕ) := gap_shift h j 0 5 (by omega) (by omega)
  simp only [zero_add] at sh
  refine ⟨by simp,by simp,?_,?_,?_,?_,?_⟩
  · intro j hj
    have b := bounds h j 0
    have a : weight h 0 [2] j = occ h j 0 - if gap h j 0 = 2 then 1 else 0 := by
      simp [weight,bit_mask hj,rm,occ,hit]
      split_ifs <;> omega
    have z : weight h 5 [G h-5] j = occ h j 5 - if gap h j 0 = 0 then 1 else 0 := by
      simp [weight,bit_mask hj,rn,occ,hit,sh]
      split_ifs <;> omega
    have e := double_loss hh 0 j
    have k := K_step h j 5
    change ((([mask h 0 [2]] ++ [mask h 5 [G h-5]]).countP fun a => a.testBit j : ℕ) : ℤ) = _
    rw [List.countP_append,Int.natCast_add,List.countP_singleton,List.countP_singleton]
    have eq (w : ℤ) (ds : List ℤ) :
        ((if (mask h w ds).testBit j = true then 1 else 0 : ℕ) : ℤ) = weight h w ds j := by
      unfold weight; split <;> simp
    rw [eq,eq,a,z]
    rw [zero_add] at e
    rw [show (5:ℤ)+1=6 by rfl] at k
    omega
  · intro a ha
    simp at ha
    rcases ha with rfl|rfl <;> exact independent _ _ _
  · apply List.isChain_pair.mpr
    intro j hj h1
    apply Bool.eq_false_iff.mpr
    intro h2
    have b := bounds h j 0
    simp [bit_mask hj,rm,rn,hit,sh] at h1 h2
    split_ifs at h2 <;> omega
  · intro a ha
    simp only [List.head?_cons,Option.mem_def,Option.some.injEq] at ha
    subst a; intro j hj h1
    exact ((bit_mask hj _ _).mp h1).1
  · intro a ha
    have h2 : [mask h 0 [2],mask h 5 [G h-5]].getLast? = some (mask h 5 [G h-5]) := rfl
    rw [h2,Option.mem_def,Option.some.injEq] at ha
    subst a; intro j hj h1
    exact ((bit_mask hj _ _).mp h1).1

end Shortest.Tel.Master.Legal

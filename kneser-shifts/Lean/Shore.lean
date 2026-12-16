import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.ZMod.Basic

open Finset
namespace Shore
variable {α : Type*} [DecidableEq α]

/-- Mixed alternating color weight on a residual four-set. -/
def g (A : Finset α) (h : α → α → ZMod 2) (T : Finset α) : ZMod 2 :=
  if (T ∩ A).card = 2 ∧ (T \ A).card = 2
  then ∑ i ∈ T ∩ A, ∑ j ∈ T \ A, h i j else 0

private theorem three_pair (S : Finset α) (h : α → ZMod 2) (hs : S.card = 3) :
    (∑ x ∈ S, ∑ i ∈ S.erase x, h i) = 0 := by
  calc
    _ = ∑ x ∈ S, ((∑ i ∈ S, h i) - h x) := by
      refine sum_congr rfl fun x hx => eq_sub_of_add_eq ?_
      exact S.sum_erase_add h hx
    _ = 0 := by
      rw [sum_sub_distrib, sum_const, hs, nsmul_eq_mul,
        show (↑(3 : ℕ) : ZMod 2) = 1 by decide, one_mul, sub_self]

/-- The alternating weight vanishes on the boundary of every five-set. -/
theorem g_cycle (A : Finset α) (h : α → α → ZMod 2)
    (T : Finset α) (hT : T.card = 5) :
    ∑ t ∈ T, g A h (T.erase t) = 0 := by
  have hc := card_inter_add_card_sdiff T A
  rw [← sum_inter_add_sum_sdiff T A]
  suffices (∑ t ∈ T ∩ A, g A h (T.erase t)) = 0 ∧
      (∑ t ∈ T \ A, g A h (T.erase t)) = 0 by rw [this.1, this.2, add_zero]
  constructor
  · by_cases h3 : (T ∩ A).card = 3
    · have h2 : (T \ A).card = 2 := by omega
      refine Eq.trans ?_ (three_pair (T ∩ A) (fun i => ∑ j ∈ T \ A, h i j) h3)
      refine sum_congr rfl fun t ht => ?_
      have he : t ∉ T \ A := fun he => (mem_sdiff.mp he).2 (mem_inter.mp ht).2
      simp only [g, erase_inter, erase_sdiff_comm, card_erase_of_mem ht, h3,
        erase_eq_of_notMem he, h2, and_self, ite_true]
    · apply sum_eq_zero
      intro t ht
      unfold g
      apply ite_eq_right
      rw [erase_inter, card_erase_of_mem ht]
      omega
  · by_cases h3 : (T \ A).card = 3
    · have h2 : (T ∩ A).card = 2 := by omega
      refine Eq.trans ?_ (three_pair (T \ A) (fun j => ∑ i ∈ T ∩ A, h i j) h3)
      refine sum_congr rfl fun t ht => ?_
      have he : t ∉ T ∩ A := fun he => (mem_sdiff.mp ht).2 (mem_inter.mp he).2
      simp only [g, erase_inter, erase_sdiff_comm, card_erase_of_mem ht, h3,
        erase_eq_of_notMem he, h2, and_self, ite_true]
      exact sum_comm
    · apply sum_eq_zero
      intro t ht
      unfold g
      apply ite_eq_right
      rw [erase_sdiff_comm, card_erase_of_mem ht]
      omega

#print axioms g_cycle

end Shore


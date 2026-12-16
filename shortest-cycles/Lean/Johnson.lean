import CapBase

/-! The Johnson graph is connected, in a form that transports a
predicate on k-subsets of an arbitrary finite ground set. -/
open Finset
namespace Caps
variable {α : Type*} [DecidableEq α]

theorem sync {U : Finset α} {k : ℕ}
    (c : {A : Finset α // A ∈ U.powersetCard k} → Prop)
    (h : ∀ A B, (A.val \ B.val).card = 1 → (c A ↔ c B))
    (A B) : c A ↔ c B := by
  induction e : (A.val \ B.val).card using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    obtain ⟨asub,ac⟩ := mem_powersetCard.mp A.property
    obtain ⟨bsub,bc⟩ := mem_powersetCard.mp B.property
    by_cases hn : n=0
    · have ab := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (e.trans hn))
      have eq : A=B := Subtype.ext (eq_of_subset_of_card_le ab (by omega))
      rw [eq]
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A.val \ B.val).card by omega)
    have ec := card_sdiff_comm (ac.trans bc.symm)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (B.val \ A.val).card by omega)
    obtain ⟨xa,xb⟩ := mem_sdiff.mp hx
    obtain ⟨yb,ya⟩ := mem_sdiff.mp hy
    have xy : x ≠ y := by rintro rfl; exact xb yb
    have ny : y ∉ A.val.erase x := fun z => ya (mem_erase.mp z).2
    have pos : 0 < A.val.card := card_pos.mpr ⟨x,xa⟩
    let T := insert y (A.val.erase x)
    have mt : T ∈ U.powersetCard k := by
      apply mem_powersetCard.mpr
      refine ⟨insert_subset (bsub yb) (Subset.trans (erase_subset _ _) asub), ?_⟩
      unfold T
      rw [card_insert_of_notMem ny, card_erase_of_mem xa]
      omega
    have step : A.val \ T = {x} := by
      ext z
      simp only [T,mem_sdiff,mem_insert,mem_erase,mem_singleton]
      grind
    have next : T \ B.val = (A.val \ B.val).erase x := by
      ext z
      simp only [T,mem_sdiff,mem_insert,mem_erase]
      grind
    refine (h A ⟨T,mt⟩ (by change (A.val \ T).card = 1; rw [step, card_singleton])).trans ?_
    refine ih (T \ B.val).card ?_ ⟨T,mt⟩ rfl
    rw [next,card_erase_of_mem hx]
    omega

end Caps

import CrownBase
import ShoreSwap

/-!
# Even crown parity for a shift representation of a Kneser graph

The complements of triples of extensions are common neighbours.
This supplies the global twin condition needed by the local identity.
-/

open Finset
namespace KneserShift

variable {α : Type*} [LinearOrder α] {U : Finset α} {r : ℕ} {x h : Finset α → ℕ}

/-- The shift condition on disjoint input sets. -/
def Edges (U : Finset α) (r : ℕ) (x h : Finset α → ℕ) : Prop :=
  ∀ A ∈ U.powersetCard (r+1), ∀ B ∈ U.powersetCard (r+1),
    Disjoint A B → h A = x B ∨ h B = x A

private theorem one_more {I : Finset α} {i : α}
    (hi : I ∈ U.powersetCard r) (he : i ∈ U \ I) :
    insert i I ∈ U.powersetCard (r+1) := by
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hi
  obtain ⟨hm, hn⟩ := mem_sdiff.mp he
  exact mem_powersetCard.mpr ⟨insert_subset hm hs, by rw [card_insert_of_notMem hn, hc]⟩

/-- Three distinct tail labels force a shared head. -/
theorem twins (hu : U.card = 2*r+4) (hadj : Edges U r x h)
    {I : Finset α} (hI : I ∈ U.powersetCard r) :
    Crown.Twins (U \ I) (fun i => x (insert i I)) (fun i => h (insert i I)) := by
  intro i hi j hj l hl hij hil hjl
  have eij : i ≠ j := fun e => hij (by rw [e])
  have eil : i ≠ l := fun e => hil (by rw [e])
  have ejl : j ≠ l := fun e => hjl (by rw [e])
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hI
  obtain ⟨ui, ni⟩ := mem_sdiff.mp hi
  obtain ⟨uj, nj⟩ := mem_sdiff.mp hj
  obtain ⟨ul, nl⟩ := mem_sdiff.mp hl
  let W := insert i (insert j (insert l I))
  have hW : W ⊆ U := insert_subset ui (insert_subset uj (insert_subset ul hs))
  have cW : W.card = r+3 := by
    dsimp [W]
    rw [card_insert_of_notMem (by simp [eij,eil,ni]),
        card_insert_of_notMem (by simp [ejl,nj]), card_insert_of_notMem nl, hc]
  have hw : U \ W ∈ U.powersetCard (r+1) :=
    mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hW,hu,cW]; omega⟩
  have adj (a : α) (ha : a ∈ U \ I) (hw' : a ∈ W) :
      h (insert a I) = x (U \ W) ∨ h (U \ W) = x (insert a I) := by
    refine hadj _ (one_more hI ha) _ hw (disjoint_left.mpr ?_)
    intro b hb he
    apply (mem_sdiff.mp he).2
    rcases mem_insert.mp hb with rfl | h
    · exact hw'
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem h))
  have hx := adj i hi (by simp [W])
  have hy := adj j hj (by simp [W])
  have hz := adj l hl (by simp [W])
  grind

/-- The ordered-pair crown sum is even for any putative shift representation. -/
theorem even
    (loc : ∀ {P Q T : Finset α} {x h y g : α → ℕ},
      T.card = 4 → T ⊆ P → T ⊆ Q → (∀ i ∈ T, x i ≠ h i) → (∀ j ∈ T, y j ≠ g j) →
      Crown.Twins P x h → Crown.Twins Q y g →
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → h i = y j ∨ g j = x i) →
      Crown.F T x y = Crown.G T P x h + Crown.G T Q y g)
    (hu : U.card = 2*r+4)
    (hneq : ∀ A ∈ U.powersetCard (r+1), x A ≠ h A)
    (hadj : Edges U r x h) :
    (∑ I ∈ U.powersetCard r, ∑ J ∈ (U \ I).powersetCard r,
      Fan.alt (I ∪ J) I true *
      Crown.F (U \ (I ∪ J)) (fun i => x (insert i I)) (fun j => x (insert j J))) = 0 := by
  let A (I : Finset α) := Crown.lows (U \ I) (fun i => x (insert i I))
  let w (I : Finset α) :=
    Crown.weight (U \ I) (fun i => x (insert i I)) (fun i => h (insert i I))
  refine Eq.trans ?_ (Shore.g_global U r A w hu)
  refine sum_congr rfl fun I hI => sum_congr rfl fun J hJ => congrArg _ ?_
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hI
  obtain ⟨ht,hd⟩ := mem_powersetCard.mp hJ
  have hj : J ⊆ U := ht.trans sdiff_subset
  have hJ' := mem_powersetCard.mpr ⟨hj,hd⟩
  have hdis : Disjoint I J :=
    disjoint_left.mpr fun _ hi hj' => (mem_sdiff.mp (ht hj')).2 hi
  let T := U \ (I ∪ J)
  have h4 : T.card = 4 := by
    rw [show T = U \ (I ∪ J) from rfl, card_sdiff_of_subset (union_subset hs hj),
      card_union_of_disjoint hdis, hu, hc, hd]
    omega
  have hp : T ⊆ U \ I := by
    intro i hi
    obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hi, fun m => hni (mem_union.mpr (Or.inl m))⟩
  have hq : T ⊆ U \ J := by
    intro i hi
    obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hi, fun m => hni (mem_union.mpr (Or.inr m))⟩
  refine loc h4 hp hq (fun i hi => hneq _ (one_more hI (hp hi)))
    (fun j hj => hneq _ (one_more hJ' (hq hj))) (twins hu hadj hI) (twins hu hadj hJ') ?_
  intro i hi j hj hij
  apply hadj _ (one_more hI (hp hi)) _ (one_more hJ' (hq hj))
  rw [disjoint_insert_left, disjoint_insert_right]
  exact ⟨fun m => (mem_insert.mp m).elim hij (mem_sdiff.mp (hq hi)).2,
    (mem_sdiff.mp (hp hj)).2, hdis⟩

#print axioms twins
#print axioms even

end KneserShift


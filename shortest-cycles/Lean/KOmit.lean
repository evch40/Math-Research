import KPathBase

/-! Omitted-subset coordinates on an oriented Kneser neighborhood. -/

open Finset
namespace Shortest
variable {α : Type*} [LinearOrder α] {U V : Finset α} {k d : ℕ}
  {R : Vertex U k → Vertex U k → Prop} {W : Vertex U k}

/-- True is the incoming sign. Only d-subsets of the complement are used. -/
noncomputable def c (R : Vertex U k → Vertex U k → Prop) (W : Vertex U k)
    (T : Finset α) : Bool := by
  classical
  exact decide (∃ A : Vertex U k, A.val = (U \ W.val) \ T ∧ R A W)

theorem c_iff (hV : V = U \ W.val) {A : Vertex U k} (h : kg U k A W) :
    c R W (V \ A.val) = true ↔ R A W := by
  classical
  subst V
  have a : A.val ⊆ U \ W.val := subset_sdiff.mpr ⟨(mem_powersetCard.mp A.property).1,h⟩
  simp only [c, decide_eq_true_eq, Finset.sdiff_sdiff_eq_self a]
  exact ⟨fun ⟨B,hb,r⟩ => (show B = A from Subtype.ext hb) ▸ r,
    fun r => ⟨A,rfl,r⟩⟩

theorem omission (hu : U.card = 2*k+d) (hV : V = U \ W.val)
    {T : Finset α} (hT : T ∈ V.powersetCard d) :
    ∃ A : Vertex U k, A.val = V \ T ∧ kg U k A W ∧ (c R W T = true ↔ R A W) := by
  obtain ⟨ht,ct⟩ := mem_powersetCard.mp hT
  obtain ⟨hw,cw⟩ := mem_powersetCard.mp W.property
  have a : V ⊆ U := by rw [hV]; exact sdiff_subset
  have b : (V \ T).card = k := by
    rw [card_sdiff_of_subset ht,ct,hV,card_sdiff_of_subset hw,hu,cw]
    omega
  let A : Vertex U k := ⟨V \ T,mem_powersetCard.mpr ⟨sdiff_subset.trans a,b⟩⟩
  have e : kg U k A W := Disjoint.mono_left (show A.val ⊆ V from sdiff_subset)
    (show Disjoint V W.val by rw [hV]; exact sdiff_disjoint)
  refine ⟨A,rfl,e,?_⟩
  have f := c_iff (R := R) hV e
  change c R W (V \ (V \ T)) = true ↔ R A W at f
  rwa [Finset.sdiff_sdiff_eq_self ht] at f

end Shortest

import FanAlternation

/-! Ky Fan parity for an arbitrary finite set of coordinates. The labels
have natural-number magnitudes with no required upper bound; zero is also
permitted, since its sign is recorded independently. -/

open Finset
namespace Fan

variable {α : Type*} [DecidableEq α]
variable {U W P : Finset α} {C : Finset (Face α)} {L : Face α → Label}

theorem Admissible.restrict (h : Admissible U L) (e : W ⊆ U) : Admissible W L := by
  have key (X) (hx : Valid W X) : Valid U X := ⟨hx.1,hx.2.1,Subset.trans hx.2.2 e⟩
  exact ⟨fun X hx => h.opposite X (key X hx),
    fun X Y hx hy => h.coherent X Y (key X hx) (key Y hy)⟩

private theorem chamber_flip (h : C ∈ chamber U P) : reflect C ∈ chamber U (U \ P) := by
  obtain ⟨hc,hp⟩ := mem_chamber.mp h
  refine mem_chamber.mpr ⟨hc.flip,?_⟩
  have e : apex U (U \ P) = (apex U P).swap := by
    apply Prod.ext <;> ext <;> simp only [apex, Prod.fst_swap, Prod.snd_swap,
      mem_inter, mem_sdiff] <;> tauto
  rw [e]
  intro X hx
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
  exact (hp Y hy).flip

private theorem chamber_antipodal (h : Admissible U L) (hp : P ⊆ U) :
    (∑ C ∈ chamber U (U \ P), A L true C) = ∑ C ∈ chamber U P, A L false C := by
  symm
  refine sum_bij' (fun C _ => reflect C) (fun C _ => reflect C)
    (fun _ hc => chamber_flip hc) ?_ (fun _ _ => reflect_reflect _)
      (fun _ _ => reflect_reflect _) ?_
  · intro C hc
    simpa only [Finset.sdiff_sdiff_eq_self hp] using chamber_flip hc
  · exact fun _ hc => (A_flip true h (mem_chamber.mp hc).1).symm

private theorem hemisphere (h : Admissible U L) (hp : P ⊆ U) :
    (∑ C ∈ chamber U P, A L true C) + (∑ C ∈ chamber U (U \ P), A L true C) =
      ∑ i ∈ U, ∑ C ∈ chamber (U.erase i) P, A L true C := by
  rw [chamber_antipodal h hp, ← sum_add_distrib, ← chamber_boundary]
  apply sum_congr rfl
  intro C hc
  exact (alternating_boundary true ((mem_chamber.mp hc).1.compatible h)).symm

private theorem powerset_split (W : Finset α) {a : α} (ha : a ∉ W) (f : Finset α → F) :
    (∑ P ∈ (insert a W).powerset, f P) =
      (∑ P ∈ W.powerset, f P) + ∑ P ∈ W.powerset, f (insert a P) := by
  have hn : ∀ P ∈ W.powerset, a ∉ P := fun _ hp h => ha (mem_powerset.mp hp h)
  have hd : Disjoint W.powerset (W.powerset.image (insert a)) := by
    apply disjoint_left.mpr
    intro P hp he
    obtain ⟨Q,_,rfl⟩ := mem_image.mp he
    exact hn _ hp (mem_insert_self _ _)
  have hi : Set.InjOn (insert a) (W.powerset : Set (Finset α)) := by
    intro P hp Q hq he
    have e := congrArg (fun S => S.erase a) he
    simpa only [erase_insert (hn _ hp), erase_insert (hn _ hq)] using e
  rw [powerset_insert, sum_union hd, sum_image hi]

private theorem powerset_antipodal (W : Finset α) {a : α} (ha : a ∉ W)
    (f : Finset α → F) :
    (∑ P ∈ (insert a W).powerset, f P) =
      ∑ P ∈ W.powerset, (f P + f (insert a W \ P)) := by
  rw [powerset_split W ha, sum_add_distrib]
  congr 1
  symm
  refine sum_bij' (fun P _ => W \ P) (fun P _ => W \ P)
    (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ hp => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hp))
    (fun _ hp => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hp)) ?_
  intro P hp
  rw [insert_sdiff_of_notMem W (show a ∉ P from fun e => ha (mem_powerset.mp hp e))]

private theorem no_outside_boundary (U W : Finset α) {i : α} (hi : i ∈ W)
    (f : Finset (Face α) → F) :
    (∑ P ∈ W.powerset, ∑ C ∈ chamber (U.erase i) P, f C) = 0 := by
  have he (P : Finset α) : chamber (U.erase i) (insert i P) = chamber (U.erase i) P := by
    apply chamber_eq_of_inter
    ext j
    simp only [mem_inter, mem_insert, mem_erase]
    tauto
  have e : (∑ P ∈ W.powerset, ∑ C ∈ chamber (U.erase i) P, f C) =
      (∑ P ∈ (W.erase i).powerset, ∑ C ∈ chamber (U.erase i) P, f C) +
      (∑ P ∈ (W.erase i).powerset, ∑ C ∈ chamber (U.erase i) (insert i P), f C) := by
    simpa only [insert_erase hi] using powerset_split (W.erase i) (notMem_erase i W)
      (fun P => ∑ C ∈ chamber (U.erase i) P, f C)
  rw [e]
  simp only [he, CharTwo.add_self_eq_zero]

private theorem recurrence (W : Finset α) {a : α} (ha : a ∉ W)
    (h : Admissible (insert a W) L) :
    (∑ P ∈ (insert a W).powerset, ∑ C ∈ chamber (insert a W) P, A L true C) =
      ∑ P ∈ W.powerset, ∑ C ∈ chamber W P, A L true C := by
  rw [powerset_antipodal W ha]
  have step (P) (hp : P ∈ W.powerset) := hemisphere h
    (Subset.trans (mem_powerset.mp hp) (subset_insert a W))
  rw [sum_congr rfl step, sum_comm, sum_insert ha, erase_insert ha]
  have hz : (∑ i ∈ W, ∑ P ∈ W.powerset,
      ∑ C ∈ chamber ((insert a W).erase i) P, A L true C) = 0 :=
    sum_eq_zero (fun i hi => no_outside_boundary _ W hi _)
  rw [hz, add_zero]

private theorem chamber_empty (P : Finset α) : chamber ∅ P = {∅} := by
  ext C
  rw [mem_chamber, mem_singleton]
  constructor
  · exact fun h => card_eq_zero.mp h.1.2.2
  · rintro rfl
    simp [Full]

private theorem sphere_odd (h : Admissible U L) :
    (∑ P ∈ U.powerset, ∑ C ∈ chamber U P, A L true C) = 1 := by
  induction U using Finset.induction_on with
  | empty => simp [chamber_empty]
  | @insert a W ha ih =>
    rw [recurrence W ha h]
    exact ih (h.restrict (subset_insert a W))

/-- A maximal chain belongs to precisely one chamber, including the
empty chain when the ground set is empty. -/
private theorem good_card (U : Finset α) (L : Face α → Label) :
    ((good U L).card : F) =
      ∑ P ∈ U.powerset, ∑ C ∈ chamber U P, A L true C := by
  classical
  let S := U.powerset.sigma (fun P => chamber U P)
  let T := S.filter (fun p => Alt L p.2)
  have he : T.card = (good U L).card := by
    refine card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      obtain ⟨h,ha⟩ := mem_filter.mp hp
      exact mem_good.mpr ⟨(mem_chamber.mp (mem_sigma.mp h).2).1,ha⟩
    · rintro ⟨P,C⟩ hp ⟨Q,D⟩ hq e
      change C = D at e
      subst D
      obtain ⟨hp,hc⟩ := mem_sigma.mp (mem_filter.mp hp).1
      obtain ⟨hq,hd⟩ := mem_sigma.mp (mem_filter.mp hq).1
      have heq : P = Q := by
        rcases U.eq_empty_or_nonempty with h0 | hu
        · have ep : P = ∅ := by simpa only [h0, powerset_empty, mem_singleton] using hp
          have eq : Q = ∅ := by simpa only [h0, powerset_empty, mem_singleton] using hq
          exact ep.trans eq.symm
        exact chamber_unique hu hp hq hc hd
      subst Q
      rfl
    · intro C hc
      obtain ⟨h,hA⟩ := mem_good.mp hc
      have ex : ∃ P ∈ U.powerset, C ∈ chamber U P := by
        rcases U.eq_empty_or_nonempty with h0 | hu
        · subst U
          exact ⟨∅, by simp, by rw [chamber_empty, mem_singleton]; exact card_eq_zero.mp h.2.2⟩
        exact in_chamber h hu
      obtain ⟨P,hp,hc⟩ := ex
      exact ⟨⟨P,C⟩, mem_filter.mpr ⟨mem_sigma.mpr ⟨hp,hc⟩,hA⟩,rfl⟩
  rw [← he, sum_sigma' U.powerset (fun P => chamber U P) (fun _ C => A L true C)]
  change ((S.filter (fun p => Alt L p.2)).card : F) = ∑ p ∈ S, A L true p.2
  have cn (A : Finset ((_ : Finset α) × Finset (Face α))) : (A.card : F) = ∑ _ ∈ A, (1 : F) := by
    rw [Finset.sum_const, nsmul_one]
  rw [cn, Finset.sum_filter]
  apply sum_congr rfl
  intro p _
  simp [A, pattern_true]

/-- Ky Fan parity for the signed-subset poset. A chain is counted if
its magnitudes are distinct and, when ordered by magnitude, its signs
alternate beginning with the positive sign. -/
theorem fan {U : Finset α} {L : Face α → Label} (h : Admissible U L) :
    ((good U L).card : ZMod 2) = 1 := by
  rw [good_card]
  exact sphere_odd h

#print axioms fan

end Fan


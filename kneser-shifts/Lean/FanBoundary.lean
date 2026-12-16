import FanChains

/-! Maximal signed chains within one chamber and their mod-two boundaries. -/

open Finset
namespace Fan

variable {α : Type*} [DecidableEq α]
variable {U W P Q : Finset α} {C : Finset (Face α)} {X Y : Face α}

def apex (U P : Finset α) : Face α := (U ∩ P, U \ P)

@[simp] theorem supp_apex (U P : Finset α) : supp (apex U P) = U := by
  ext
  simp only [supp, apex, mem_union, mem_inter, mem_sdiff]
  tauto

theorem apex_valid (h : U.Nonempty) : Valid U (apex U P) := by
  refine ⟨?_, by simpa, by simp⟩
  exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (mem_inter.mp hi).2

theorem apex_mono (P : Finset α) (h : U ⊆ W) : sub (apex U P) (apex W P) :=
  ⟨fun _ hi => mem_inter.mpr ⟨h (mem_inter.mp hi).1, (mem_inter.mp hi).2⟩,
    fun _ hi => mem_sdiff.mpr ⟨h (mem_sdiff.mp hi).1, (mem_sdiff.mp hi).2⟩⟩

theorem apex_restrict (h : sub X (apex U P)) (hw : supp X ⊆ W) : sub X (apex W P) :=
  ⟨fun _ hi => mem_inter.mpr ⟨hw (mem_union.mpr (.inl hi)), (mem_inter.mp (h.1 hi)).2⟩,
    fun _ hi => mem_sdiff.mpr ⟨hw (mem_union.mpr (.inr hi)), (mem_sdiff.mp (h.2 hi)).2⟩⟩

theorem apex_unique (h : Valid U X) (hs : supp X = U) : apex U X.1 = X := by
  have hx : sub X (apex U X.1) := by
    refine ⟨fun _ hi => mem_inter.mpr ⟨h.2.2 (mem_union.mpr (.inl hi)), hi⟩, ?_⟩
    exact fun _ hi => mem_sdiff.mpr ⟨h.2.2 (mem_union.mpr (.inr hi)),
      fun he => disjoint_left.mp h.1 he hi⟩
  have hu := hs ▸ h.2.1
  exact (hx.eq_of_card_ge (apex_valid hu).1 (by simp [hs])).symm

/-- All maximal chains whose largest signed face has positive part U ∩ P. -/
noncomputable def chamber (U P : Finset α) : Finset (Finset (Face α)) := by
  classical
  exact (U.powerset ×ˢ U.powerset).powerset.filter
    (fun C => Full U C ∧ ∀ X ∈ C, sub X (apex U P))

@[simp] theorem mem_chamber :
    C ∈ chamber U P ↔ Full U C ∧ ∀ X ∈ C, sub X (apex U P) := by
  classical
  rw [chamber, mem_filter, mem_powerset]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  intro X hX
  have hx := (h.1.1 X hX).2.2
  exact mem_product.mpr ⟨mem_powerset.mpr (Subset.trans subset_union_left hx),
    mem_powerset.mpr (Subset.trans subset_union_right hx)⟩

theorem mem_apex (hu : U.Nonempty) (h : C ∈ chamber U P) : apex U P ∈ C := by
  obtain ⟨hc,hp⟩ := mem_chamber.mp h
  obtain ⟨X,hx,he⟩ := hc.top hu
  rwa [← (hp X hx).eq_of_card_ge (apex_valid hu).1 (by simp [he])]

theorem in_chamber (hc : Full U C) (hu : U.Nonempty) :
    ∃ P ∈ U.powerset, C ∈ chamber U P := by
  obtain ⟨X,hx,he⟩ := hc.top hu
  refine ⟨X.1, mem_powerset.mpr (Subset.trans subset_union_left (hc.1 X hx).2.2),
    mem_chamber.mpr ⟨hc, ?_⟩⟩
  rw [apex_unique (hc.1 X hx) he]
  intro Y hy
  apply hc.monotone hy hx
  rw [he]
  exact card_le_card (hc.1 _ hy).2.2

theorem chamber_unique (hu : U.Nonempty) (hp : P ∈ U.powerset) (hq : Q ∈ U.powerset)
    (h : C ∈ chamber U P) (k : C ∈ chamber U Q) : P = Q := by
  have e : apex U P = apex U Q :=
    (mem_chamber.mp h).1.injective (mem_apex hu h) (mem_apex hu k) (by simp)
  have e' := congrArg Prod.fst e
  simpa only [apex, inter_eq_right.mpr (mem_powerset.mp hp),
      inter_eq_right.mpr (mem_powerset.mp hq)] using e'

theorem chamber_eq_of_inter (e : U ∩ P = U ∩ Q) : chamber U P = chamber U Q := by
  have eh : U \ P = U \ Q := by
    ext i
    have hi : i ∈ U ∩ P ↔ i ∈ U ∩ Q := by rw [e]
    simp only [mem_inter, mem_sdiff] at *
    tauto
  have ee : apex U P = apex U Q := Prod.ext e eh
  ext
  simp only [mem_chamber, ee]

theorem apex_not_below {i : α} (hi : i ∈ U) (h : C ∈ chamber (U.erase i) P) :
    apex U P ∉ C := by
  intro h'
  have hs := ((mem_chamber.mp h).1.1 _ h').2.2
  rw [supp_apex] at hs
  exact (notMem_erase i U) (hs hi)

theorem chamber_insert {i : α} (hi : i ∈ U) (h : C ∈ chamber (U.erase i) P) :
    insert (apex U P) C ∈ chamber U P := by
  obtain ⟨hc,hp⟩ := mem_chamber.mp h
  have hup := apex_mono P (erase_subset i U)
  have h' (X) (hx : X ∈ C) : sub X (apex U P) := (hp X hx).transitive hup
  refine mem_chamber.mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro X hx
    rcases mem_insert.mp hx with rfl | hx
    · exact apex_valid ⟨i, hi⟩
    obtain ⟨hx1,hx2,hx3⟩ := hc.1 X hx
    exact ⟨hx1, hx2, Subset.trans hx3 (erase_subset i U)⟩
  · intro X hx Y hy
    rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
    · exact .inl ⟨Subset.rfl, Subset.rfl⟩
    · exact .inr (h' Y hy)
    · exact .inl (h' X hx)
    · exact hc.2.1 _ hx _ hy
  · rw [card_insert_of_notMem (apex_not_below hi h), hc.2.2, card_erase_add_one hi]
  · intro X hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨Subset.rfl, Subset.rfl⟩
    exact h' X hx

private theorem omitted (hu : U.Nonempty) (h : C ∈ chamber U P) :
    ∃ i ∈ U, ∀ X ∈ C.erase (apex U P), i ∉ supp X := by
  obtain ⟨hc,hp⟩ := mem_chamber.mp h
  have ht := mem_apex hu h
  have hs (X) (hx : X ∈ C.erase (apex U P)) : (supp X).card < U.card := by
    obtain ⟨hne,hx'⟩ := mem_erase.mp hx
    have hle := card_le_card (hc.1 _ hx').2.2
    exact lt_of_le_of_ne hle (fun e => hne
      (hc.injective hx' ht (by simpa only [supp_apex] using e)))
  by_cases he : U.card ≤ 1
  · obtain ⟨i,hi⟩ := hu
    refine ⟨i,hi,?_⟩
    intro X hx
    have hlt := hs X hx
    have h0 := card_pos.mpr (hc.1 _ (mem_erase.mp hx).2).2.1
    omega
  obtain ⟨Y,hy,ey⟩ := hc.at_rank (n := U.card - 1) (by omega) (by omega)
  obtain ⟨i,hi,hiy⟩ := exists_mem_notMem_of_card_lt_card
    (show (supp Y).card < U.card by omega)
  refine ⟨i,hi,?_⟩
  intro X hx hix
  have hlt := hs X hx
  exact hiy ((hc.monotone (mem_erase.mp hx).2 hy (by omega)).support hix)

theorem chamber_erase (hu : U.Nonempty) (h : C ∈ chamber U P) :
    ∃ i ∈ U, C.erase (apex U P) ∈ chamber (U.erase i) P := by
  obtain ⟨hc,hp⟩ := mem_chamber.mp h
  obtain ⟨i,hi,miss⟩ := omitted hu h
  have hs (X) (hx : X ∈ C.erase (apex U P)) : supp X ⊆ U.erase i :=
    subset_erase.mpr ⟨(hc.1 X (mem_erase.mp hx).2).2.2, miss X hx⟩
  refine ⟨i,hi,mem_chamber.mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · intro X hx
    have hh := hc.1 X (mem_erase.mp hx).2
    exact ⟨hh.1, hh.2.1, hs X hx⟩
  · exact fun X hx Y hy => hc.2.1 X (mem_erase.mp hx).2 Y (mem_erase.mp hy).2
  · rw [card_erase_of_mem (mem_apex hu h), card_erase_of_mem hi, hc.2.2]
  · exact fun X hx => apex_restrict (hp X (mem_erase.mp hx).2) (hs X hx)

private theorem omitted_unique {i j : α} (_hi : i ∈ U) (hj : j ∈ U)
    (h : C ∈ chamber (U.erase i) P) (k : C ∈ chamber (U.erase j) P) : i = j := by
  by_contra hne
  have hm : j ∈ U.erase i := mem_erase.mpr ⟨Ne.symm hne,hj⟩
  obtain ⟨X,hx,e⟩ := (mem_chamber.mp h).1.top ⟨j,hm⟩
  have hs := ((mem_chamber.mp k).1.1 _ hx).2.2
  rw [e] at hs
  exact notMem_erase j U (hs hm)

/-- Decompose by the coordinate missing just before the largest face. -/
theorem chamber_sum (hu : U.Nonempty) (P : Finset α) (f : Finset (Face α) → F) :
    (∑ C ∈ chamber U P, f C) =
      ∑ i ∈ U, ∑ C ∈ chamber (U.erase i) P, f (insert (apex U P) C) := by
  symm
  rw [sum_sigma' U (fun i => chamber (U.erase i) P) (fun _ C => f (insert (apex U P) C))]
  apply sum_bij (fun p _ => insert (apex U P) p.2)
  · intro p hp
    exact chamber_insert (mem_sigma.mp hp).1 (mem_sigma.mp hp).2
  · rintro ⟨i,C⟩ hi ⟨j,D⟩ hj he
    obtain ⟨hi,hc⟩ := mem_sigma.mp hi
    obtain ⟨hj,hd⟩ := mem_sigma.mp hj
    have e := congrArg (fun s => s.erase (apex U P)) he
    dsimp at e
    rw [erase_insert (apex_not_below hi hc), erase_insert (apex_not_below hj hd)] at e
    change C = D at e
    subst D
    have eij : i = j := omitted_unique hi hj hc hd
    subst j
    rfl
  · intro C h
    obtain ⟨i,hi,hc⟩ := chamber_erase hu h
    exact ⟨⟨i,_⟩,mem_sigma.mpr ⟨hi,hc⟩, insert_erase (mem_apex hu h)⟩
  · exact fun _ _ => rfl

def boundary (f : Finset (Face α) → F) (C : Finset (Face α)) : F :=
  ∑ X ∈ C, f (C.erase X)

theorem boundary_insert (f : Finset (Face α) → F) (hx : X ∉ C) :
    boundary f (insert X C) = f C + boundary (fun D => f (insert X D)) C := by
  unfold boundary
  rw [sum_insert hx, erase_insert hx]
  congr 1
  apply sum_congr rfl
  intro Y hy
  have hne : Y ≠ X := fun e => hx (e ▸ hy)
  rw [erase_insert_of_ne hne.symm]

private theorem double_cancel (U : Finset α) (f : Finset α → F) :
    (∑ i ∈ U, ∑ j ∈ U.erase i, f ((U.erase i).erase j)) = 0 := by
  rw [sum_sigma' U (fun i => U.erase i) (fun i j => f ((U.erase i).erase j))]
  refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p _
    change f ((U.erase p.1).erase p.2) + f ((U.erase p.2).erase p.1) = 0
    rw [erase_right_comm, CharTwo.add_self_eq_zero]
  · intro p hp _ e
    exact (mem_erase.mp (mem_sigma.mp hp).2).1 (congrArg Sigma.fst e)
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_sigma.mp hp
    obtain ⟨hne,h2⟩ := mem_erase.mp h2
    exact mem_sigma.mpr ⟨h2, mem_erase.mpr ⟨Ne.symm hne, h1⟩⟩
  · intro p _
    rfl

/-- Deleting an interior rank is counted twice. Only the maximal
face deletions survive in characteristic two. -/
theorem chamber_boundary (U P : Finset α) (f : Finset (Face α) → F) :
    (∑ C ∈ chamber U P, boundary f C) =
      ∑ i ∈ U, ∑ C ∈ chamber (U.erase i) P, f C := by
  induction U using Finset.strongInductionOn generalizing f with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hu
    · rw [sum_empty]
      apply sum_eq_zero
      intro C hc
      have he := (mem_chamber.mp hc).1.2.2
      have h0 : C = ∅ := card_eq_zero.mp he
      simp [h0, boundary]
    rw [chamber_sum hu]
    let g : Finset (Face α) → F := fun C => f (insert (apex U P) C)
    calc
      _ = ∑ i ∈ U, ((∑ C ∈ chamber (U.erase i) P, f C) +
        ∑ j ∈ U.erase i, ∑ C ∈ chamber ((U.erase i).erase j) P, g C) := by
          apply sum_congr rfl
          intro i hi
          rw [← ih (U.erase i) (erase_ssubset hi) g, ← sum_add_distrib]
          apply sum_congr rfl
          intro C hc
          exact boundary_insert f (apex_not_below hi hc)
      _ = _ := by
          rw [sum_add_distrib, double_cancel U (fun W => ∑ C ∈ chamber W P, g C), add_zero]

end Fan


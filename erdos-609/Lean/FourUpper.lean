import FourBase

/-! Counting and local charts in the four-colour odd-girth problem.
The structural assertion is proved in the external part of the development.
-/

namespace FourColours
open Finset
open scoped Classical

/-- Every colour lacking a cycle chart has ≤33 edges and support size ≥10. -/
def StructureInput : Prop :=
  ∀ E : Graph, large E → chart E ∨ (volume E ≤ 66 ∧
    ∀ S : Finset V, (∀ v w, E v w → v ∈ S) → 10 ≤ #S)

theorem local_chart (hg : StructureInput) {S : Finset V} (hs : #S = 9)
    {E : Graph} (he : large E) :
    ∃ X : V → Z, ∀ v ∈ S, ∀ w ∈ S, E v w → contact (X v) (X w) := by
  let F : Graph := fun v w => E v w ∧ v ∈ S ∧ w ∈ S
  have hf : large F := by
    refine ⟨fun v w h => ⟨he.1 v w h.1,h.2.2,h.2.1⟩, fun v h => he.2.1 v h.1, ?_⟩
    rintro n hn ⟨f,h0,hf⟩
    exact he.2.2 n hn ⟨f,h0,fun i hi => (hf i hi).1⟩
  rcases hg F hf with ⟨X,h⟩ | ⟨_,h⟩
  · exact ⟨X, fun v hv w hw hvw => h v w ⟨hvw,hv,hw⟩⟩
  · have := h S fun _ _ e => e.2.1
    omega

theorem lost (X : V → Z) {S : Finset V} {q : ℕ}
    (hq : 2*q < #S) (hl : #(S.image X) < 9) :
    ∃ T ⊆ S, #T = q+1 ∧ ∀ v ∈ T, ∀ w ∈ T, ¬ contact (X v) (X w) := by
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card
    (s:=S.image X) (t:=(univ : Finset Z)) (by simpa only [card_fin] using hl)
  let B (i j : Z) := j ∈ ({i+1,i+3,i+5,i+7} : Finset Z)
  have proj : ∀ i j k : Z, j ≠ i → k ≠ i → contact j k → ¬(B i j ↔ B i k) := by
    unfold contact B
    decide +kernel
  have ha' (v : V) (hv : v ∈ S) : X v ≠ a := fun h => ha (mem_image.mpr ⟨v,hv,h⟩)
  have hh := card_filter_add_card_filter_not (s:=S) (fun v => B a (X v))
  by_cases big : q+1 ≤ #(S.filter fun v => B a (X v))
  · obtain ⟨T,hT,ct⟩ := exists_subset_card_eq big
    refine ⟨T, Subset.trans hT (filter_subset _ _), ct, ?_⟩
    intro v hv w hw h
    rcases mem_filter.mp (hT hv) with ⟨sv,xv⟩
    rcases mem_filter.mp (hT hw) with ⟨sw,xw⟩
    exact proj a _ _ (ha' _ sv) (ha' _ sw) h (iff_of_true xv xw)
  · have ht : q+1 ≤ #(S.filter fun v => ¬ B a (X v)) := by omega
    obtain ⟨T,hT,ct⟩ := exists_subset_card_eq ht
    refine ⟨T, Subset.trans hT (filter_subset _ _), ct, ?_⟩
    intro v hv w hw h
    rcases mem_filter.mp (hT hv) with ⟨sv,xv⟩
    rcases mem_filter.mp (hT hw) with ⟨sw,xw⟩
    exact proj a _ _ (ha' _ sv) (ha' _ sw) h (iff_of_false xv xw)

private theorem inj_chart {X Y W : V → Z} {S : Finset V} (hs : #S = 9)
    (h : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → contact (X v) (X w) ∨
      contact (Y v) (Y w) ∨ contact (W v) (W w)) :
    Set.InjOn X ↑S := by
  rw [← card_image_iff]
  have hx : #(S.image X) ≤ #S := card_image_le
  by_contra hne
  obtain ⟨A,hA,ca,ea⟩ := lost X (q:=4) (S:=S) (by omega) (by omega)
  obtain ⟨B,hB,cb,eb⟩ := lost Y (q:=2) (S:=A) (by omega)
    ((card_image_le).trans_lt (by omega))
  obtain ⟨C,hC,cc,ec⟩ := lost W (q:=1) (S:=B) (by omega)
    ((card_image_le).trans_lt (by omega))
  obtain ⟨v,hv,w,hw,ne⟩ := one_lt_card.mp (show 1 < #C by omega)
  have ha := h v (hA (hB (hC hv))) w (hA (hB (hC hw))) ne
  exact (ha.resolve_left (ea v (hB (hC hv)) w (hB (hC hw)))).elim
    (eb v (hC hv) w (hC hw)) (ec v hv w hw)

theorem bound_small {A B C D : Graph} (hg : StructureInput)
    (ha : large A) (hb : large B) (hc : large C) (h : covers A B C D) : small D := by
  intro L hL
  by_contra hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq (show 9 ≤ #L by omega)
  obtain ⟨X,hx⟩ := local_chart hg hs ha
  obtain ⟨Y,hy⟩ := local_chart hg hs hb
  obtain ⟨W,hw⟩ := local_chart hg hs hc
  have g (v) (hv : v ∈ S) (w) (hw' : w ∈ S) (hvw : v ≠ w) :
      contact (X v) (X w) ∨ contact (Y v) (Y w) ∨ contact (W v) (W w) := by
    rcases h v w hvw with e|e|e|e
    · exact Or.inl (hx v hv w hw' e)
    · exact Or.inr (Or.inl (hy v hv w hw' e))
    · exact Or.inr (Or.inr (hw v hv w hw' e))
    · exact (hL v (hS hv) w (hS hw') e).elim
  have uX := inj_chart hs g
  have uY := inj_chart (X:=Y) (Y:=X) (W:=W) hs fun v hv w hw' ne => by
    have := g v hv w hw' ne
    tauto
  have uW := inj_chart (X:=W) (Y:=X) (W:=Y) hs fun v hv w hw' ne => by
    have := g v hv w hw' ne
    tauto
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #S by omega)
  let N (x : V → Z) := S.filter (fun w => contact (x v) (x w))
  have bound (x) (hu : Set.InjOn x ↑S) : #(N x) ≤ 2 := by
    have map : Set.MapsTo x ↑(N x) ↑({x v+1,x v+8} : Finset Z) := by
      intro w hw'
      rcases (mem_filter.mp hw').2 with a|a
      · exact mem_insert.mpr (Or.inl a)
      · exact mem_insert_of_mem (mem_singleton.mpr a)
    exact (card_le_card_of_injOn x map (hu.mono (by
      exact fun _ h' => (mem_filter.mp h').1))).trans
        ((show ∀ i : Z, #({i+1,i+8} : Finset Z) ≤ 2 by decide +kernel) (x v))
  have sub : S.erase v ⊆ N X ∪ N Y ∪ N W := by
    intro w hw'
    obtain ⟨a,b⟩ := mem_erase.mp hw'
    rcases g v hv w b (Ne.symm a) with e|e|e
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨b,e⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨b,e⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨b,e⟩)
  have hh := (card_le_card sub).trans (card_union_le _ _)
  have hxy := card_union_le (N X) (N Y)
  have ax := bound X uX
  have ay := bound Y uY
  have aw := bound W uW
  rw [card_erase_of_mem hv] at hh
  omega

theorem degrees {A B C D : Graph} (h : covers A B C D) (v : V) :
    16 ≤ deg A v + deg B v + deg C v + deg D v := by
  have sub : univ.erase v ⊆ nbr A v ∪ nbr B v ∪ nbr C v ∪ nbr D v := by
    intro w hw
    have hh := h v w (Ne.symm (mem_erase.mp hw).1)
    simp only [mem_union, nbr, mem_filter, mem_univ, true_and]
    tauto
  have h1 := (card_le_card sub).trans (card_union_le _ _)
  have h2 := card_union_le (nbr A v ∪ nbr B v) (nbr C v)
  have h3 := card_union_le (nbr A v) (nbr B v)
  rw [card_erase_of_mem (mem_univ v), card_fin] at h1
  unfold deg
  omega

theorem mass {A B C D : Graph} (h : covers A B C D) :
    272 ≤ volume A + volume B + volume C + volume D := by
  have hs := sum_le_sum (s:=univ) (fun v _ => degrees h v)
  simpa only [sum_add_distrib, sum_const, card_fin, smul_eq_mul, volume] using hs

abbrev Colouring := V → V → Fin 4
def colour (c : Colouring) (i : Fin 4) : Graph := fun v w => v ≠ w ∧ c v w = i
def undirected (c : Colouring) : Prop := ∀ v w, c v w = c w v

end FourColours


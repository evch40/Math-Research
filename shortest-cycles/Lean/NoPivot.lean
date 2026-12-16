import BoundaryFrame

/-!
# End of the five-cycle transport argument

Among the vertices avoiding i and j, every incoming sign at a fixed
vertex is the same. It even agrees across any two vertices meeting
in b points. Three such steps link the ends of a disjoint edge.
-/

open Finset
namespace Shortest.Boundary
variable {α : Type*} [LinearOrder α] {L A B Z Z' : Finset α}
  {b : ℕ} {i j : α} {D : Finset α → Finset α → Prop} {p : Prop}

private def pivot (L A B : Finset α) (i j : α) :=
  insert i (insert j (L \ (A ∪ B)))

private theorem link (h : Arena L b D i j) (hb : 1 ≤ b)
    (hp : ∀ S W : Finset α, S ∈ L.powersetCard (2*b) → W ∈ L.powersetCard (2*b+1) →
      Disjoint S W → Hue D i j S W p)
    (ha : A ∈ L.powersetCard (2*b+1)) (hc : B ∈ L.powersetCard (2*b+1))
    (hz : Z ∈ L.powersetCard (2*b+1)) (ab : (A ∩ B).card = b)
    (zb : Disjoint Z B) (az : A \ B ⊆ Z) :
    (D (pivot L A B i j) A ↔ D (pivot L A B i j) B) ∧
      (D Z B ↔ D (pivot L A B i j) B) := by
  obtain ⟨as',ac⟩ := mem_powersetCard.mp ha
  obtain ⟨bs,bc⟩ := mem_powersetCard.mp hc
  obtain ⟨zs,zc⟩ := mem_powersetCard.mp hz
  have ij : i ∉ insert j L := by simp only [mem_insert]; exact not_or.mpr ⟨h.ij,h.ni⟩
  have sl : L \ (A ∪ B) ⊆ L := sdiff_subset
  have hw : pivot L A B i j ∈ (insert i (insert j L)).powersetCard (2*b+1) := by
    refine mem_powersetCard.mpr ⟨insert_subset_insert i (insert_subset_insert j sl),?_⟩
    have cj : j ∉ L \ (A ∪ B) := fun x => h.nj (sl x)
    have ci : i ∉ insert j (L \ (A ∪ B)) := fun x => ij (insert_subset_insert j sl x)
    have c := card_union_add_card_inter A B
    rw [pivot,card_insert_of_notMem ci,card_insert_of_notMem cj,
        card_sdiff_of_subset (union_subset as' bs),h.size]
    omega
  have wi : Disjoint (pivot L A B i j) (A ∪ B) := by
    rw [pivot,disjoint_insert_left,disjoint_insert_left]
    exact ⟨fun y => h.ni (union_subset as' bs y),
      fun y => h.nj (union_subset as' bs y),sdiff_disjoint⟩
  have room : 2*b ≤ (L \ (A ∪ Z)).card := by
    have ap := card_le_card (show A \ B ⊆ A ∩ Z from subset_inter sdiff_subset az)
    have a := card_sdiff_add_card_inter A B
    have c := card_union_add_card_inter A Z
    rw [card_sdiff_of_subset (union_subset as' zs),h.size]
    omega
  obtain ⟨S,ss,cs⟩ := exists_subset_card_eq room
  obtain ⟨su,ds⟩ := Finset.subset_sdiff.mp ss
  have hs := mem_powersetCard.mpr (show S ⊆ L ∧ S.card = 2*b from ⟨su,cs⟩)
  obtain ⟨sa,sz⟩ := disjoint_union_right.mp ds
  obtain ⟨wa,wb⟩ := disjoint_union_right.mp wi
  exact h.pair hw ha hz hc hs wa zb wb.symm sa sz (hp S A hs ha sa) (hp S Z hs hz sz)

/-- At B the direction is independent of its disjoint partner. -/
private theorem uniform (h : Arena L b D i j) (hb : 1 ≤ b)
    (hp : ∀ S W : Finset α, S ∈ L.powersetCard (2*b) → W ∈ L.powersetCard (2*b+1) →
      Disjoint S W → Hue D i j S W p)
    (hc : B ∈ L.powersetCard (2*b+1))
    (hz : Z ∈ L.powersetCard (2*b+1)) (hz' : Z' ∈ L.powersetCard (2*b+1))
    (zb : Disjoint Z B) (zb' : Disjoint Z' B) :
    D Z B ↔ D Z' B := by
  obtain ⟨bs,bc⟩ := mem_powersetCard.mp hc
  obtain ⟨zs,zc⟩ := mem_powersetCard.mp hz
  obtain ⟨zs',zc'⟩ := mem_powersetCard.mp hz'
  have room : b+1 ≤ (Z ∩ Z').card := by
    have l := card_le_card (show Z ∪ Z' ⊆ L \ B from Finset.subset_sdiff.mpr
      ⟨union_subset zs zs',disjoint_union_left.mpr ⟨zb,zb'⟩⟩)
    rw [card_sdiff_of_subset bs,h.size] at l
    have r := card_union_add_card_inter Z Z'
    omega
  obtain ⟨F,hf,cf⟩ := exists_subset_card_eq room
  obtain ⟨G,hg,cg⟩ := exists_subset_card_eq (show b ≤ B.card by omega)
  have fz := hf.trans (show Z ∩ Z' ⊆ Z from inter_subset_left)
  have fz' := hf.trans (show Z ∩ Z' ⊆ Z' from inter_subset_right)
  have fb := Disjoint.mono_left fz zb
  have ha : F ∪ G ∈ L.powersetCard (2*b+1) := by
    refine mem_powersetCard.mpr ⟨union_subset (fz.trans zs) (hg.trans bs),?_⟩
    rw [card_union_of_disjoint (Disjoint.mono_right hg fb),cf,cg]
    omega
  have eq : (F ∪ G) ∩ B = G := by
    rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp fb,
        empty_union,inter_eq_left.mpr hg]
  have f : (F ∪ G) \ B ⊆ F := by
    intro y hy
    obtain ⟨u,v⟩ := mem_sdiff.mp hy
    exact (mem_union.mp u).resolve_right fun z => v (hg z)
  have q := link h hb hp ha hc hz (by rw [eq,cg]) zb (f.trans fz)
  have q' := link h hb hp ha hc hz' (by rw [eq,cg]) zb' (f.trans fz')
  exact q.2.trans q'.2.symm

private def colour (L : Finset α) (b : ℕ) (D : Finset α → Finset α → Prop) (B : Finset α) :=
  ∃ Z ∈ L.powersetCard (2*b+1), Disjoint Z B ∧ D Z B

private theorem colour_at (h : Arena L b D i j) (hb : 1 ≤ b)
    (hp : ∀ S W : Finset α, S ∈ L.powersetCard (2*b) → W ∈ L.powersetCard (2*b+1) →
      Disjoint S W → Hue D i j S W p)
    (hc : B ∈ L.powersetCard (2*b+1))
    (hz : Z ∈ L.powersetCard (2*b+1)) (zb : Disjoint Z B) :
    colour L b D B ↔ D Z B := by
  refine ⟨?_,fun z => ⟨Z,hz,zb,z⟩⟩
  rintro ⟨Y,hy,yb,r⟩
  exact (uniform h hb hp hc hy hz yb zb).mp r

private theorem from_pivot (h : Arena L b D i j) (hb : 1 ≤ b)
    (hp : ∀ S W : Finset α, S ∈ L.powersetCard (2*b) → W ∈ L.powersetCard (2*b+1) →
      Disjoint S W → Hue D i j S W p)
    (ha : A ∈ L.powersetCard (2*b+1)) (hc : B ∈ L.powersetCard (2*b+1))
    (ab : (A ∩ B).card = b) :
    (D (pivot L A B i j) A ↔ D (pivot L A B i j) B) ∧
    (colour L b D B ↔ D (pivot L A B i j) B) := by
  obtain ⟨bs,bc⟩ := mem_powersetCard.mp hc
  obtain ⟨as',ac⟩ := mem_powersetCard.mp ha
  have room : 2*b+1 ≤ (L \ B).card := by rw [card_sdiff_of_subset bs,h.size]; omega
  obtain ⟨Z,az,sz,cz⟩ := exists_subsuperset_card_eq
    (Finset.sdiff_subset_sdiff as' (Subset.refl B))
    ((card_le_card sdiff_subset).trans ac.le) room
  obtain ⟨zs,zb⟩ := Finset.subset_sdiff.mp sz
  have hz := mem_powersetCard.mpr (show Z ⊆ L ∧ Z.card = 2*b+1 from ⟨zs,cz⟩)
  have r := link h hb hp ha hc hz ab zb az
  exact ⟨r.1,(colour_at h hb hp hc hz zb).trans r.2⟩

private theorem agree (h : Arena L b D i j) (hb : 1 ≤ b)
    (hp : ∀ S W : Finset α, S ∈ L.powersetCard (2*b) → W ∈ L.powersetCard (2*b+1) →
      Disjoint S W → Hue D i j S W p)
    (ha : A ∈ L.powersetCard (2*b+1)) (hc : B ∈ L.powersetCard (2*b+1))
    (ab : (A ∩ B).card = b) : colour L b D A ↔ colour L b D B := by
  have r := from_pivot h hb hp ha hc ab
  have s := (from_pivot h hb hp hc ha (by rw [inter_comm,ab])).2
  have e : pivot L B A i j = pivot L A B i j := by unfold pivot; rw [union_comm]
  rw [e] at s
  exact s.trans (r.1.trans r.2.symm)

/-- Opposite directions at the two pivots would imply the same colour
at both ends of every disjoint edge, contradicting orientation. -/
theorem no_pivot (h : Arena L b D i j) (hb : 1 ≤ b)
    (hp : ∀ S W : Finset α, S ∈ L.powersetCard (2*b) → W ∈ L.powersetCard (2*b+1) →
      Disjoint S W → Hue D i j S W p) : False := by
  have cl := h.size
  obtain ⟨B,bs,bc⟩ := exists_subset_card_eq (show 2*b+1 ≤ L.card by omega)
  obtain ⟨Z,zs',zc⟩ := exists_subset_card_eq (show 2*b+1 ≤ (L \ B).card by
    rw [card_sdiff_of_subset bs]; omega)
  obtain ⟨zs,zb⟩ := Finset.subset_sdiff.mp zs'
  have hB : B ∈ L.powersetCard (2*b+1) := mem_powersetCard.mpr ⟨bs,bc⟩
  have hZ : Z ∈ L.powersetCard (2*b+1) := mem_powersetCard.mpr ⟨zs,zc⟩
  obtain ⟨K,ks,kc⟩ := exists_subset_card_eq (show b ≤ B.card by omega)
  obtain ⟨P,ps,pc⟩ := exists_subset_card_eq (show b+1 ≤ Z.card by omega)
  obtain ⟨Q,qs,qc⟩ := exists_subset_card_eq (show b ≤ P.card by omega)
  let M := B \ K
  have ms : M ⊆ B := sdiff_subset
  have mc : M.card = b+1 := by unfold M; rw [card_sdiff_of_subset ks]; omega
  have kp := Disjoint.mono ks ps zb.symm
  have mq := Disjoint.mono ms (qs.trans ps) zb.symm
  have h1 : K ∪ P ∈ L.powersetCard (2*b+1) := by
    refine mem_powersetCard.mpr ⟨union_subset (ks.trans bs) (ps.trans zs),?_⟩
    rw [card_union_of_disjoint kp,kc,pc]; omega
  have h2 : M ∪ Q ∈ L.powersetCard (2*b+1) := by
    refine mem_powersetCard.mpr ⟨union_subset (ms.trans bs) (qs.trans (ps.trans zs)),?_⟩
    rw [card_union_of_disjoint mq,mc,qc]; omega
  have p1 := agree h hb hp hB h1 (by
    rw [inter_union_distrib_left, inter_eq_right.mpr ks,
      disjoint_iff_inter_eq_empty.mp (Disjoint.mono_right ps zb.symm),union_empty,kc])
  have p2 := agree h hb hp h1 h2 (by
    have km : Disjoint K M := disjoint_sdiff
    have dm := disjoint_union_left.mpr ⟨km, Disjoint.mono ps ms zb⟩
    rw [inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp dm,
      empty_union, inter_eq_right.mpr (qs.trans subset_union_right),qc])
  have p3 := agree h hb hp h2 hZ (by
    rw [union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left ms zb.symm),
      empty_union, inter_eq_left.mpr (qs.trans ps),qc])
  have same := (colour_at h hb hp hB hZ zb).symm.trans
    (p1.trans (p2.trans (p3.trans (colour_at h hb hp hZ hB zb.symm))))
  exact iff_not_self (same.symm.trans (h.flip hZ hB zb))

#print axioms no_pivot
end Shortest.Boundary

import BoundaryFrame

/-! Transport of a simultaneous switch around the five-cycle boundary. -/

open Finset Caps
namespace Shortest.Boundary
variable {α : Type*} [LinearOrder α] {L P Q T E A B W S Z : Finset α}
  {b : ℕ} {i j : α} {D : Finset α → Finset α → Prop} {p q : Prop}

local macro "frules" : tactic =>
  `(tactic| (simp only [Rem, Finset.disjoint_left, Finset.subset_iff, Finset.mem_union,
    Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton,
    Finset.mem_erase] at *; grind only))


private theorem through (a : Arena L b D i j) (h : Blocks L b P Q T)
    (he : E ∈ (L \ (P ∪ Q ∪ T)).powersetCard b)
    {z u v : α} (hz : z ∈ insert i (insert j L)) (hu : u ∈ insert i (insert j L))
    (hv : v ∈ insert i (insert j L)) (zn : z ∉ L) (un : u ∉ L) (vn : v ∉ L)
    (uv : u ≠ v)
    (hm : D (insert z (Q ∪ T)) (Rem L P Q T) ↔ ¬D (insert u (P ∪ T)) (Rem L P Q T)) :
    (D (insert z (Q ∪ T)) (Rem L E T Q) ↔ D (insert z (Q ∪ T)) (Rem L P Q T)) ∧
    (D (insert v (E ∪ Q)) (Rem L E T Q) ↔ D (insert z (Q ∪ T)) (Rem L P Q T)) := by
  have h' := fresh h he
  have ls : L ⊆ insert i (insert j L) := (subset_insert j L).trans (subset_insert _ _)
  have aw := remSize a.size h
  have ax := remSize a.size h'
  rcases h with ⟨pm,qm,tm,pq,pt,qt⟩
  obtain ⟨ps,-⟩ := mem_powersetCard.mp pm
  obtain ⟨qs,-⟩ := mem_powersetCard.mp qm
  obtain ⟨ts,-⟩ := mem_powersetCard.mp tm
  obtain ⟨es,-⟩ := mem_powersetCard.mp he
  have am := addPair zn hz ls qm tm qt
  have zm := addPair vn hv ls h'.1 qm h'.2.2.2.2.1
  have bm := addPair un hu ls pm tm pt
  refine a.edge aw ax am zm bm ?_ ?_ ?_ ?_ ?_ hm
  · frules
  · frules
  · frules
  · frules
  · frules

theorem carry (a : Arena L b D i j) (h : Blocks L b P Q T)
    (he : E ∈ (L \ (P ∪ Q ∪ T)).powersetCard b)
    (m : Two L D i j P Q T p q) :
    Two L D i j E T Q p q := by
  have hi : i ∈ insert i (insert j L) := mem_insert_self _ _
  have hj : j ∈ insert i (insert j L) := mem_insert_of_mem (mem_insert_self _ _)
  have ii := through a h he hi hi hj a.ni a.ni a.nj a.ij
  have ij := through a h he hi hj hi a.ni a.nj a.ni a.ij.symm
  have ji := through a h he hj hi hj a.nj a.ni a.nj a.ij
  have jj := through a h he hj hj hi a.nj a.nj a.ni a.ij.symm
  unfold Two Hue at *
  rw [union_comm T Q]
  unfold Rem at *
  grind only

theorem twin (a : Arena L b D i j) (h : Blocks L b P Q T)
    (m : Two L D i j P Q T p q) :
    Two L D i j P T Q p q := by
  have cap : 5*b ≤ L.card := by rw [a.size]; omega
  obtain ⟨E₁,e₁,-,-⟩ := spare cap h h.1
  have h₁ := fresh h e₁
  obtain ⟨E₂,e₂,ep,-⟩ := spare cap h₁ h.1
  have h₂ := fresh h₁ e₂
  have s := mem_powersetCard.mp h.1
  have e₃ : P ∈ (L \ (E₂ ∪ Q ∪ T)).powersetCard b :=
    mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨s.1,
      disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨ep.symm,h.2.2.2.1⟩,
        h.2.2.2.2.1⟩⟩,s.2⟩
  exact carry a h₂ e₃ (carry a h₁ e₂ (carry a h e₁ m))

def Uniform (L : Finset α) (D : Finset α → Finset α → Prop) (i j : α) (p : Prop)
    (P Q T : Finset α) : Prop :=
  Two L D i j P Q T p p ∧ Hue D i j (P ∪ Q) (Rem L P Q T) p

theorem synchronize (a : Arena L b D i j) (h : Blocks L b P Q T)
    (m : Two L D i j P Q T p q) :
    Uniform L D i j p P Q T := by
  have m' : Two L D i j Q P T q p := by
    unfold Two Rem
    rw [union_comm Q P]
    exact ⟨m.2,m.1⟩
  have u := twin a h m
  have v := twin a h.swap m'
  have eq : p ↔ q := by
    have hu := u.2.1
    have hv := v.2.1
    simp only [Rem, union_comm, union_left_comm] at hu hv
    exact hv.symm.trans hu
  rw [← propext eq] at u m
  refine ⟨m,?_⟩
  have hu := u.2
  unfold Rem at *
  rw [union_assoc P T Q, union_comm T Q, ← union_assoc P Q T] at hu
  exact hu

theorem all_triples (a : Arena L b D i j) (h : Blocks L b P Q T)
    (m : Two L D i j P Q T p q) :
    ∀ A B C, Blocks L b A B C → Uniform L D i j p A B C := by
  refine spread (by rw [a.size]; omega) ?_ ?_ ?_ h (synchronize a h m)
  · intro X Y Z hy
    simp only [Uniform,Two,Rem,union_comm,union_left_comm] at hy ⊢
    grind only
  · intro X Y Z hy
    simp only [Uniform,Two,Rem,union_comm,union_left_comm] at hy ⊢
    grind only
  · intro X Y Z E hx hy he
    have u := synchronize a (fresh hx he) (carry a hx he hy.1)
    simp only [Uniform,Two,Rem,union_comm,union_left_comm] at u ⊢
    grind only

theorem pivots (a : Arena L b D i j) (h : Blocks L b P Q T)
    (m : Two L D i j P Q T p q) :
    ∀ S W : Finset α, S ∈ L.powersetCard (2*b) → W ∈ L.powersetCard (2*b+1) →
      Disjoint S W → Hue D i j S W p := by
  intro S W hs hw sw
  obtain ⟨ss,cs⟩ := mem_powersetCard.mp hs
  obtain ⟨ws,cw⟩ := mem_powersetCard.mp hw
  obtain ⟨B,bs,cb⟩ := exists_subset_card_eq (show b ≤ S.card by omega)
  let C := S \ B
  let A := L \ (S ∪ W)
  have hb : Blocks L b A B C := by
    refine ⟨mem_powersetCard.mpr ⟨sdiff_subset,?_⟩,
      mem_powersetCard.mpr ⟨bs.trans ss,cb⟩,mem_powersetCard.mpr ⟨sdiff_subset.trans ss,?_⟩,
      ?_,?_,disjoint_sdiff⟩
    · rw [show A = L \ (S ∪ W) from rfl,card_sdiff_of_subset (union_subset ss ws),
        card_union_of_disjoint sw,cs,cw,a.size]
      omega
    · rw [show C = S \ B from rfl,card_sdiff_of_subset bs,cs,cb]
      omega
    · exact Disjoint.mono_right (bs.trans subset_union_left) sdiff_disjoint
    · exact Disjoint.mono_right (sdiff_subset.trans subset_union_left) sdiff_disjoint
  have hBC : B ∪ C = S := union_sdiff_of_subset bs
  have hv := (all_triples a h m A B C hb).1.1
  have hw' : Rem L A B C = W := by
    unfold Rem A
    rw [union_assoc,hBC]
    ext; frules
  rwa [hw',hBC] at hv

end Shortest.Boundary

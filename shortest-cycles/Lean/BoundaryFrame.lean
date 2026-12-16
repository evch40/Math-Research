import Blocks

/-! Local five-cycle rules and notation for the three-block transport.
Here b=d−1, so k=2b+1.  L omits the two distinguished elements. -/

open Finset Caps
namespace Shortest.Boundary

variable {α : Type*} [LinearOrder α] {L P Q T E A B W S Z : Finset α}
  {b : ℕ} {i j : α} {D : Finset α → Finset α → Prop} {p q : Prop}

def Hue (D : Finset α → Finset α → Prop) (i j : α) (S W : Finset α) (p : Prop) : Prop :=
  (D (insert i S) W ↔ p) ∧ (D (insert j S) W ↔ ¬p)

def Rem (L P Q T : Finset α) := L \ (P ∪ Q ∪ T)

def Two (L : Finset α) (D : Finset α → Finset α → Prop) (i j : α)
    (P Q T : Finset α) (p q : Prop) : Prop :=
  Hue D i j (Q ∪ T) (Rem L P Q T) p ∧ Hue D i j (P ∪ T) (Rem L P Q T) q

/-- The two implications of the five-cycle test needed in this file.
The last rule uses X = S + i and X' = S + j on the same four remaining vertices. -/
structure Arena (L : Finset α) (b : ℕ) (D : Finset α → Finset α → Prop) (i j : α) : Prop where
  size : L.card = 5*b+1
  ni : i ∉ L
  nj : j ∉ L
  ij : i ≠ j
  flip : ∀ {A B : Finset α}, A ∈ L.powersetCard (2*b+1) → B ∈ L.powersetCard (2*b+1) →
    Disjoint A B → (D A B ↔ ¬D B A)
  edge : ∀ {W A X Z B : Finset α},
    W ∈ L.powersetCard (2*b+1) → X ∈ L.powersetCard (2*b+1) →
    A ∈ (insert i (insert j L)).powersetCard (2*b+1) →
    Z ∈ (insert i (insert j L)).powersetCard (2*b+1) →
    B ∈ (insert i (insert j L)).powersetCard (2*b+1) →
    Disjoint W A → Disjoint A X → Disjoint X Z → Disjoint Z B → Disjoint B W →
    (D A W ↔ ¬D B W) → (D A X ↔ D A W) ∧ (D Z X ↔ D A W)
  pair : ∀ {W A S Z B : Finset α} {p : Prop},
    W ∈ (insert i (insert j L)).powersetCard (2*b+1) →
    A ∈ L.powersetCard (2*b+1) → Z ∈ L.powersetCard (2*b+1) →
    B ∈ L.powersetCard (2*b+1) → S ∈ L.powersetCard (2*b) →
    Disjoint W A → Disjoint Z B → Disjoint B W → Disjoint S A → Disjoint S Z →
    Hue D i j S A p → Hue D i j S Z p → (D W A ↔ D W B) ∧ (D Z B ↔ D W B)

theorem remSize (hl : L.card = 5*b+1) (h : Blocks L b P Q T) :
    Rem L P Q T ∈ L.powersetCard (2*b+1) := by
  rcases h with ⟨hp,hq,ht,pq,pt,qt⟩
  obtain ⟨ps,pc⟩ := mem_powersetCard.mp hp
  obtain ⟨qs,qc⟩ := mem_powersetCard.mp hq
  obtain ⟨ts,tc⟩ := mem_powersetCard.mp ht
  refine mem_powersetCard.mpr ⟨sdiff_subset,?_⟩
  rw [Rem, card_sdiff_of_subset (union_subset (union_subset ps qs) ts),
      card_union_of_disjoint (disjoint_union_left.mpr ⟨pt,qt⟩),
      card_union_of_disjoint pq, hl, pc,qc,tc]
  omega

theorem fresh (h : Blocks L b P Q T)
    (he : E ∈ (L \ (P ∪ Q ∪ T)).powersetCard b) : Blocks L b E T Q := by
  obtain ⟨es,ec⟩ := mem_powersetCard.mp he
  obtain ⟨el,ed⟩ := subset_sdiff.mp es
  obtain ⟨epq,et⟩ := disjoint_union_right.mp ed
  exact ⟨mem_powersetCard.mpr ⟨el,ec⟩,h.2.2.1,h.2.1,et,(disjoint_union_right.mp epq).2,
    h.2.2.2.2.2.symm⟩

theorem addPair (hz : i ∉ L) (hm : i ∈ W) (hs : L ⊆ W)
    (hp : P ∈ L.powersetCard b) (hq : Q ∈ L.powersetCard b) (hd : Disjoint P Q) :
    insert i (P ∪ Q) ∈ W.powersetCard (2*b+1) := by
  obtain ⟨ps,pc⟩ := mem_powersetCard.mp hp
  obtain ⟨qs,qc⟩ := mem_powersetCard.mp hq
  have pq := union_subset ps qs
  refine mem_powersetCard.mpr ⟨insert_subset hm (pq.trans hs),?_⟩
  rw [card_insert_of_notMem (fun hi => hz (pq hi)),card_union_of_disjoint hd,pc,qc]
  omega

end Shortest.Boundary

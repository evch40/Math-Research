import KTail

/-! Adding two elements on each shore after the alternating prefix. -/

open Finset Fan
namespace OddCrown
noncomputable section
variable {α : Type*} [LinearOrder α] {U A B I J : Finset α} {r : ℕ}
    {x h : Finset α → ℕ} {Z W : Face α} {C : Finset (Face α)}

variable {S : Finset α} {i j : α}

/-- The four new elements are partitioned between the shores with one
marked (inserted first) on each side. -/
structure Layout (U : Finset α) (r : ℕ) (I J S B : Finset α) (i j : α) : Prop where
  left : I.card = r
  right : J.card = r
  two : S.card = 2
  two' : B.card = 2
  is : Disjoint I S
  jb : Disjoint J B
  dis : Disjoint (I ∪ S) (J ∪ B)
  all : (I ∪ S) ∪ (J ∪ B) = U
  mi : i ∈ S
  mj : j ∈ B

def success (r : ℕ) (x : Finset α → ℕ) (I J S B : Finset α) (i j : α) : Prop :=
  x (insert i I)+1 < x (insert j J)+1 ∧
  x (insert j J)+1 < peak r x (I ∪ S) ∧ peak r x (I ∪ S) < peak r x (J ∪ B)

def finish (C : Finset (Face α)) (I J S B : Finset α) (i j : α) : Finset (Face α) :=
  insert (I ∪ S,J ∪ B) (insert (I ∪ S,insert j J)
    (insert (insert i I,insert j J) (insert (insert i I,J) C)))

namespace Layout

theorem lp (l : Layout U r I J S B i j) : I ∪ S ⊆ U :=
  l.all ▸ (show I ∪ S ⊆ (I ∪ S) ∪ (J ∪ B) from subset_union_left)

theorem rp (l : Layout U r I J S B i j) : J ∪ B ⊆ U :=
  l.all ▸ (show J ∪ B ⊆ (I ∪ S) ∪ (J ∪ B) from subset_union_right)

theorem ni (l : Layout U r I J S B i j) : i ∉ I := disjoint_right.mp l.is l.mi
theorem nj (l : Layout U r I J S B i j) : j ∉ J := disjoint_right.mp l.jb l.mj
theorem si (l : Layout U r I J S B i j) : insert i I ⊆ I ∪ S :=
  insert_subset (mem_union.mpr (.inr l.mi)) subset_union_left
theorem sj (l : Layout U r I J S B i j) : insert j J ⊆ J ∪ B :=
  insert_subset (mem_union.mpr (.inr l.mj)) subset_union_left

theorem ij (l : Layout U r I J S B i j) : Disjoint I J :=
  l.dis.mono subset_union_left subset_union_left

theorem s0 (l : Layout U r I J S B i j) : (supp (I,J)).card = 2*r := by
  change (I ∪ J).card = _
  rw [card_union_of_disjoint l.ij,l.left,l.right]; omega

theorem s1 (l : Layout U r I J S B i j) : (supp (insert i I,J)).card = 2*r+1 := by
  change (insert i I ∪ J).card = _
  rw [card_union_of_disjoint (l.dis.mono l.si subset_union_left),
    card_insert_of_notMem l.ni,l.left,l.right]; omega

theorem s2 (l : Layout U r I J S B i j) : (supp (insert i I,insert j J)).card = 2*r+2 := by
  change (insert i I ∪ insert j J).card = _
  rw [card_union_of_disjoint (l.dis.mono l.si l.sj),
    card_insert_of_notMem l.ni,card_insert_of_notMem l.nj,l.left,l.right]; omega

theorem s3 (l : Layout U r I J S B i j) : (supp (I ∪ S,insert j J)).card = 2*r+3 := by
  change ((I ∪ S) ∪ insert j J).card = _
  rw [card_union_of_disjoint (l.dis.mono Subset.rfl l.sj),
    card_union_of_disjoint l.is,card_insert_of_notMem l.nj,l.left,l.right,l.two]; omega

theorem s4 (l : Layout U r I J S B i j) : (supp (I ∪ S,J ∪ B)).card = 2*r+4 := by
  change ((I ∪ S) ∪ (J ∪ B)).card = _
  rw [card_union_of_disjoint l.dis,card_union_of_disjoint l.is,
    card_union_of_disjoint l.jb,l.left,l.right,l.two,l.two']; omega

theorem admissible (l : Layout U r I J S B i j) (c : Chain (I ∪ J) r x C)
    (ht : (I,J) ∈ C) (e : success r x I J S B i j) :
    Chain U r x (finish C I J S B i j) := by
  have s₀ := l.s0
  have s₁ := l.s1
  have s₂ := l.s2
  have s₃ := l.s3
  have s₄ := l.s4
  have w₀ : Small r (I,J) := ⟨l.left.le,l.right.le⟩
  have w₁ : ¬ Small r (insert i I,J) := fun h => by have := h.upper; omega
  have w₂ : ¬ Small r (insert i I,insert j J) := fun h => by have := h.upper; omega
  have w₃ : ¬ Small r (I ∪ S,insert j J) := fun h => by have := h.upper; omega
  have w₄ : ¬ Small r (I ∪ S,J ∪ B) := fun h => by have := h.upper; omega
  obtain ⟨e₁,e₂,e₃⟩ := e
  have p := peak_self x (show (insert i I).card = r+1 by rw [card_insert_of_notMem l.ni,l.left])
  have q := peak_self x (show (insert j J).card = r+1 by rw [card_insert_of_notMem l.nj,l.right])
  have t₀ : (label r x (I,J)).1 = 2*r := by simp only [label,ite_eq_left w₀,s₀]
  have t₁ : label r x (insert i I,J) = (2*r+(x (insert i I)+1),true) := by
    simp [label,w₁,p,peak_zero x l.right.le]
  have t₂ : label r x (insert i I,insert j J) = (2*r+(x (insert j J)+1),false) := by
    simp only [label,ite_eq_right w₂,p,q,max_eq_right e₁.le,decide_eq_false_iff_not.mpr
      (not_lt_of_ge e₁.le)]
  have t₃ : label r x (I ∪ S,insert j J) = (2*r+peak r x (I ∪ S),true) := by
    simp only [label,ite_eq_right w₃,q,max_eq_left e₂.le,decide_eq_true e₂]
  have t₄ : label r x (I ∪ S,J ∪ B) = (2*r+peak r x (J ∪ B),false) := by
    simp only [label,ite_eq_right w₄,max_eq_right e₃.le,decide_eq_false_iff_not.mpr
      (not_lt_of_ge e₃.le)]
  have c₁ := c.append (Z := (I,J)) (W := (insert i I,J)) ht (l.dis.mono l.si subset_union_left)
    ⟨subset_insert _ _,Subset.rfl⟩ (by omega)
    (by rw [t₀,t₁]; simp) (by rw [t₁,s₁]; simp)
  have c₂ := c₁.append (Z := (insert i I,J)) (W := (insert i I,insert j J))
    (mem_insert_self _ _) (l.dis.mono l.si l.sj) ⟨Subset.rfl,subset_insert _ _⟩
    (by omega) (by rw [t₁,t₂]; exact Nat.add_lt_add_left e₁ _)
    (by rw [t₂,s₂]; simp)
  have c₃ := c₂.append (Z := (insert i I,insert j J)) (W := (I ∪ S,insert j J))
    (mem_insert_self _ _) (l.dis.mono Subset.rfl l.sj) ⟨l.si,Subset.rfl⟩
    (by omega) (by rw [t₂,t₃]; exact Nat.add_lt_add_left e₂ _)
    (by rw [t₃,s₃]; simp)
  have c₄ := c₃.append (Z := (I ∪ S,insert j J)) (W := (I ∪ S,J ∪ B))
    (mem_insert_self _ _) l.dis ⟨Subset.rfl,l.sj⟩
    (by omega) (by rw [t₃,t₄]; exact Nat.add_lt_add_left e₃ _)
    (by rw [t₄,s₄]; simp)
  exact (show supp (I ∪ S,J ∪ B) = U from l.all) ▸ c₄

end Layout

/-- Extract all four final increments and their strict inequalities, leaving
the characterization of the small segment as a separate question. -/
theorem Chain.decompose (c : Chain U r x C) (H : Coloring U r x h) :
    ∃ I J S B i j, Layout U r I J S B i j ∧ success r x I J S B i j ∧
      (I,J) ∈ C ∧ C = finish (C.filter fun Z => (supp Z).card ≤ 2*r) I J S B i j := by
  have hu := H.size
  have hp := H.pos
  obtain ⟨⟨I,J⟩,h₀,s₀⟩ := c.full.at_rank (n := 2*r) (by omega) (by omega)
  obtain ⟨⟨X₁,Y₁⟩,h₁,s₁⟩ := c.full.at_rank (n := 2*r+1) (by omega) (by omega)
  obtain ⟨⟨X₂,Y₂⟩,h₂,s₂⟩ := c.full.at_rank (n := 2*r+2) (by omega) (by omega)
  obtain ⟨⟨X₃,Y₃⟩,h₃,s₃⟩ := c.full.at_rank (n := 2*r+3) (by omega) (by omega)
  obtain ⟨⟨P,Q⟩,h₄,s₄⟩ := c.full.at_rank (n := 2*r+4) (by omega) (by omega)
  have w₀ : I.card ≤ r ∧ J.card ≤ r := c.small_base H h₀ s₀
  have k₀ : I.card + J.card = 2*r := (rank_eq (c.full.1 _ h₀)).symm.trans s₀
  have hrI : I.card = r := by omega
  have hrJ : J.card = r := by omega
  obtain ⟨eY₁,i,hi,eX₁⟩ := c.step_left h₀ h₁ (by omega) (by omega) (by omega)
  dsimp only at eY₁ eX₁ hi
  subst Y₁ X₁
  obtain ⟨eX₂,j,hj,eY₂⟩ := c.step_right h₁ h₂ (by omega) (by omega) (by omega)
  dsimp only at eX₂ eY₂ hj
  subst X₂ Y₂
  obtain ⟨eY₃,t,ht,eX₃⟩ := c.step_left h₂ h₃ (by omega) (by omega) (by omega)
  dsimp only at eY₃ eX₃ ht
  subst Y₃
  obtain ⟨eP,u,hu',eQ⟩ := c.step_right h₃ h₄ (by omega) (by omega) (by omega)
  dsimp only at eP eQ hu'
  subst eP
  have hP : I ⊆ X₃ := eX₃ ▸ ((subset_insert i I).trans (subset_insert t _))
  have hQ : J ⊆ Q := eQ ▸ ((subset_insert j J).trans (subset_insert u _))
  have eI := union_sdiff_of_subset hP
  have eJ := union_sdiff_of_subset hQ
  have f₁ := (c.odd h₁ (c.high h₁ (by omega)) (by omega)).2
  have f₂ := (c.even h₂ (c.high h₂ (by omega)) (by omega)).2
  have f₃ := (c.odd h₃ (c.high h₃ (by omega)) (by omega)).2
  have f₄ := (c.even h₄ (c.high h₄ (by omega)) (by omega)).2
  dsimp only at f₁ f₂ f₃ f₄
  rw [peak_self x (show (insert i I).card = r+1 by rw [card_insert_of_notMem hi,hrI])] at f₁
  rw [peak_self x (show (insert j J).card = r+1 by rw [card_insert_of_notMem hj,hrJ])] at f₂
  refine ⟨I,J,X₃ \ I,Q \ J,i,j,?_,?_,h₀,?_⟩
  · have htop := c.full.1 _ h₄
    refine ⟨hrI,hrJ,?_,?_,(disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a),(disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a),?_,?_,?_,?_⟩
    · rw [card_sdiff_of_subset hP,←eX₃,card_insert_of_notMem ht,card_insert_of_notMem hi]
      omega
    · rw [card_sdiff_of_subset hQ,←eQ,card_insert_of_notMem hu',card_insert_of_notMem hj]
      omega
    · rw [eI,eJ]
      exact htop.1
    · rw [eI,eJ]
      exact eq_of_subset_of_card_le htop.2.2 (show U.card ≤ (supp (X₃,Q)).card by omega)
    · exact mem_sdiff.mpr ⟨eX₃ ▸ mem_insert_of_mem (mem_insert_self _ _),hi⟩
    · exact mem_sdiff.mpr ⟨eQ ▸ mem_insert_of_mem (mem_insert_self _ _),hj⟩
  · unfold success
    rw [eI,eJ]
    have hl₁ := c.strict _ h₁ _ h₂ (by omega)
    have hl₂ := c.strict _ h₂ _ h₃ (by omega)
    have hl₃ := c.strict _ h₃ _ h₄ (by omega)
    omega
  · unfold finish
    rw [eI,eJ]
    ext Z
    simp only [mem_insert,mem_filter]
    constructor
    · intro hz
      have hl := card_le_card (c.full.1 Z hz).2.2
      by_cases h : (supp Z).card ≤ 2*r
      · exact .inr (.inr (.inr (.inr ⟨hz,h⟩)))
      by_cases e : (supp Z).card = 2*r+4
      · exact .inl (c.full.injective hz h₄ (e.trans s₄.symm))
      by_cases e' : (supp Z).card = 2*r+3
      · exact .inr (.inl (c.full.injective hz h₃ (e'.trans s₃.symm)))
      by_cases e'' : (supp Z).card = 2*r+2
      · exact .inr (.inr (.inl (c.full.injective hz h₂ (e''.trans s₂.symm))))
      exact .inr (.inr (.inr (.inl (c.full.injective hz h₁
        ((show (supp Z).card = 2*r+1 by omega).trans s₁.symm)))))
    · rintro (rfl|rfl|rfl|rfl|⟨hz,_⟩) <;> assumption

/-- Recover the two marked elements and the residual split from a chain.
Ranks $2r$, $2r+2$ and $2r+4$ suffice. -/
theorem Layout.unique {I' J' S' B' : Finset α} {i' j' : α}
    (l : Layout U r I J S B i j) (l' : Layout U r I' J' S' B' i' j')
    (c : Full U C) (v : (I,J) ∈ C) (w : (I',J') ∈ C)
    (a : (insert i I,insert j J) ∈ C) (b : (insert i' I',insert j' J') ∈ C)
    (p : (I ∪ S,J ∪ B) ∈ C) (q : (I' ∪ S',J' ∪ B') ∈ C) :
    I = I' ∧ J = J' ∧ S = S' ∧ i = i' ∧ j = j' := by
  have e₀ := c.injective v w (l.s0.trans l'.s0.symm)
  have e₂ := c.injective a b (l.s2.trans l'.s2.symm)
  have e₄ := c.injective p q (l.s4.trans l'.s4.symm)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e₀
  obtain ⟨ei,ej⟩ := Prod.mk.inj e₂
  obtain ⟨es,_⟩ := Prod.mk.inj e₄
  have hs : S = S' := by
    ext t
    have st : t ∈ I → t ∉ S := fun h => disjoint_left.mp l.is h
    have st' : t ∈ I → t ∉ S' := fun h => disjoint_left.mp l'.is h
    have et : t ∈ I ∪ S ↔ t ∈ I ∪ S' := by rw [es]
    simp only [mem_union] at et
    tauto
  have vi : i ∈ insert i' I := ei ▸ mem_insert_self _ _
  have vj : j ∈ insert j' J := ej ▸ mem_insert_self _ _
  exact ⟨rfl,rfl,hs,(mem_insert.mp vi).resolve_right l.ni,(mem_insert.mp vj).resolve_right l.nj⟩

theorem Layout.rest (l : Layout U r I J S B i j) :
    U \ (I ∪ J) = S ∪ B := by
  have d := disjoint_left.mp l.dis
  have a := disjoint_left.mp l.is
  have b := disjoint_left.mp l.jb
  rw [← l.all]
  ext t
  have hf : t ∈ I ∪ S → t ∉ J ∪ B := fun h => d h
  have ha : t ∈ I → t ∉ S := fun h => a h
  have hb : t ∈ J → t ∉ B := fun h => b h
  simp only [mem_sdiff,mem_union] at hf ⊢
  tauto

theorem Layout.fourth (l : Layout U r I J S B i j) :
    (U \ (I ∪ J)) \ S = B := by
  rw [l.rest]
  have d := disjoint_left.mp (l.dis.mono (show S ⊆ I ∪ S from subset_union_right)
    (show B ⊆ J ∪ B from subset_union_right))
  ext t
  simp only [mem_sdiff,mem_union]
  grind

theorem Layout.of_mem (hu : U.card = 2*r+4)
    (hi : I ∈ U.powersetCard r) (hj : J ∈ (U \ I).powersetCard r)
    (hs : S ∈ (U \ (I ∪ J)).powersetCard 2)
    (hx : i ∈ S) (hy : j ∈ (U \ (I ∪ J)) \ S) :
    Layout U r I J S ((U \ (I ∪ J)) \ S) i j := by
  obtain ⟨huI,hI⟩ := mem_powersetCard.mp hi
  obtain ⟨huJ,hJ⟩ := mem_powersetCard.mp hj
  obtain ⟨huS,hS⟩ := mem_powersetCard.mp hs
  have hIJ : Disjoint I J := disjoint_right.mpr fun _ ht => (mem_sdiff.mp (huJ ht)).2
  have hIs : I ∪ J ⊆ U := union_subset huI (huJ.trans sdiff_subset)
  refine ⟨hI,hJ,hS,?_,?_,?_,?_,?_,hx,hy⟩
  · rw [card_sdiff_of_subset huS,card_sdiff_of_subset hIs,card_union_of_disjoint hIJ]
    omega
  · exact disjoint_right.mpr fun _ a b => (mem_sdiff.mp (huS a)).2 (mem_union.mpr (.inl b))
  · exact disjoint_right.mpr fun _ a b =>
      (mem_sdiff.mp (mem_sdiff.mp a).1).2 (mem_union.mpr (.inr b))
  · apply disjoint_left.mpr
    intro t a b
    rcases mem_union.mp a with a|a <;> rcases mem_union.mp b with b|b
    · exact disjoint_left.mp hIJ a b
    · exact (mem_sdiff.mp (mem_sdiff.mp b).1).2 (mem_union.mpr (.inl a))
    · exact (mem_sdiff.mp (huS a)).2 (mem_union.mpr (.inr b))
    · exact (mem_sdiff.mp b).2 a
  · rw [union_union_union_comm,union_sdiff_of_subset huS,union_sdiff_of_subset hIs]

end
end OddCrown


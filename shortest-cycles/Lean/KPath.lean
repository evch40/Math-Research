import KPathBase
import NoFour

/-!
The union dichotomy. Each vertex is covered from one side, and the absence
of a directed three-edge walk with overlapping ends yields a four-coloring.
-/

open Finset
namespace Shortest
variable {α : Type*} [LinearOrder α] {U : Finset α} {k d : ℕ}
    {R : Vertex U k → Vertex U k → Prop}

def fullIn (R : Vertex U k → Vertex U k → Prop) (B : Vertex U k) : Prop :=
  ∀ i ∈ U \ B.val, ∃ A, R A B ∧ i ∈ A.val

theorem dichotomy (hk : 2 ≤ k) (hu : U.card = 2*k+d)
    (orient : Orientation (kg U k) R) (B : Vertex U k) :
    fullIn R B ∨ fullIn (fun A B => R B A) B := by
  by_contra bad
  obtain ⟨hl,hr⟩ := not_or.mp bad
  unfold fullIn at hl hr
  push Not at hl hr
  obtain ⟨i,hi,hi'⟩ := hl
  obtain ⟨j,hj,hj'⟩ := hr
  have hs : ({i,j} : Finset α) ⊆ U \ B.val := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl <;> assumption
  obtain ⟨hB,hkB⟩ := mem_powersetCard.mp B.property
  have he : k ≤ (U \ B.val).card := by rw [card_sdiff_of_subset hB]; omega
  obtain ⟨S,hsS,hSU,hn⟩ := exists_subsuperset_card_eq hs (card_le_two.trans hk) he
  let A : Vertex U k := ⟨S,mem_powersetCard.mpr ⟨hSU.trans sdiff_subset,hn⟩⟩
  have hd : kg U k A B := disjoint_left.mpr fun _ hy => (mem_sdiff.mp (hSU hy)).2
  rcases (orient.cover A B).mp hd with f|g
  · exact hi' A f (hsS (by simp))
  · exact hj' A g (hsS (by simp))

theorem outside {B D : Vertex U k} (h : D ≠ B) : ∃ i ∈ U \ B.val, i ∈ D.val := by
  have hd := mem_powersetCard.mp D.property
  have hb := mem_powersetCard.mp B.property
  have hn : ¬ D.val ⊆ B.val := fun e =>
    h (Subtype.ext (eq_of_subset_of_card_le e (by omega)))
  obtain ⟨i,hi,hni⟩ := not_subset.mp hn
  exact ⟨i,mem_sdiff.mpr ⟨hd.1 hi,hni⟩,hi⟩

theorem directed_three (hk : 2 ≤ k) (hd : 3 ≤ d) (hu : U.card = 2*k+d)
    (orient : Orientation (kg U k) R) :
    ∃ A B C D, R A B ∧ R B C ∧ R C D ∧ 1 ≤ (A.val ∩ D.val).card := by
  classical
  by_contra hn
  let color (B : Vertex U k) : Bool × Bool :=
    if fullIn R B then (true,decide (∃ C, R B C))
    else (false,decide (∃ A, R A B))
  have neq (B C : Vertex U k) (f : R B C) : color B ≠ color C := by
    intro e
    by_cases hb : fullIn R B <;> by_cases hc : fullIn R C <;> simp [color,hb,hc,-Subtype.exists] at e
    · obtain ⟨D,g⟩ := e.mp ⟨C,f⟩
      obtain ⟨i,hi,hD⟩ := outside (B := B) (D := D)
        (fun h => orient.asymm _ _ f (h ▸ g))
      obtain ⟨A,a,hA⟩ := hb i hi
      exact hn ⟨A,B,C,D,a,f,g,card_pos.mpr ⟨i,mem_inter.mpr ⟨hA,hD⟩⟩⟩
    · obtain ⟨A,a⟩ := e.mpr ⟨B,f⟩
      obtain ⟨i,hi,hA⟩ := outside (B := C) (D := A)
        (fun h => orient.asymm _ _ f (h ▸ a))
      obtain ⟨D,g,hD⟩ := ((dichotomy hk hu orient C).resolve_left hc) i hi
      exact hn ⟨A,B,C,D,a,f,g,card_pos.mpr ⟨i,mem_inter.mpr ⟨hA,hD⟩⟩⟩
  let c (A : Finset α) : Bool × Bool :=
    if h : A ∈ U.powersetCard k then color ⟨A,h⟩ else (false,false)
  refine KneserShift.no_four_colors (by omega : 1 ≤ k) hd hu c ?_
  intro A ha B hb hd'
  simp only [c,dite_eq_left ha,dite_eq_left hb]
  rcases (orient.cover ⟨A,ha⟩ ⟨B,hb⟩).mp hd' with f|g
  · exact neq _ _ f
  · exact (neq _ _ g).symm

#print axioms directed_three
end Shortest

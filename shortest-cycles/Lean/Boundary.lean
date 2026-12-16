import BoundaryRules
import BoundaryMove
import NoPivot
import Cap

/-! A pair of marked elements cannot switch two disjoint (d−1)-bases. -/
open Finset Caps
namespace Shortest
open Boundary
variable {α : Type*} [LinearOrder α] {U V : Finset α} {k d : ℕ}
  {R : Vertex U k → Vertex U k → Prop} {W : Vertex U k}

local macro "frules" : tactic =>
  `(tactic| (simp only [Rem, Finset.disjoint_left, Finset.subset_iff, Finset.mem_union,
    Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton,
    Finset.mem_erase] at *; grind only))


theorem boundary_linked (ho : Orientation (kg U k) R)
    (hn : ∀ p, ¬ Targets.Bad (kg U k) R 2 p p) (hu : U.card = 2*k+d)
    (hk : k = 2*d-1) (hd : 2 ≤ d) (hV : V = U \ W.val) :
    Caps.Linked V d (c R W) := by
  intro P hp Q hq i hi j hj mp mq
  by_contra hn'
  have pq := disjoint_iff_inter_eq_empty.mpr
    (card_eq_zero.mp (show (P ∩ Q).card = 0 by omega))
  have ij : i ≠ j := by
    intro h
    subst j
    exact mp rfl
  subst V
  obtain ⟨sw,cw⟩ := mem_powersetCard.mp W.property
  obtain ⟨ps,pc⟩ := mem_powersetCard.mp hp
  obtain ⟨qs,qc⟩ := mem_powersetCard.mp hq
  obtain ⟨vi,ip⟩ := mem_sdiff.mp hi
  obtain ⟨vj,jp⟩ := mem_sdiff.mp hj
  obtain ⟨iu,iw⟩ := mem_sdiff.mp vi
  obtain ⟨ju,jw⟩ := mem_sdiff.mp vj
  let L := U \ {i,j}
  let T := L \ (W.val ∪ P ∪ Q)
  have pL : P ⊆ L := by unfold L; frules
  have qL : Q ⊆ L := by unfold L; frules
  have wL : W.val ⊆ L := by unfold L; frules
  have Lc : L.card = 5*(d-1)+1 := by
    have s : ({i,j} : Finset α) ⊆ U := by frules
    have c2 : ({i,j} : Finset α).card = 2 := by simp [ij]
    rw [show L = U \ {i,j} from rfl,card_sdiff_of_subset s,c2,hu,hk]
    omega
  have hT : T ∈ L.powersetCard (d-1) := by
    have wp : Disjoint W.val P := by frules
    have wq : Disjoint (W.val ∪ P) Q := by frules
    refine mem_powersetCard.mpr ⟨sdiff_subset,?_⟩
    unfold T
    rw [card_sdiff_of_subset (union_subset (union_subset wL pL) qL),
        card_union_of_disjoint wq,card_union_of_disjoint wp,pc,qc,cw,Lc]
    omega
  have block : Blocks L (d-1) P Q T := by
    refine ⟨mem_powersetCard.mpr ⟨pL,pc⟩,mem_powersetCard.mpr ⟨qL,qc⟩,
      hT,pq,?_,?_⟩ <;> unfold T <;> frules
  have a : Arena L (d-1) (raw R) i j := by
    refine realize ho hn (by omega) Lc ?_ ?_ ?_ ij
    · unfold L; ext; frules
    · simp [L]
    · simp [L]
  have m : Two L (raw R) i j P Q T
      (c R W (insert j P) = true) (c R W (insert j Q) = true) := by
    have rw₀ : Rem L P Q T = W.val := by unfold T; ext; frules
    unfold Two
    rw [rw₀]
    constructor
    · refine first_hue hu rfl (by omega) hp ?_ ?_ ?_ ?_ mp
      · frules
      · frules
      · unfold T L; ext; frules
      · unfold T L; ext; frules
    · refine first_hue hu rfl (by omega) hq ?_ ?_ ?_ ?_ mq
      · frules
      · frules
      · unfold T L; ext; frules
      · unfold T L; ext; frules
  exact no_pivot a (by omega) (pivots a block m)

#print axioms boundary_linked
end Shortest

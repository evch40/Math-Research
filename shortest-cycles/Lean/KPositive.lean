import KWalk
import TargetWalk

/-! A direct proof of the positive (divisibility) case.  Direct all edges
toward the larger minimum.  None of the heads can contain the least point
of the ground set.  Three heads in a bad walk would together cover it. -/

open Finset
namespace Shortest

theorem kg_positive {α : Type*} [LinearOrder α] {U : Finset α} {k d r : ℕ}
    (hu : U.card = 2*k+d) (hd : 1≤d) (hr : 1≤r) (hk : k=r*d) :
    ∃ R, Orientation (kg U k) R ∧ ∀ p, ¬ Targets.Bad (kg U k) R r p p := by
  have nonempty (A : Vertex U k) : A.val.Nonempty := by
    rw [← card_pos,(mem_powersetCard.mp A.property).2,hk]
    exact Nat.mul_pos hr hd
  let μ (A : Vertex U k) := A.val.min' (nonempty A)
  have hm (A : Vertex U k) : μ A ∈ A.val := min'_mem _ _
  let R (A B : Vertex U k) := kg U k A B ∧ μ A < μ B
  have o : Orientation (kg U k) R := by
    refine ⟨?_,fun _ _ h h' => (not_lt_of_ge h.2.le) h'.2⟩
    intro A B
    constructor
    · intro hab
      have he : μ A ≠ μ B := by
        intro e
        exact disjoint_left.mp hab (hm A) (e.symm ▸ hm B)
      rcases lt_or_gt_of_ne he with h | h
      · exact .inl ⟨hab,h⟩
      · exact .inr ⟨Disjoint.symm hab,h⟩
    · rintro (h|h)
      · exact h.1
      · exact Disjoint.symm h.1
  have un : U.Nonempty := card_pos.mp (by omega)
  let s := U.min' un
  have miss {A B : Vertex U k} (h : R A B) : s ∉ B.val := by
    intro hs
    have h₁ : s ≤ μ A := min'_le _ _ ((mem_powersetCard.mp A.property).1 (hm A))
    have h₂ : μ B ≤ s := min'_le _ _ hs
    exact (not_lt_of_ge (h₂.trans h₁)) h.2
  refine ⟨R,o,?_⟩
  rintro p ⟨q,x,y,z,a,b,hab,pq,walk₁,xy,yz,walk₂⟩
  have hqy : (q.val ∩ y.val).card ≤ a*d := by
    obtain ⟨f,rfl,rfl,hw⟩ := walk₁
    apply Nat.le_trans _ (even_bound hu f hw)
    apply card_le_card
    intro i hi
    obtain ⟨iq,iy⟩ := mem_inter.mp hi
    exact mem_sdiff.mpr ⟨iq,fun h => disjoint_left.mp xy.1 h iy⟩
  have hqz : (q.val ∩ z.val).card ≤ b*d := by
    obtain ⟨f,rfl,rfl,hw⟩ := walk₂
    apply Nat.le_trans _ (even_bound hu f hw)
    apply card_le_card
    intro i hi
    obtain ⟨iq,iz⟩ := mem_inter.mp hi
    exact mem_sdiff.mpr ⟨iz,fun h => disjoint_left.mp pq.1 h iq⟩
  obtain ⟨qs,qc⟩ := mem_powersetCard.mp q.property
  obtain ⟨ys,yc⟩ := mem_powersetCard.mp y.property
  obtain ⟨zs,zc⟩ := mem_powersetCard.mp z.property
  have small : (q.val ∪ (y.val ∪ z.val)).card < U.card := by
    apply card_lt_card
    refine (ssubset_iff_of_subset (union_subset qs (union_subset ys zs))).mpr
      ⟨s,min'_mem _ _,?_⟩
    simp only [mem_union, miss pq, miss xy, miss yz, or_self, not_false_eq_true]
  have hc := card_union_add_card_inter q.val (y.val ∪ z.val)
  rw [inter_union_distrib_left,card_union_of_disjoint yz.1] at hc
  have hh := card_union_le (q.val ∩ y.val) (q.val ∩ z.val)
  have hmul : a*d + b*d + d = k := by
    rw [← Nat.add_mul,← Nat.add_one_mul,show a+b+1=r by omega,hk]
  omega

#print axioms kg_positive
end Shortest

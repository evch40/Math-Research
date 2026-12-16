import KWalk
import TargetWalk

/-!
# A paired pivot for Schrijver graphs

In the Kneser graph restrict to any family missing one specified pair
of ground points.  When r*d ≤ k+1 the pair serves as a source and sink
marker on every closed walk of length 2r+1.  No claim about shorter
lengths is needed here.  The cyclic case is made explicit below.
-/
open Finset
namespace Shortest

variable {α : Type*} [LinearOrder α] {U : Finset α} {k d r : ℕ}

/-- Quantitative obstruction.  A bad walk's five named vertices cannot
    miss a and b from their respective three heads and three tails. -/
private theorem pivot_count (hu : U.card = 2*k+d) (hr : 1 ≤ r) (hk : r*d ≤ k+1)
    (p q x y z : Vertex U k) {i j : ℕ} (hij : i+j = r-1)
    (pq : kg U k p q) (xy : kg U k x y) (yz : kg U k y z)
    (walk₁ : (q.val \ x.val).card ≤ i*d)
    (walk₂ : (z.val \ p.val).card ≤ j*d)
    {a b : α} (ha : a ∈ U) (hb : b ∈ U) (hne : a ≠ b)
    (pa : a ∉ q.val) (xa : a ∉ y.val) (ya : a ∉ z.val)
    (pb : b ∉ p.val) (xb : b ∉ x.val) (yb : b ∉ y.val) : False := by
  obtain ⟨ps,pc⟩ := mem_powersetCard.mp p.property
  obtain ⟨_,qc⟩ := mem_powersetCard.mp q.property
  obtain ⟨xs,xc⟩ := mem_powersetCard.mp x.property
  obtain ⟨ys,yc⟩ := mem_powersetCard.mp y.property
  obtain ⟨_,zc⟩ := mem_powersetCard.mp z.property
  have left : x.val ∩ p.val ⊆ x.val \ q.val := fun w h =>
    mem_sdiff.mpr ⟨(mem_inter.mp h).1, disjoint_left.mp pq (mem_inter.mp h).2⟩
  have right : p.val ∩ y.val ⊆ p.val \ z.val := fun w h =>
    mem_sdiff.mpr ⟨(mem_inter.mp h).1, disjoint_left.mp yz (mem_inter.mp h).2⟩
  have hl := card_le_card left
  have hr' := card_le_card right
  have dist {A B : Finset α} (e : A.card = B.card) :
      (A \ B).card = (B \ A).card := by
    have h := card_sdiff_add_card_inter A B
    have t := card_sdiff_add_card_inter B A
    rw [inter_comm] at t
    omega
  rw [dist (qc.trans xc.symm)] at walk₁
  rw [dist (zc.trans pc.symm)] at walk₂
  have ss : p.val ∪ (x.val ∪ y.val) ⊆ U.erase b := by
    apply subset_erase.mpr
    exact ⟨union_subset ps (union_subset xs ys),by simp [pb,xb,yb]⟩
  have pos : 0 < U.card := card_pos.mpr ⟨a,ha⟩
  have small := card_le_card ss
  rw [card_erase_of_mem hb] at small
  have hc := card_union_add_card_inter p.val (x.val ∪ y.val)
  rw [inter_union_distrib_left,card_union_of_disjoint xy,inter_comm p.val x.val] at hc
  have hh := card_union_le (x.val ∩ p.val) (p.val ∩ y.val)
  have hmul : i*d + j*d + d = r*d := by
    rw [← Nat.add_mul,← Nat.add_one_mul,show i+j+1=r by omega]
  have lt : x.val ∩ p.val = x.val \ q.val :=
    eq_of_subset_of_card_le left (by omega)
  have rt : p.val ∩ y.val = p.val \ z.val :=
    eq_of_subset_of_card_le right (by omega)
  have eq : p.val ∪ (x.val ∪ y.val) = U.erase b :=
    eq_of_subset_of_card_le ss (by rw [card_erase_of_mem hb]; omega)
  have hp : a ∉ p.val := by
    intro h
    have h' := mem_sdiff.mpr (show a ∈ p.val ∧ a ∉ z.val from ⟨h,ya⟩)
    rw [← rt] at h'
    exact xa (mem_inter.mp h').2
  have hx : a ∉ x.val := by
    intro h
    have h' := mem_sdiff.mpr (show a ∈ x.val ∧ a ∉ q.val from ⟨h,pa⟩)
    rw [← lt] at h'
    exact hp (mem_inter.mp h').2
  have : a ∈ U.erase b := mem_erase.mpr ⟨hne,ha⟩
  rw [← eq] at this
  simp [hp,hx,xa] at this

/-- No pair of forbidden ground points may occur together in any member
    of the represented family.  Surjectivity and injectivity are not needed. -/
theorem paired_pivot {V : Type*} (A : V → Vertex U k)
    {a b : α} (ha : a ∈ U) (hb : b ∈ U) (hne : a ≠ b)
    (avoid : ∀ v, a ∈ (A v).val → b ∉ (A v).val)
    (hu : U.card = 2*k+d) (hr : 1 ≤ r) (hp : 1 ≤ k) (hk : r*d ≤ k+1) :
    ∃ R, Orientation (fun v w => kg U k (A v) (A w)) R ∧
       ∀ p, ¬ Targets.Bad (fun v w => kg U k (A v) (A w)) R r p p := by
  have ne (v : V) : (A v).val.Nonempty :=
    card_pos.mp (by rw [(mem_powersetCard.mp (A v).property).2]; exact hp)
  let μ (v : V) := (A v).val.min' (ne v)
  have hm (v : V) : μ v ∈ (A v).val := min'_mem _ _
  let R (v w : V) := kg U k (A v) (A w) ∧ a ∉ (A w).val ∧ b ∉ (A v).val ∧
    (a ∈ (A v).val ∨ b ∈ (A w).val ∨ μ v < μ w)
  have orient : Orientation (fun v w => kg U k (A v) (A w)) R := by
    constructor
    · intro v w
      constructor
      · intro h
        have hn : μ v ≠ μ w := fun e => disjoint_left.mp h (hm v) (e.symm ▸ hm w)
        have h' : kg U k (A w) (A v) := Disjoint.symm h
        have h₁ : a ∈ (A v).val → a ∉ (A w).val := fun t => disjoint_left.mp h t
        have h₂ : b ∈ (A v).val → b ∉ (A w).val := fun t => disjoint_left.mp h t
        have := avoid v
        have := avoid w
        have ht := lt_or_gt_of_ne hn
        unfold R
        grind
      · rintro (h|h)
        · exact h.1
        · exact Disjoint.symm h.1
    · intro v w h h'
      exact lt_asymm ((h.2.2.2.resolve_left h'.2.1).resolve_left h'.2.2.1)
        ((h'.2.2.2.resolve_left h.2.1).resolve_left h.2.2.1)
  refine ⟨R,orient,?_⟩
  rintro p ⟨q,x,y,z,i,j,hij,pq,walk₁,xy,yz,walk₂⟩
  apply pivot_count hu hr hk (A p) (A q) (A x) (A y) (A z) hij
    pq.1 xy.1 yz.1 _ _ ha hb hne pq.2.1 xy.2.1 yz.2.1 pq.2.2.1 xy.2.2.1 yz.2.2.1
  · obtain ⟨f,rfl,rfl,hw⟩ := walk₁
    exact even_bound hu (fun i => A (f i)) hw
  · obtain ⟨f,rfl,rfl,hw⟩ := walk₂
    exact even_bound hu (fun i => A (f i)) hw

/-- k-subsets of {0,…,n−1} with no two cyclically consecutive points. -/
def Stable (n : ℕ) (S : Finset ℕ) : Prop :=
  (∀ i ∈ S, i+1 ∉ S) ∧ (0 ∈ S → n-1 ∉ S)

abbrev SVertex (n k : ℕ) := {A : Vertex (range n) k // Stable n A.val}

def sg (n k : ℕ) (v w : SVertex n k) : Prop := kg (range n) k v.val w.val

theorem sg_positive {n : ℕ} (hu : n = 2*k+d) (hr : 1 ≤ r) (hp : 1 ≤ k)
    (hk : r*d ≤ k+1) :
    ∃ R, Orientation (sg n k) R ∧ ∀ p, ¬ Targets.Bad (sg n k) R r p p := by
  exact paired_pivot (fun v : SVertex n k => v.val)
    (mem_range.mpr (show 0<n by omega)) (mem_range.mpr (show 1<n by omega))
    (by decide) (fun v => v.property.1 0) (by rw [card_range,hu]) hr hp hk

#print axioms paired_pivot
#print axioms sg_positive
end Shortest

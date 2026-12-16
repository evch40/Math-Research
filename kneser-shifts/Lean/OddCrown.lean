import KFrame
import KSegment
import Interlace

/-!
Parity of interlacing crowns for any number of Kneser tail colors.
The final theorem takes signed-chain parity (Fan.fan) as a premise.
-/

open Finset Fan
namespace OddCrown
noncomputable section
variable {α : Type*} [LinearOrder α] {U A B I J : Finset α} {r : ℕ}
    {x h : Finset α → ℕ} {Z W : Face α} {C : Finset (Face α)}

abbrev Seed (α : Type*) :=
  Σ _ : Finset α, Σ _ : Finset α, Σ _ : Finset α, α × α

def seeds (U : Finset α) (r : ℕ) : Finset (Seed α) :=
  (U.powersetCard r).sigma fun I => ((U \ I).powersetCard r).sigma fun J =>
    ((U \ (I ∪ J)).powersetCard 2).sigma fun S => S ×ˢ ((U \ (I ∪ J)) \ S)

def wins (U : Finset α) (r : ℕ) (x : Finset α → ℕ) : Seed α → Prop
  | ⟨I,J,S,i,j⟩ =>
    alt (I ∪ J) I true = 1 ∧ success r x I J S ((U \ (I ∪ J)) \ S) i j

def pack (U : Finset α) : Seed α → Finset (Face α)
  | ⟨I,J,S,i,j⟩ => finish (segment I J) I J S ((U \ (I ∪ J)) \ S) i j

open scoped Classical in
def live (U : Finset α) (r : ℕ) (x : Finset α → ℕ) := (seeds U r).filter (wins U r x)

theorem live_iff (hu : U.card = 2*r+4) {S : Finset α} {i j : α} :
    ⟨I,J,S,i,j⟩ ∈ live U r x ↔
      Layout U r I J S ((U \ (I ∪ J)) \ S) i j ∧
      alt (I ∪ J) I true = 1 ∧ success r x I J S ((U \ (I ∪ J)) \ S) i j := by
  simp only [live,mem_filter,seeds,mem_sigma,mem_product,wins]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨hi,hj,hs,hx,hy⟩
    exact Layout.of_mem hu hi hj hs hx hy
  · intro l
    have hs : S ⊆ U \ (I ∪ J) := by
      nth_rw 1 [l.rest]
      exact subset_union_left
    refine ⟨mem_powersetCard.mpr ⟨subset_union_left.trans l.lp,l.left⟩,
      mem_powersetCard.mpr ⟨?_,l.right⟩,mem_powersetCard.mpr ⟨hs,l.two⟩,l.mi,l.mj⟩
    intro t ht
    exact mem_sdiff.mpr ⟨l.rp (mem_union.mpr (.inl ht)),disjoint_right.mp l.ij ht⟩

theorem packed (H : Coloring U r x h) (z : Seed α) (hz : z ∈ live U r x) :
    pack U z ∈ good U (label r x) := by
  obtain ⟨I,J,S,i,j⟩ := z
  obtain ⟨l,a,e⟩ := (live_iff H.size).mp hz
  exact chain_iff.mp (l.admissible (segment_chain r x l.left l.right l.ij a)
    (segment_top (H.pos.trans l.left.ge) J) e)

theorem enumeration (H : Coloring U r x h) :
    (live U r x).card = (good U (label r x)).card := by
  apply card_bij (fun z _ => pack U z) (packed H)
  · rintro ⟨I,J,S,i,j⟩ hz ⟨I',J',S',i',j'⟩ hz' he
    have hc := (mem_good.mp (packed H _ hz)).1
    obtain ⟨l,_⟩ := (live_iff H.size).mp hz
    obtain ⟨l',_⟩ := (live_iff H.size).mp hz'
    have h₀ := segment_top (H.pos.trans l.left.ge) J
    have h₀' := segment_top (H.pos.trans l'.left.ge) J'
    have e := l.unique l' hc (by simp [pack,finish,h₀]) (by rw [he]; simp [pack,finish,h₀'])
      (by simp [pack,finish]) (by rw [he]; simp [pack,finish])
      (by simp [pack,finish]) (by rw [he]; simp [pack,finish])
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := e
    rfl
  · intro C hc
    have c := chain_iff.mpr hc
    obtain ⟨I,J,S,B,i,j,l,e,h₀,hC⟩ := c.decompose H
    obtain ⟨a,hs⟩ := c.segment_eq l.left l.right h₀
    have hb := l.fourth
    rw [hs] at hC
    refine ⟨⟨I,J,S,i,j⟩,(live_iff H.size).mpr ?_,?_⟩
    · rw [hb]
      exact ⟨l,a,e⟩
    · simp only [pack,hb]
      exact hC.symm

/-- Counting the successful ordered pairs of insertions recovers a single
binary interlacing summand, irrespective of the number of other colors. -/
theorem parity (H : Coloring U r x h) :
    ((live U r x).card : ZMod 2) =
      ∑ I ∈ U.powersetCard r, ∑ J ∈ (U \ I).powersetCard r,
        alt (I ∪ J) I true *
          Crown.F (U \ (I ∪ J)) (fun i => x (insert i I)) (fun j => x (insert j J)) := by
  classical
  simp only [live,natCast_card_filter,seeds,sum_sigma,sum_product,wins,Crown.F,mul_sum]
  refine sum_congr rfl fun I hi => sum_congr rfl fun J hj => sum_congr rfl fun S hs => ?_
  let B := (U \ (I ∪ J)) \ S
  have hI := mem_powersetCard.mp hi
  have hJ := mem_powersetCard.mp hj
  have hS := mem_powersetCard.mp hs
  have hd : Disjoint I J := disjoint_right.mpr fun _ ht => (mem_sdiff.mp (hJ.1 ht)).2
  have hb : B.card = 2 := by
    unfold B
    rw [card_sdiff_of_subset hS.1,
      card_sdiff_of_subset (union_subset hI.1 (hJ.1.trans sdiff_subset)),
      card_union_of_disjoint hd,H.size,hI.2,hJ.2,hS.2]
    omega
  obtain ⟨i,mi⟩ := card_pos.mp (show 0 < S.card by rw [hS.2]; decide)
  obtain ⟨j,mj⟩ := card_pos.mp (show 0 < B.card by rw [hb]; decide)
  have l := Layout.of_mem H.size hi hj hs mi mj
  rcases Shore.alt_eq_zero_or_one (I ∪ J) I true with ha|ha
  · simp [ha]
  · conv_rhs => rw [ha,one_mul,← interlace H l.left l.right l.two l.two' l.is l.jb l.lp l.rp l.dis]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp [ha,success]

theorem odd (hr : 1 ≤ r) (hu : U.card = 2*r+4)
    (hneq : ∀ A ∈ U.powersetCard (r+1), x A ≠ h A)
    (hadj : ∀ A ∈ U.powersetCard (r+1), ∀ B ∈ U.powersetCard (r+1),
      Disjoint A B → h A = x B ∨ h B = x A)
    (hfan : ∀ L : Face α → Label, Admissible U L → ((good U L).card : ZMod 2) = 1) :
    (∑ I ∈ U.powersetCard r, ∑ J ∈ (U \ I).powersetCard r,
      alt (I ∪ J) I true *
        Crown.F (U \ (I ∪ J)) (fun i => x (insert i I)) (fun j => x (insert j J))) = 1 := by
  have H : Coloring U r x h := ⟨hr,hu,hneq,hadj⟩
  rw [← parity H, enumeration H]
  exact hfan _ H.adm

#print axioms odd

end
end OddCrown


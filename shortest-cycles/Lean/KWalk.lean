import KPathBase

/-!
# Even walks and the odd girth of Kneser graphs

Vertices are k-subsets of U, adjacency is disjointness.
A two-step walk can change at most d elements when |U| = 2k+d,
and every such change can be realized. This gives an exact criterion
for prescribed even length, with repetition allowed.
-/
open Finset
namespace Shortest

variable {α : Type*} [LinearOrder α] {U : Finset α} {k d t : ℕ}

private theorem transition (hu : U.card = 2*k+d) (X Y : Vertex U k)
    (h : (X.val \ Y.val).card ≤ (t+1)*d) :
    ∃ A B : Vertex U k, kg U k X A ∧ kg U k A B ∧ (B.val \ Y.val).card ≤ t*d := by
  obtain ⟨sx,cx⟩ := mem_powersetCard.mp X.property
  obtain ⟨sy,cy⟩ := mem_powersetCard.mp Y.property
  let w := min d (X.val \ Y.val).card
  have hxy : (X.val \ Y.val).card = (Y.val \ X.val).card := by
    have a := card_sdiff_add_card_inter X.val Y.val
    have b := card_sdiff_add_card_inter Y.val X.val
    rw [inter_comm] at b
    omega
  obtain ⟨F,hF,cF⟩ := exists_subset_card_eq
    (show w ≤ (X.val \ Y.val).card from min_le_right _ _)
  obtain ⟨E,hE,cE⟩ := exists_subset_card_eq
    (show w ≤ (Y.val \ X.val).card by rw [← hxy]; exact min_le_right _ _)
  have f : F ⊆ X.val := hF.trans sdiff_subset
  have e : E ⊆ Y.val := hE.trans sdiff_subset
  have hx : Disjoint (X.val \ F) E :=
    Disjoint.mono sdiff_subset hE disjoint_sdiff
  let B : Vertex U k := ⟨(X.val \ F) ∪ E, mem_powersetCard.mpr
    ⟨union_subset (sdiff_subset.trans sx) (e.trans sy), by
      rw [card_union_of_disjoint hx,card_sdiff_of_subset f,cE,cF,cx]
      have := card_le_card f
      omega⟩⟩
  have room : k ≤ (U \ (X.val ∪ E)).card := by
    rw [card_sdiff_of_subset (union_subset sx (e.trans sy)),hu]
    have a := card_union_le X.val E
    have b : w ≤ d := min_le_left _ _
    omega
  obtain ⟨Z,sZ,cZ⟩ := exists_subset_card_eq room
  have hz : Disjoint (X.val ∪ E) Z := Disjoint.mono_right sZ disjoint_sdiff
  refine ⟨⟨Z,mem_powersetCard.mpr ⟨sZ.trans sdiff_subset,cZ⟩⟩,B,
    Disjoint.mono_left subset_union_left hz,Disjoint.symm
      (Disjoint.mono_left (union_subset_union sdiff_subset (Subset.refl _)) hz),?_⟩
  have hs : B.val \ Y.val ⊆ (X.val \ Y.val) \ F := by
    intro z hz
    obtain ⟨hB,ny⟩ := mem_sdiff.mp hz
    have a := mem_sdiff.mp ((mem_union.mp hB).resolve_right (fun he => ny (e he)))
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨a.1,ny⟩,a.2⟩
  apply (card_le_card hs).trans
  rw [card_sdiff_of_subset hF,cF]
  rw [Nat.succ_mul] at h
  unfold w
  omega

private theorem walk_suffix (hu : U.card = 2*k+d) (X Y : Vertex U k)
    (h : (X.val \ Y.val).card ≤ t*d) :
    ∃ f : ℕ → Vertex U k, f 0 = X ∧ f (2*t) = Y ∧ ∀ i < 2*t, kg U k (f i) (f (i+1)) := by
  induction t generalizing X with
  | zero =>
    have z : X = Y := by
      have e : X.val \ Y.val = ∅ := card_eq_zero.mp (by simpa using h)
      exact Subtype.ext (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp e)
        (by rw [(mem_powersetCard.mp X.property).2,(mem_powersetCard.mp Y.property).2]))
    exact ⟨fun _ => X,rfl,z,fun _ hi => by omega⟩
  | succ t ih =>
    obtain ⟨A,B,xa,ab,hb⟩ := transition hu X Y h
    obtain ⟨f,f0,ft,step⟩ := ih B hb
    let g : ℕ → Vertex U k
      | 0 => X
      | 1 => A
      | j+2 => f j
    refine ⟨g,rfl,?_,?_⟩
    · rw [Nat.mul_succ]
      exact ft
    · intro i hi
      match i with
      | 0 => exact xa
      | 1 => exact show kg U k A (f 0) from f0.symm ▸ ab
      | j+2 => exact step j (by omega)

/-- When |U| = 2k+d, a walk of 2t steps can replace t·d letters. -/
theorem close_even (hu : U.card = 2*k+d) (X Y : Vertex U k)
    (h : k - (X.val ∩ Y.val).card ≤ t*d) :
    ∃ f : ℕ → Vertex U k, f 0 = X ∧ f (2*t) = Y ∧ ∀ i < 2*t, kg U k (f i) (f (i+1)) := by
  apply walk_suffix hu X Y
  have a := card_sdiff_add_card_inter X.val Y.val
  have b := (mem_powersetCard.mp X.property).2
  omega

private theorem step_size (hu : U.card = 2*k+d) (X Y Z : Vertex U k)
    (xy : kg U k X Y) (yz : kg U k Y Z) : (X.val \ Z.val).card ≤ d := by
  obtain ⟨sx,cx⟩ := mem_powersetCard.mp X.property
  obtain ⟨sy,cy⟩ := mem_powersetCard.mp Y.property
  obtain ⟨sz,cz⟩ := mem_powersetCard.mp Z.property
  have b := card_le_card (union_subset (union_subset sx sz) sy)
  have h : Disjoint (X.val ∪ Z.val) Y.val := disjoint_union_left.mpr ⟨xy, Disjoint.symm yz⟩
  rw [card_union_of_disjoint h] at b
  have h1 := card_sdiff_add_card_inter X.val Z.val
  have h2 := card_union_add_card_inter X.val Z.val
  omega

/-- Conversely a walk of length 2t cannot change more than t·d letters. -/
theorem even_bound (hu : U.card = 2*k+d) (f : ℕ → Vertex U k)
    (h : ∀ i < 2*t, kg U k (f i) (f (i+1))) :
    ((f 0).val \ (f (2*t)).val).card ≤ t*d := by
  induction t with
  | zero => simp
  | succ t ih =>
    have a := ih (fun i hi => h i (by omega))
    have b := step_size hu _ _ _ (h (2*t) (by omega)) (h (2*t+1) (by omega))
    rw [Nat.mul_succ, Nat.succ_mul t d]
    have sub : (f 0).val \ (f (2*t+2)).val ⊆
        ((f 0).val \ (f (2*t)).val) ∪ ((f (2*t)).val \ (f (2*t+2)).val) := by
      intro z hz
      obtain ⟨hz0,hz2⟩ := mem_sdiff.mp hz
      by_cases hz1 : z ∈ (f (2*t)).val
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hz1,hz2⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hz0,hz1⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add a b))

/-- An odd closed walk of length 2t+1 forces k ≤ t·d. -/
theorem odd_bound (hu : U.card = 2*k+d) (f : ℕ → Vertex U k)
    (h : ∀ i < 2*t+1, kg U k (f i) (f (i+1))) (hc : f (2*t+1) = f 0) :
    k ≤ t*d := by
  have b := even_bound (t := t) hu f (fun i hi => h i (by omega))
  have c := h (2*t) (by omega)
  rw [hc] at c
  have q := card_sdiff_add_card_inter (f 0).val (f (2*t)).val
  rw [disjoint_iff_inter_eq_empty.mp (Disjoint.symm c), card_empty,
    (mem_powersetCard.mp (f 0).property).2] at q
  omega

/-- A closed walk of length n; the value at n duplicates the value at zero. -/
def Closed {V : Type*} (E : V → V → Prop) (n : ℕ) (f : ℕ → V) : Prop :=
  (∀ i < n, E (f i) (f (i+1))) ∧ f n = f 0

/-- A closed odd walk of minimum possible length among all closed odd walks. -/
def MinimumOdd {V : Type*} (E : V → V → Prop) (n : ℕ) (f : ℕ → V) : Prop :=
  n % 2 = 1 ∧ Closed E n f ∧ ∀ m, m % 2 = 1 → ∀ g, Closed E m g → n ≤ m

private theorem no_repeat {V : Type*} {E : V → V → Prop} {f : ℕ → V} {n i j : ℕ}
    (h : MinimumOdd E n f) (hij : i < j) (hj : j < n) (e : f i = f j) : False := by
  obtain ⟨hn, ⟨walk, endpt⟩, least⟩ := h
  by_cases p : (j-i) % 2 = 1
  · have z : Closed E (j-i) (fun l => f (i+l)) := by
      constructor
      · intro l hl
        simpa only [Nat.add_assoc] using walk (i+l) (by omega)
      · dsimp
        rw [show i+(j-i) = j by omega, e]
    have := least _ p _ z
    omega
  · let q := j-i
    have qj : i+q = j := by unfold q; omega
    let g (l : ℕ) := if l < i then f l else f (l+q)
    have gleft : ∀ l ≤ i, g l = f l := by
      intro l hl
      rcases lt_or_eq_of_le hl with lt|eq
      · exact ite_eq_left lt
      · subst l
        simp only [g, lt_self_iff_false, ite_false, qj, e]
    have gright : ∀ l, i ≤ l → g l = f (l+q) := by
      intro l hl
      exact ite_eq_right (not_lt.mpr hl)
    have z : Closed E (n-q) g := by
      constructor
      · intro l hl
        by_cases li : l < i
        · rw [gleft l li.le, gleft (l+1) li]
          exact walk _ (by omega)
        · rw [gright l (by omega), gright (l+1) (by omega), show l+1+q = l+q+1 by omega]
          exact walk _ (by omega)
      · rw [gright (n-q) (by omega), gleft 0 (by omega),
          show n-q+q = n by omega, endpt]
    have := least _ (by unfold q; omega) _ z
    omega

/-- The usual shortening argument makes a minimum odd walk a simple cycle. -/
theorem MinimumOdd.injective {V : Type*} {E : V → V → Prop} {f : ℕ → V} {n : ℕ}
    (h : MinimumOdd E n f) : ∀ i < n, ∀ j < n, f i = f j → i = j := by
  intro i hi j hj e
  rcases lt_trichotomy i j with h1|h1|h1
  · exact (no_repeat h h1 hj e).elim
  · exact h1
  · exact (no_repeat h h1 hi e.symm).elim

/-- Exact shortest odd length whenever a walk of this length is available. -/
theorem minimum_of_closed (hu : U.card = 2*k+d) (hk : k = t*d + 1)
    {f : ℕ → Vertex U k} (h : Closed (kg U k) (2*t+3) f) :
    MinimumOdd (kg U k) (2*t+3) f := by
  refine ⟨by omega,h,?_⟩
  intro m hm g hg
  let s := m / 2
  have eq : m = 2*s+1 := by unfold s; omega
  rw [eq] at hg
  have b := odd_bound (t := s) hu g hg.1 hg.2
  by_contra! short
  have le : s*d ≤ t*d := Nat.mul_le_mul_right d (by omega)
  omega

#print axioms close_even
#print axioms odd_bound
#print axioms MinimumOdd.injective
#print axioms minimum_of_closed

end Shortest

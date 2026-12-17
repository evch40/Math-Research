import SGCycles

/-!
# Removing two consecutive ground points

This proves the reduction of the negative direction to deficit exactly
two.  The obstruction at that deficit is an explicit hypothesis.
-/

open Finset
namespace Shortest

/-- Existence of an orientation alternating on all minimum odd cycles. -/
def SGGood (n k : ℕ) : Prop :=
  ∃ R, Orientation (sg n k) R ∧
    ∀ m f, MinimumOdd (sg n k) m f → Targets.Alternates R m f

private theorem erase_step {n k : ℕ} (hn : 1 ≤ n) (v : SVertex (n+2) (k+1)) :
    ∃ w : SVertex n k, w.val.val ⊆ v.val.val := by
  let S := v.val.val
  have hc : S.card = k+1 := (mem_powersetCard.mp v.val.property).2
  have lt : ∀ i ∈ S, i < n+2 :=
    fun _ hi => mem_range.mp ((mem_powersetCard.mp v.val.property).1 hi)
  have adj : ∀ i ∈ S, i+1 ∉ S := v.property.1
  have endp : 0 ∈ S → n+1 ∉ S := v.property.2
  have pick : ∃ x ∈ S, (n ∈ S → x=n) ∧ (n+1 ∈ S → x=n+1) ∧
      (0 ∈ S → n-1 ∈ S → x=0) := by
    by_cases a : n ∈ S
    · refine ⟨n,a,fun _ => rfl,fun h => False.elim (adj n a h),?_⟩
      intro _ t
      exact False.elim (adj (n-1) t (by rwa [show n-1+1=n by omega]))
    by_cases b : n+1 ∈ S
    · exact ⟨n+1,b,fun h => False.elim (a h),fun _ => rfl,
        fun h => False.elim (endp h b)⟩
    by_cases c : 0 ∈ S
    · exact ⟨0,c,fun h => False.elim (a h),fun h => False.elim (b h),fun _ _ => rfl⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨x,hx,fun h => False.elim (a h),fun h => False.elim (b h),
      fun h => False.elim (c h)⟩
  obtain ⟨x,hx,a,b,c⟩ := pick
  have sub : S.erase x ⊆ range n := by
    intro y hy
    obtain ⟨ne,mem⟩ := mem_erase.mp hy
    have hl := lt y mem
    apply mem_range.mpr
    by_contra! h
    rcases show y=n ∨ y=n+1 by omega with rfl|rfl
    · exact ne (a mem).symm
    · exact ne (b mem).symm
  have stable : Stable n (S.erase x) := by
    refine ⟨fun i hi t => adj i (mem_erase.mp hi).2 (mem_erase.mp t).2,?_⟩
    intro h t
    exact (mem_erase.mp h).1 (c (mem_erase.mp h).2 (mem_erase.mp t).2).symm
  exact ⟨⟨⟨S.erase x,mem_powersetCard.mpr
    ⟨sub,by rw [card_erase_of_mem hx,hc,Nat.add_sub_cancel]⟩⟩,stable⟩,erase_subset _ _⟩

/-- A homomorphism selecting subsets, from any larger parameter to a smaller one
    at fixed excess d. Its image is not required to be induced. -/
theorem sg_shrink {d k l : ℕ} (hd : 1 ≤ d) (h : k ≤ l) :
    ∃ f : SVertex (2*l+d) l → SVertex (2*k+d) k,
      (∀ x, (f x).val.val ⊆ x.val.val) ∧
      ∀ x y, sg (2*l+d) l x y → sg (2*k+d) k (f x) (f y) := by
  suffices t : ∃ f : SVertex (2*l+d) l → SVertex (2*k+d) k,
        ∀ x, (f x).val.val ⊆ x.val.val by
    obtain ⟨f,hf⟩ := t
    exact ⟨f,hf,fun x y e => Disjoint.mono (hf x) (hf y) e⟩
  induction l,h using Nat.le_induction with
  | base => exact ⟨id,fun _ => Subset.rfl⟩
  | succ l _ ih =>
    rw [show 2*(l+1)+d=2*l+d+2 by omega]
    obtain ⟨f,hf⟩ := ih
    choose t ht using erase_step (k:=l) (show 1 ≤ 2*l+d by omega)
    exact ⟨fun x => f (t x),fun x => Subset.trans (hf _) (ht x)⟩

/-- Good orientations pull back under a homomorphism at equal odd girth.
    Nonedges, even those mapped to edges, are not oriented. -/
theorem pull_good {V W : Type*} {E : V → V → Prop} {F : W → W → Prop}
    {n : ℕ} (f : V → W) (sym : ∀ x y, E x y → E y x)
    (map : ∀ x y, E x y → F (f x) (f y))
    (left : ∃ p, MinimumOdd E n p) (right : ∃ p, MinimumOdd F n p)
    (good : ∃ R, Orientation F R ∧ ∀ m p, MinimumOdd F m p → Targets.Alternates R m p) :
    ∃ S, Orientation E S ∧ ∀ m p, MinimumOdd E m p → Targets.Alternates S m p := by
  obtain ⟨R,ho,h⟩ := good
  obtain ⟨a,ha⟩ := left
  obtain ⟨b,hb⟩ := right
  let S x y := E x y ∧ R (f x) (f y)
  have orS : Orientation E S := by
    constructor
    · intro x y
      constructor
      · intro e
        rcases (ho.cover _ _).mp (map _ _ e) with hxy|hyx
        · exact .inl ⟨e,hxy⟩
        · exact .inr ⟨sym _ _ e,hyx⟩
      · rintro (e|e)
        · exact e.1
        · exact sym _ _ e.1
    · exact fun _ _ e t => ho.asymm _ _ e.2 t.2
  refine ⟨S,orS,?_⟩
  intro m p hp
  have mn : m = n := le_antisymm (hp.2.2 _ ha.1 a ha.2.1)
    (ha.2.2 _ hp.1 p hp.2.1)
  subst m
  have fp : MinimumOdd F n (f ∘ p) :=
    ⟨hb.1,⟨fun i hi => map _ _ (hp.2.1.1 i hi),congrArg f hp.2.1.2⟩,hb.2.2⟩
  have step (i : ℕ) (hi : i < n) : E (p i) (p ((i+1)%n)) := by
    have e := hp.2.1.1 i hi
    by_cases e' : i+1=n
    · rwa [e',Nat.mod_self,← hp.2.1.2,← e']
    · rwa [Nat.mod_eq_of_lt (show i+1<n by omega)]
  have eq (i : ℕ) (hi : i < n) : E (p ((i+1)%n)) (p ((i+2)%n)) := by
    have st := step _ (Nat.mod_lt (i+1) (show 0<n by omega))
    rwa [Nat.mod_add_mod] at st
  obtain ⟨i,⟨hi,hw⟩,uniq⟩ := h n _ fp
  refine ⟨i,⟨hi,?_⟩,?_⟩
  · simp only [S,step _ hi,eq _ hi,true_and]
    exact hw
  · intro j hj
    apply uniq
    refine ⟨hj.1,?_⟩
    have t := hj.2
    simp only [S,step _ hj.1,eq _ hj.1,true_and] at t
    exact t

theorem sg_decrease {d k l r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (h : k ≤ l) (hl : l ≤ r*d) (hk : r*d < k+d)
    (good : SGGood (2*k+d) k) : SGGood (2*l+d) l := by
  obtain ⟨f,_,hf⟩ := sg_shrink hd h
  obtain ⟨a,ha,_⟩ := sg_odd_girth rfl hr hd hl (show r*d < l+d by omega)
  obtain ⟨b,hb,_⟩ := sg_odd_girth rfl hr hd (show k ≤ r*d by omega) hk
  exact pull_good f (fun _ _ e => Disjoint.symm e) hf ⟨a,ha⟩ ⟨b,hb⟩ good

/-- Conditional on the obstruction at deficit two, all deficits are classified. -/
theorem sg_threshold {n d k r : ℕ} (hn : n=2*k+d) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (h₁ : k ≤ r*d) (h₂ : r*d < k+d)
    (obstruction : 3 ≤ d → ¬ SGGood (2*(r*d-2)+d) (r*d-2)) :
    SGGood n k ↔ r*d ≤ k+1 := by
  constructor
  · intro good
    by_contra! e
    subst n
    exact obstruction (by omega) (sg_decrease hd (by omega : 1 ≤ r)
      (by omega : k ≤ r*d-2) (by omega) h₂ good)
  · exact sg_alternating hn (by omega) hd h₁ h₂

#print axioms sg_shrink
#print axioms pull_good
#print axioms sg_threshold
end Shortest

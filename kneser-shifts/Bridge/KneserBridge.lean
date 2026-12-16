import Kneser
import Decision

/-!
# Orientations and the ordered-capacity threshold

This optional bridge uses the real ordered capacity (the supremum
of positive-length roots of ordered code sizes) and the directed
threshold theorem. Every finite undirected graph has *all* orientations
strictly above two exactly when it maps to no finite symmetric shift
graph. We apply this to Kneser graphs. We also formalize the sharp
directed local coloring statement for n = 2k+2.
-/

open Finset DirectedThreshold
namespace KneserShift
noncomputable section

variable {V : Type*} {E R : V → V → Prop}

/-- Exactly one direction on each undirected edge, and no other arcs. -/
structure Orientation (E R : V → V → Prop) : Prop where
  cover : ∀ u v, E u v ↔ R u v ∨ R v u
  asymm : ∀ u v, R u v → ¬ R v u

theorem Orientation.loopless (h : Orientation E R) (u : V) : ¬ R u u :=
  fun e => h.asymm u u e e

/-- A homomorphism to some finite symmetric shift graph. -/
def Shiftable (E : V → V → Prop) : Prop :=
  ∃ m : ℕ, ∃ f : V → Shift m, ∀ u v, E u v → Adj (f u) (f v)

/-- Upper bound d on the directed local chromatic number, minimized over
orientations. Colors are natural numbers; the out-neighbor color menus
have cardinality at most d−1. -/
def LocalAtMost (E : V → V → Prop) (d : ℕ) : Prop :=
  ∃ R : V → V → Prop, Orientation E R ∧ ∃ c : V → ℕ,
    (∀ u v, E u v → c u ≠ c v) ∧
    ∀ u, ∃ S : Finset ℕ, 1 + S.card ≤ d ∧ ∀ v, R u v → c v ∈ S

variable [Fintype V]

private theorem choose_orientation (he : ∀ x, ¬ E x x) (es : ∀ x y, E x y → E y x)
    (T : V → V → Prop) (ht : ∀ x y, E x y → T x y ∨ T y x) :
    ∃ R, Orientation E R ∧ ∀ x y, R x y → T x y := by
  classical
  let f := Fintype.equivFin V
  let R (x y : V) := E x y ∧ T x y ∧ (¬ T y x ∨ f x < f y)
  refine ⟨R, ⟨?_, ?_⟩, fun _ _ h => h.2.1⟩
  · intro x y
    constructor
    · intro ex
      have ne : f x ≠ f y := fun eq => he y ((f.injective eq) ▸ ex)
      rcases ht x y ex with tx | ty
      · by_cases ty : T y x
        · rcases lt_or_gt_of_ne ne with a | b
          · exact Or.inl ⟨ex,tx,.inr a⟩
          · exact Or.inr ⟨es x y ex,ty,.inr b⟩
        · exact Or.inl ⟨ex,tx,.inl ty⟩
      · by_cases tx : T x y
        · rcases lt_or_gt_of_ne ne with a | b
          · exact Or.inl ⟨ex,tx,.inr a⟩
          · exact Or.inr ⟨es x y ex,ty,.inr b⟩
        · exact Or.inr ⟨es x y ex,ty,.inl tx⟩
    · rintro (h|h)
      · exact h.1
      · exact es y x h.1
  · intro x y h k
    have a := h.2.2.resolve_left (not_not_intro k.2.1)
    have b := k.2.2.resolve_left (not_not_intro h.2.1)
    exact (not_lt_of_ge a.le) b

theorem shiftable_of_no_obstruction (h : Orientation E R) (hn : ¬ Obstruction R) :
    Shiftable E := by
  obtain ⟨c,b,hcb,hc⟩ := colors hn
  let P := univ.image c ∪ univ.image b
  let c' (x : V) : P := ⟨c x, mem_union.mpr (.inl (mem_image_of_mem c (mem_univ x)))⟩
  let b' (x : V) : P := ⟨b x, mem_union.mpr (.inr (mem_image_of_mem b (mem_univ x)))⟩
  let f := Fintype.equivFin P
  let L (x : V) : Shift (Fintype.card P) :=
    ⟨(f (c' x), f (b' x)), fun eq => hcb x (congrArg Subtype.val (f.injective eq))⟩
  refine ⟨_,L,?_⟩
  intro x y hxy
  rcases (h.cover x y).mp hxy with e | e
  · exact Or.inl (congrArg f (Subtype.ext (hc x y e).symm : b' x = c' y))
  · exact Or.inr (congrArg f (Subtype.ext (hc y x e).symm : b' y = c' x))

omit [Fintype V] in
theorem no_obstruction_of_local (h : LocalAtMost E 2) :
    ∃ R, Orientation E R ∧ ¬ Obstruction R := by
  obtain ⟨R,ho,c,proper,menu⟩ := h
  have same (x y : V) (s : Step R x y) : c x = c y := by
    obtain ⟨p,xp,yp⟩ := s
    obtain ⟨S,small,all⟩ := menu p
    exact card_le_one.mp (by omega : S.card ≤ 1) _ (all x xp) _ (all y yp)
  have idem (x y : V) (s : Reach R x y) : c x = c y := by
    induction s with
    | refl => rfl
    | tail _ last ih => exact ih.trans (same _ _ last)
  refine ⟨R,ho,?_⟩
  rintro ⟨x,y,xy,steps⟩
  exact proper x y ((ho.cover x y).mpr (.inl xy)) (idem _ _ steps).symm

theorem local_of_shiftable (he : ∀ x, ¬ E x x) (es : ∀ x y, E x y → E y x)
    (h : Shiftable E) : LocalAtMost E 2 := by
  obtain ⟨m,f,ok⟩ := h
  obtain ⟨R,hr,hf⟩ := choose_orientation he es
    (fun x y => (f x).val.2 = (f y).val.1) ok
  refine ⟨R,hr,fun x => (f x).val.1.val,?_,?_⟩
  · intro x y e eq
    have hxy : (f x).val.1 = (f y).val.1 := Fin.ext eq
    rcases ok x y e with a|b
    · exact (f x).property (hxy.trans a.symm)
    · exact (f y).property (hxy.symm.trans b.symm)
  · intro x
    refine ⟨{(f x).val.2.val},by simp,?_⟩
    intro y e
    exact mem_singleton.mpr (congrArg Fin.val (hf x y e).symm)

theorem shiftable_iff_local (he : ∀ x, ¬ E x x) (es : ∀ x y, E x y → E y x) :
    Shiftable E ↔ LocalAtMost E 2 := by
  refine ⟨local_of_shiftable he es,?_⟩
  intro h
  obtain ⟨_,hr,hn⟩ := no_obstruction_of_local h
  exact shiftable_of_no_obstruction hr hn

theorem every_orientation_iff (he : ∀ x, ¬ E x x) (es : ∀ x y, E x y → E y x) :
    (∀ R, Orientation E R → 2 < capacity R) ↔ ¬ Shiftable E := by
  constructor
  · intro h hs
    obtain ⟨R,hr,hn⟩ := no_obstruction_of_local (local_of_shiftable he es hs)
    exact hn ((capacity_gt_two_iff_obstruction hr.loopless).mp (h R hr))
  · intro h R hr
    apply (capacity_gt_two_iff_obstruction hr.loopless).mpr
    by_contra hn
    exact h (shiftable_of_no_obstruction hr hn)

/-! ## Application to Kneser graphs -/

variable {α : Type*} [LinearOrder α] {U : Finset α} {k : ℕ}

def kg (U : Finset α) (k : ℕ) (A B : Vertex U k) : Prop := Disjoint A.val B.val

omit [LinearOrder α] in
theorem kg_irrefl (hk : 1 ≤ k) (A : Vertex U k) : ¬ kg U k A A := by
  have hc := (mem_powersetCard.mp A.property).2
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < A.val.card)
  exact fun h => disjoint_left.mp h ha ha

omit [LinearOrder α] in
theorem kg_symm (A B : Vertex U k) (h : kg U k A B) : kg U k B A := Disjoint.symm h

private theorem four_colors (hu : U.card = 2*k+2) (hk : 1 ≤ k) :
    ∃ c : Vertex U k → Fin 4, ∀ A B, kg U k A B → c A ≠ c B := by
  obtain ⟨i,hi,j,hj,l,hl,hij,hil,hjl⟩ := two_lt_card.mp (by omega : 2 < U.card)
  let c (A : Vertex U k) : Fin 4 :=
    if i ∈ A.val then 0 else if j ∈ A.val then 1 else if l ∈ A.val then 2 else 3
  refine ⟨c,?_⟩
  intro A B h
  have hd : Disjoint A.val B.val := h
  have he : i ∈ A.val ∨ i ∈ B.val ∨ j ∈ A.val ∨ j ∈ B.val ∨ l ∈ A.val ∨ l ∈ B.val := by
    by_contra! hh
    obtain ⟨ha,ca⟩ := mem_powersetCard.mp A.property
    obtain ⟨hb,cb⟩ := mem_powersetCard.mp B.property
    have ht := card_le_card (insert_subset hi
        (insert_subset hj (insert_subset hl (union_subset ha hb))))
    rw [card_insert_of_notMem (by simp [hh,hij,hil]),
      card_insert_of_notMem (by simp [hh,hjl]), card_insert_of_notMem (by simp [hh]),
      card_union_of_disjoint hd, ca, cb] at ht
    omega
  have h₁ : i ∈ A.val → i ∉ B.val := fun e => disjoint_left.mp hd e
  have h₂ : j ∈ A.val → j ∉ B.val := fun e => disjoint_left.mp hd e
  have h₃ : l ∈ A.val → l ∉ B.val := fun e => disjoint_left.mp hd e
  dsimp only [c]
  split_ifs <;> first | decide | tauto

private def nextTwo (a : Fin 4) : Finset ℕ := {(a+1 : Fin 4).val, (a+2 : Fin 4).val}

private theorem menu4 (a b : Fin 4) (h : a ≠ b) : b.val ∈ nextTwo a ∨ a.val ∈ nextTwo b :=
  (by decide : ∀ x y : Fin 4, x ≠ y → y.val ∈ nextTwo x ∨ x.val ∈ nextTwo y) a b h

theorem kg_local_three (hk : 1 ≤ k) (hu : U.card = 2*k+2) :
    LocalAtMost (kg U k) 3 := by
  obtain ⟨c,p⟩ := four_colors hu hk
  obtain ⟨R,hR,hc⟩ := choose_orientation (kg_irrefl hk) kg_symm
    (fun A B => (c B).val ∈ nextTwo (c A)) (fun A B e => menu4 _ _ (p A B e))
  refine ⟨R,hR,fun A => (c A).val,fun A B e eq => p A B e (Fin.ext eq),?_⟩
  exact fun A => ⟨nextTwo (c A), (by decide : ∀ a : Fin 4, 1+(nextTwo a).card ≤ 3) (c A), hc A⟩

/-- Exactly the value three at the first impossible shift-graph order. -/
theorem kg_local_exact (hk : 1 ≤ k) (hu : U.card = 2*k+2) :
    LocalAtMost (kg U k) 3 ∧ ¬ LocalAtMost (kg U k) 2 := by
  refine ⟨kg_local_three hk hu,?_⟩
  intro h
  obtain ⟨m,f,hf⟩ := (shiftable_iff_local (kg_irrefl hk) kg_symm).mpr h
  exact no_shift hk hu.ge m ⟨f,hf⟩

/-- Every orientation beats the binary rate exactly past the shift threshold. -/
theorem kg_capacity (hk : 1 ≤ k) :
    (∀ R, Orientation (kg U k) R → 2 < capacity R) ↔ 2*k+2 ≤ U.card := by
  rw [every_orientation_iff (kg_irrefl hk) kg_symm]
  change (¬ ∃ m, Maps U k m) ↔ _
  rw [threshold hk]
  omega

/-- The ordered Sperner-capacity dichotomy for the standard ground set. -/
theorem kg_capacity_iff (n k : ℕ) (hk : 1 ≤ k) :
    (∀ R, Orientation (kg (univ : Finset (Fin n)) k) R → 2 < capacity R) ↔
      2*k+2 ≤ n := by
  simpa using kg_capacity (U := (univ : Finset (Fin n))) hk

#print axioms shiftable_iff_local
#print axioms every_orientation_iff
#print axioms kg_local_exact
#print axioms kg_capacity
#print axioms kg_capacity_iff

end
end KneserShift


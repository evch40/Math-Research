import Shore

/-!
# Local formulas on a four-index crown in a symmetric shift graph

Colors are natural numbers. The ordered pair of labels of a vertex
has different entries, and two adjacent vertices must line up in
one of the two possible directions.
-/

open Finset

namespace Crown
noncomputable section

variable {α β : Type*} [DecidableEq α]

def cross (X Y : Finset ℕ) : ZMod 2 := by
  classical
  exact if ∃ a b c d : ℕ, X = {a,c} ∧ Y = {b,d} ∧ a < b ∧ b < c ∧ c < d
    then 1 else 0

def F (T : Finset α) (x y : α → ℕ) : ZMod 2 :=
  ∑ S ∈ T.powersetCard 2, cross (S.image x) ((T \ S).image y)

def lows (P : Finset α) (x : α → ℕ) : Finset α :=
  P.filter (fun i => ∀ j ∈ P, x i ≤ x j)

def weight (P : Finset α) (x h : α → ℕ) (i j : α) : ZMod 2 :=
  if (P.image x).card = 2 then cross {x i,x j} {h i,h j} else 0

def G (T P : Finset α) (x h : α → ℕ) : ZMod 2 :=
  Shore.g (lows P x) (weight P x h) T

/-- Three distinct first labels of extensions of a fixed shore
force some two of the corresponding second labels to agree. -/
def Twins (P : Finset α) (x h : α → ℕ) : Prop :=
  ∀ i ∈ P, ∀ j ∈ P, ∀ l ∈ P, x i ≠ x j → x i ≠ x l → x j ≠ x l →
    h i = h j ∨ h i = h l ∨ h j = h l

omit [DecidableEq α] in
theorem square_one {P : Finset α} {Q : Finset β}
    {x h : α → ℕ} {y g : β → ℕ}
    (edge : ∀ i ∈ P, ∀ j ∈ Q, h i = y j ∨ g j = x i)
    (hx : 2 ≤ (P.image x).card) (hy : 2 ≤ (Q.image y).card) :
    (P.image x).card = 2 := by
  obtain ⟨a, ha, b, hb, hne⟩ := one_lt_card.mp (show 1 < (Q.image y).card from hy)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hb
  have hs : P.image x ⊆ {g j, g l} := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    simp only [mem_insert, mem_singleton]
    have hj' := edge i hi j hj
    have hl' := edge i hi l hl
    grind
  exact le_antisymm ((card_le_card hs).trans card_le_two) hx

omit [DecidableEq α] in
theorem square {P : Finset α} {Q : Finset β}
    {x h : α → ℕ} {y g : β → ℕ}
    (edge : ∀ i ∈ P, ∀ j ∈ Q, h i = y j ∨ g j = x i)
    (hx : 2 ≤ (P.image x).card) (hy : 2 ≤ (Q.image y).card) :
    (P.image x).card = 2 ∧ (Q.image y).card = 2 :=
  ⟨square_one edge hx hy,
   square_one (g := h) (h := g) (fun j hj i hi => (edge i hi j hj).symm) hy hx⟩

#print axioms square

end
end Crown

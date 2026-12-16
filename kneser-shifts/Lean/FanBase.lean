import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Sort

/-! Signed faces, label pairs, and maximal alternating chains. -/

open Finset
namespace Fan

abbrev F := ZMod 2
abbrev Face (α : Type*) := Finset α × Finset α
abbrev Label := ℕ × Bool

def signs (s : Bool) : List Bool → ZMod 2
  | [] => 1
  | t :: ts => if s = t then signs (!s) ts else 0

def alt {α : Type*} [LinearOrder α] (U P : Finset α) (s : Bool) : ZMod 2 :=
  signs s ((U.sort (· ≤ ·)).map fun a => decide (a ∈ P))

variable {α : Type*} [DecidableEq α]

def supp (X : Face α) : Finset α := X.1 ∪ X.2

def sub (X Y : Face α) : Prop := X.1 ⊆ Y.1 ∧ X.2 ⊆ Y.2

def Valid (U : Finset α) (X : Face α) : Prop :=
  Disjoint X.1 X.2 ∧ (supp X).Nonempty ∧ supp X ⊆ U

def Full (U : Finset α) (C : Finset (Face α)) : Prop :=
  (∀ X ∈ C, Valid U X) ∧
  (∀ X ∈ C, ∀ Y ∈ C, sub X Y ∨ sub Y X) ∧ C.card = U.card

def Alt (L : Face α → Label) (C : Finset (Face α)) : Prop :=
  Set.InjOn (fun X => (L X).1) (C : Set (Face α)) ∧
    ∀ X ∈ C, (L X).2 = decide ((C.filter (fun Y => (L Y).1 < (L X).1)).card % 2 = 0)

structure Admissible (U : Finset α) (L : Face α → Label) : Prop where
  opposite : ∀ X, Valid U X → L X.swap = ((L X).1, !(L X).2)
  coherent : ∀ X Y, Valid U X → Valid U Y → sub X Y →
    (L X).1 = (L Y).1 → (L X).2 = (L Y).2

noncomputable def good (U : Finset α) (L : Face α → Label) : Finset (Finset (Face α)) := by
  classical
  exact (U.powerset ×ˢ U.powerset).powerset.filter (fun C => Full U C ∧ Alt L C)

@[simp] theorem mem_good {U : Finset α} {L : Face α → Label} {C : Finset (Face α)} :
    C ∈ good U L ↔ Full U C ∧ Alt L C := by
  classical
  rw [good, mem_filter, mem_powerset]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  intro X hX
  have hx := (h.1.1 X hX).2.2
  exact mem_product.mpr ⟨mem_powerset.mpr (Subset.trans subset_union_left hx),
    mem_powerset.mpr (Subset.trans subset_union_right hx)⟩

end Fan


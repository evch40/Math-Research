import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sort

/-! Vertices of a Kneser graph and arbitrary edge orientations. -/

open Finset
namespace Shortest

abbrev Vertex {α : Type*} (U : Finset α) (k : ℕ) := {A : Finset α // A ∈ U.powersetCard k}

def kg {α : Type*} (U : Finset α) (k : ℕ) (A B : Vertex U k) : Prop := Disjoint A.val B.val

structure Orientation {V : Type*} (E R : V → V → Prop) : Prop where
  cover : ∀ u v, E u v ↔ R u v ∨ R v u
  asymm : ∀ u v, R u v → ¬ R v u

end Shortest


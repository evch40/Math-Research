import NineProfiles
import Mathlib.Tactic.Tauto


namespace FourColours
open Finset
open scoped Classical

def closedWalk (E : Graph) (n : ℕ) : Prop :=
  ∃ f : ℕ → V, f 0 = f n ∧ ∀ i < n, E (f i) (f (i+1))

def large (E : Graph) : Prop :=
  (∀ v w, E v w → E w v) ∧ (∀ v, ¬ E v v) ∧
  (∀ n : ℕ, n ∈ ([3,5,7] : List ℕ) → ¬ closedWalk E n)

def sparse (E : Graph) : Prop :=
  volume E ≤ 54 ∧ (∀ v, deg E v ≤ 4) ∧ #(univ.filter fun v => 4 ≤ deg E v) ≤ 3

def covers (A B C D : Graph) : Prop :=
  ∀ v w, v ≠ w → (A v w ∨ B v w ∨ C v w ∨ D v w)

def mult (X : V → Z) (i : Z) := #(univ.filter fun v => X v = i)

def clean (X : V → Z) : Prop :=
  ∀ i : Z, ¬ (mult X i = 1 ∧ mult X (i+1) = 1 ∧ mult X (i+2) = 1)

end FourColours


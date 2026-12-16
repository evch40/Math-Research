import NineCoreBase
import Outside

/-! Parity-labelled attachment lifts to the integer line. -/
namespace FourColours
open Finset

def Reach (E : Graph) (S : Finset V) (x y : V) : Prop :=
  ∃ n, walk (outside E S) n x y

def Mark (E : Graph) (c : Z → V) (B : V → Bool) (x : V) (i : Z) (t : ℕ) : Prop :=
  E x (c i) ∧ t % 9 = i.val ∧ t % 2 = (B x).toNat

def Band (b t : ℕ) : Prop := t ≤ b + 7 ∧ b ≤ t + 7

structure Line (E : Graph) (c : Z → V) (S : Finset V) (B : V → Bool)
    (v : V) (b : ℕ) : Prop where
  marks : ∀ x i, Reach E S v x → E x (c i) → ∃ t, Mark E c B x i t ∧ Band b t
  bound : ∀ x i t y j u n, Reach E S v x → Reach E S v y →
    Mark E c B x i t → Band b t → Mark E c B y j u → Band b u →
    walk (outside E S) n x y → t ≤ u + 2 + n

end FourColours

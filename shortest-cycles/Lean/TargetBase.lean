import KPathBase

/-! Walks in a graph and the distinguished three-arc walk pattern. -/
namespace Targets

def Walk {V : Type*} (E : V → V → Prop) (n : ℕ) (x y : V) : Prop :=
  ∃ f : ℕ → V, f 0 = x ∧ f n = y ∧ ∀ i < n, E (f i) (f (i+1))

def Bad {V : Type*} (E R : V → V → Prop) (r : ℕ) (p u : V) : Prop :=
  ∃ (q x y z : V) (a b : ℕ), a+b = r-1 ∧ R p q ∧ Walk E (2*a) q x ∧
    R x y ∧ R y z ∧ Walk E (2*b) z u

end Targets

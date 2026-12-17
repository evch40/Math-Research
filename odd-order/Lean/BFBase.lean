import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Walks, odd-girth and odd-cycle homomorphisms, on an arbitrary vertex type. -/
namespace BFN

variable {V : Type*}

inductive Walk (E : V → V → Prop) : ℕ → V → V → Prop where
  | nil (x : V) : Walk E 0 x x
  | cons {n : ℕ} {x y z : V} (h : E x y) (p : Walk E n y z) : Walk E (n+1) x z

def Chart (E : V → V → Prop) (ℓ : ℕ) : Prop :=
  ∃ f : V → ZMod (2*ℓ+1), ∀ ⦃x y⦄, E x y → f x = f y + 1 ∨ f y = f x + 1

def OddGirth (E : V → V → Prop) (k : ℕ) : Prop :=
  ∀ ⦃n x⦄, Walk E n x x → n%2 = 1 → 2*k+1 ≤ n

namespace Walk

variable {E : V → V → Prop} {n m : ℕ} {x y z : V}

theorem single (h : E x y) : Walk E 1 x y := .cons h (.nil _)

theorem append (p : Walk E n x y) (q : Walk E m y z) : Walk E (n+m) x z := by
  induction p with
  | nil => simpa using q
  | cons h _ ih =>
    rw [Nat.succ_add]
    exact .cons h (ih q)

theorem snoc (p : Walk E n x y) (h : E y z) : Walk E (n+1) x z :=
  p.append (.single h)

theorem reverse (p : Walk E n x y) (sym : ∀ ⦃a b⦄, E a b → E b a) : Walk E n y x := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih => exact ih.snoc (sym h)

theorem zero (p : Walk E 0 x y) : x = y := by cases p; rfl

end Walk
end BFN

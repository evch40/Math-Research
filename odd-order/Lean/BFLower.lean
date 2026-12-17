import BFShell
import BFChain

/-! The uniform lower bound for the minimum order problem. -/

namespace BFN
open Finset

variable {V : Type*} {E : V → V → Prop} {k ℓ : ℕ} [Fintype V] [DecidableEq V]

theorem lower_split (sym : ∀ ⦃x y⦄, E x y → E y x) (hℓ : 0<ℓ)
    (hg : OddGirth E k) (hn : ¬Chart E ℓ) :
    ∃ a b : ℕ, a+b=Fintype.card V ∧ 2*k+1 ≤ a*(2*ℓ) ∧
      2*(k*k + (2*ℓ-k%(2*ℓ))*(k%(2*ℓ))) ≤ (2*ℓ)*b := by
  obtain ⟨S,c,hc,hS⟩ := chooseBest E
  obtain ⟨h,x,hx⟩ := chain sym hℓ S c hc hg hn
  refine ⟨#S,#(univ \ S),?_,h,shell_lower sym hg hc hS (by omega) x hx⟩
  rw [add_comm, card_sdiff_add_card_eq_card (subset_univ _),card_univ]

theorem lower (sym : ∀ ⦃x y⦄, E x y → E y x) (hℓ : 0<ℓ)
    (hg : OddGirth E k) (hn : ¬Chart E ℓ) :
    2*k*k + (2*k+1) ≤ Fintype.card V * (2*ℓ) := by
  obtain ⟨a,b,h,h₁,h₂⟩ := lower_split sym hℓ hg hn
  rw [← h]
  have h₃ : 2*(k*k) ≤ (2*ℓ)*b :=
    (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)).trans h₂
  linarith only [h₁,h₃]

#print axioms lower_split
#print axioms lower

end BFN

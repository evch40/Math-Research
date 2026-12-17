import BFSpan
import BFChart
import BFBalanced

/-!
# The exact range of the Beaudou–Foucaud–Naserasr equality

Every obstruction has order at least 4k. Exactly when 2k < 3ℓ there is
one at this order. Otherwise *all* graphs of at most that order and the
prescribed odd girth admit the homomorphism.
-/
namespace BFN
variable {k ℓ n : ℕ}

theorem obstruction_size (hl : 1 ≤ ℓ) (hlk : ℓ ≤ k) (h : HasOrder k ℓ n) :
    4*k ≤ n ∧ (n = 4*k → 2*k < 3*ℓ) := by
  obtain ⟨V,I,E,sym,_,og,hn,size⟩ := h
  by_cases h : n ≤ 4*k
  · obtain ⟨eq,a,b,c,sum,⟨K⟩⟩ := small_frame sym (hl.trans hlk) hlk og hn (size.le.trans h)
    refine ⟨by omega,fun _ => ?_⟩
    by_contra! bad
    exact hn (frame_chart sym og eq sum hl bad K)
  · omega

theorem maps_small {V : Type*} [Fintype V] {E : V → V → Prop}
    (sym : ∀ ⦃x y⦄, E x y → E y x) (og : OddGirth E k)
    (size : Fintype.card V ≤ 4*k) (hl : 1 ≤ ℓ) (h : 3*ℓ ≤ 2*k) : Chart E ℓ := by
  by_contra hn
  obtain ⟨eq,a,b,c,sum,⟨K⟩⟩ := small_frame sym (by omega) (by omega) og hn size
  exact hn (frame_chart sym og eq sum hl h K)

theorem cutoff (hl : 1 ≤ ℓ) (hlk : ℓ ≤ k) :
    4*k ≤ eta k ℓ ∧ (eta k ℓ = 4*k ↔ 2*k < 3*ℓ) := by
  obtain ⟨lo,right⟩ := obstruction_size hl hlk (attained hl hlk)
  exact ⟨lo,right,fun h => le_antisymm (eta_le (balanced hl hlk h)) lo⟩

theorem strict_range (hl : 1 ≤ ℓ) (h : 3*ℓ ≤ 2*k) : 4*k < eta k ℓ := by
  have t := cutoff (k:=k) hl (by omega)
  omega

#print axioms obstruction_size
#print axioms maps_small
#print axioms cutoff
#print axioms strict_range
end BFN

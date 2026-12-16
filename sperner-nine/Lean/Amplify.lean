import Lift

/-!
# Amplification of the ordered code

An ordered transitive code with M words of length d yields ordered codes
with M^k words of length d*k.  This file also verifies, by integer arithmetic
only, a strict lower bound 2.000008719060959 on the exponential growth base.
No computation with lists of exponential length is needed.
-/

namespace DirectedNine

/-- Lexicographic products can be iterated an arbitrary positive number of times. -/
theorem code_powers {d : Nat} {L : List Word} (h : Code d L) (k : Nat) (hk : 0 < k) :
    ∃ V : List Word, Code (d * k) V ∧ V.length = L.length ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h0 : k = 0
    · subst k
      exact ⟨L, by simpa using h, by simp⟩
    obtain ⟨W, hW, hs⟩ := ih (by omega)
    refine ⟨prod W L, ?_, ?_⟩
    · rw [Nat.mul_succ]
      exact prod_code hW h
    · rw [prod_length, hs, Nat.pow_succ]

/-- A rational comparison that holds at one block also holds at every power. -/
theorem amplify {d p q : Nat} {L : List Word} (h : Code d L)
    (rate : p ^ d < L.length * q ^ d) (k : Nat) (hk : 0 < k) :
    ∃ V : List Word, Code (d * k) V ∧ V.length = L.length ^ k ∧
      p ^ (d * k) < V.length * q ^ (d * k) := by
  obtain ⟨V, hv, hl⟩ := code_powers h k hk
  refine ⟨V, hv, hl, ?_⟩
  rw [hl, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
  exact Nat.pow_lt_pow_left rate (by omega)

/-- Every positive block multiple beats the indicated rate, strictly above 2. -/
theorem strict_rate (k : Nat) (hk : 0 < k) :
    ∃ V : List Word, Code (14 * k) V ∧ V.length = 16385 ^ k ∧
      2000008719060959 ^ (14 * k) < V.length * 1000000000000000 ^ (14 * k) := by
  obtain ⟨L, h, m⟩ := witness14
  have hr : 2000008719060959 ^ 14 < L.length * 1000000000000000 ^ 14 := by
    rw [m]
    decide +kernel
  simpa only [m] using amplify h hr k hk

/-- The advantage over the binary rate occurs at arbitrarily long lengths. -/
theorem arbitrarily_long (b : Nat) :
    ∃ d : Nat, b < d ∧ ∃ V : List Word, Code d V ∧ 2 ^ d < V.length := by
  obtain ⟨V, hv, hl, _⟩ := strict_rate (b + 1) (by omega)
  refine ⟨14 * (b + 1), by omega, V, hv, ?_⟩
  rw [hl, Nat.pow_mul]
  exact Nat.pow_lt_pow_left (by decide +kernel) (by omega)

#print axioms code_powers
#print axioms amplify
#print axioms strict_rate
#print axioms arbitrarily_long

end DirectedNine

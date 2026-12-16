import Std

/-!
An explicit 36-word independent set in the fifth strong power of
the complement of the 7-cycle.  There is no external certificate:
the Lean kernel reduces the finite separation test on the seven seeds.
-/

namespace SevenAntihole

abbrev Letter := Fin 7
abbrev Word := Fin 5 → Letter

def cycleAdj (a b : Letter) : Prop :=
  (a.val + 1) % 7 = b.val ∨ (b.val + 1) % 7 = a.val

instance (a b : Letter) : Decidable (cycleAdj a b) := by
  unfold cycleAdj
  infer_instance

def antiAdj (a b : Letter) : Prop := a ≠ b ∧ ¬cycleAdj a b

def strongAdj (x y : Word) : Prop :=
  x ≠ y ∧ ∀ k, x k = y k ∨ antiAdj (x k) (y k)

/-- An independent set of size n, presented by an injective enumeration. -/
def hasIndependentSet (n : Nat) : Prop :=
  ∃ f : Fin n → Word, Function.Injective f ∧ ∀ i j, ¬strongAdj (f i) (f j)

def seeds : Vector (Vector Letter 5) 7 :=
  #v[#v[0, 0, 0, 0, 1], #v[0, 0, 1, 1, 5], #v[0, 1, 2, 1, 5],
     #v[0, 1, 4, 2, 1], #v[1, 1, 4, 2, 2], #v[3, 4, 6, 3, 6],
     #v[3, 6, 3, 6, 5]]

/-- Indices 0 through 34 give seven orbits; index 35 gives the zero word. -/
def code (i : Fin 36) (k : Fin 5) : Letter :=
  if h : i.val < 35 then
    (seeds.get ⟨i.val / 5, by omega⟩).get ⟨(k.val + i.val) % 5, by omega⟩
  else 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem separates : ∀ i j : Fin 36, i ≠ j → ∃ k : Fin 5, cycleAdj (code i k) (code j k) := by
  decide +kernel

theorem code_injective : Function.Injective code := by
  intro i j h
  by_cases hij : i = j
  · exact hij
  obtain ⟨k, hk⟩ := separates i j hij
  rw [h] at hk
  unfold cycleAdj at hk
  have h7 := (code j k).isLt
  omega

theorem independent_36 : hasIndependentSet 36 := by
  refine ⟨code, code_injective, ?_⟩
  intro i j h
  have hij : i ≠ j := fun e => h.1 (congrArg code e)
  obtain ⟨k, hk⟩ := separates i j hij
  rcases h.2 k with e | a
  · rw [e] at hk
    unfold cycleAdj at hk
    have h7 := (code j k).isLt
    omega
  · exact a.2 hk

#print axioms independent_36

end SevenAntihole

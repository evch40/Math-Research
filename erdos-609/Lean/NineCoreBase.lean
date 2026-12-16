import FourBase

/-! Walks and the nine-cycle decomposition for a large colour class. -/
namespace FourColours
open Finset
open scoped Classical

def walk (E : Graph) (n : ℕ) (v w : V) : Prop :=
  ∃ f : ℕ → V, f 0 = v ∧ f n = w ∧ ∀ i < n, E (f i) (f (i+1))

variable {E : Graph} {v w z : V} {n m : ℕ}

theorem walk_nil (v : V) : walk E 0 v v :=
  ⟨fun _ => v, rfl, rfl, by simp⟩

theorem walk_step (e : E v w) : walk E 1 v w := by
  refine ⟨fun i => if i = 0 then v else w, rfl, rfl, ?_⟩
  intro i hi
  have : i = 0 := by omega
  subst i
  exact e

theorem walk_append (a : walk E n v w) (b : walk E m w z) : walk E (n+m) v z := by
  obtain ⟨f,hf,ef,af⟩ := a
  obtain ⟨g,hg,eg,ag⟩ := b
  let F (i : ℕ) := if i < n then f i else g (i-n)
  have left (i : ℕ) (hi : i ≤ n) : F i = f i := by
    rcases hi.lt_or_eq with lt|rfl
    · exact ite_eq_left lt
    · simp [F,ef,hg]
  have right (i : ℕ) (hi : n ≤ i) : F i = g (i-n) := ite_eq_right (not_lt.mpr hi)
  refine ⟨F,(left 0 (by omega)).trans hf, ?_, ?_⟩
  · rw [right _ (by omega), Nat.add_sub_cancel_left, eg]
  · intro i hi
    by_cases h : i < n
    · rw [left _ h.le,left _ (by omega)]
      exact af i h
    · rw [right _ (by omega), right _ (by omega), show i+1-n=i-n+1 by omega]
      exact ag _ (by omega)

theorem walk_reverse (h : large E) (a : walk E n v w) : walk E n w v := by
  obtain ⟨f,hf,ef,af⟩ := a
  refine ⟨fun i => f (n-i), ef, by simpa using hf, ?_⟩
  intro i hi
  have t := af (n-(i+1)) (by omega)
  rw [show n-(i+1)+1=n-i by omega] at t
  exact h.1 _ _ t

theorem walk_closed (a : walk E n v v) : closedWalk E n := by
  obtain ⟨f,hf,ef,af⟩ := a
  exact ⟨f,hf.trans ef.symm,af⟩

structure Core (E : Graph) (c : Z → V) (S : Finset V) : Prop where
  inj : Function.Injective c
  edge : ∀ i, E (c i) (c (i+1))
  chord : ∀ i j, E (c i) (c j) → contact i j
  touch : ∀ v i j, E v (c i) → E v (c j) → i=j ∨ i=j+2 ∨ j=i+2
  outside : S = univ \ univ.image c
  size : #S = 8
  bip : ∃ B : V → Bool, ∀ v ∈ S, ∀ w ∈ S, E v w → B v ≠ B w
  bound : ∀ v ∈ S, #(univ.filter fun i => E v (c i)) ≤ 2
  many : 17 ≤ ∑ v ∈ S, #(S.filter (E v))
  extra : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → #(univ.filter fun i => E v (c i)) ≤ 1 →
    #(univ.filter fun i => E w (c i)) ≤ 1 → 21 ≤ ∑ x ∈ S, #(S.filter (E x))

end FourColours

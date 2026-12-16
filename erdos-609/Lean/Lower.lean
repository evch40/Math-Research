import FourUpper
/-!
# A four-colouring with no monochromatic odd cycle shorter than seven

The indexed rows are a fold of the mixed (7,7,7,13) construction in
the companion paper on four antiholes. This proof has no external
mathematical hypotheses.
-/
namespace FourColours
abbrev S := Fin 7

def row (i : V) (j : Fin 4) : S :=
  let w : S × S × S × S :=
    match i.val with
    | 0 => (1, 2, 5, 1)
    | 1 => (6, 4, 4, 3)
    | 2 => (3, 1, 3, 5)
    | 3 => (6, 3, 2, 0)
    | 4 => (0, 1, 2, 0)
    | 5 => (4, 3, 1, 0)
    | 6 => (0, 0, 0, 1)
    | 7 => (5, 0, 6, 1)
    | 8 => (3, 2, 3, 0)
    | 9 => (6, 4, 2, 2)
    | 10 => (3, 1, 1, 4)
    | 11 => (1, 3, 0, 6)
    | 12 => (4, 5, 6, 1)
    | 13 => (0, 6, 2, 1)
    | 14 => (2, 6, 3, 1)
    | 15 => (2, 4, 3, 0)
    | _ => (5, 2, 4, 0)
  match j.val with
  | 0 => w.1
  | 1 => w.2.1
  | 2 => w.2.2.1
  | _ => w.2.2.2

def step (a b : S) : Prop := b = a+1 ∨ b = a+6
instance (x y : S) : Decidable (step x y) := by unfold step; infer_instance

def colouring : Colouring := fun v w =>
  if step (row v 0) (row w 0) then 0
  else if step (row v 1) (row w 1) then 1
  else if step (row v 2) (row w 2) then 2
  else 3

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem symmetric : undirected colouring := by
  unfold undirected
  decide +kernel

private theorem hit : ∀ i : Fin 4, ∀ v w : V, colour colouring i v w → step (row v i) (row w i) := by
  unfold colour
  decide +kernel

private theorem avoid3 : ∀ a b c : S, step a b → step b c → step c a → False := by
  decide +kernel

private theorem avoid5 : ∀ a b c d e : S, step a b → step b c → step c d → step d e → step e a → False := by
  decide +kernel

theorem lower : ∃ c : Colouring, undirected c ∧ ∀ i : Fin 4,
    ∀ n ∈ ([3,5] : List ℕ), ¬ closedWalk (colour c i) n := by
  refine ⟨colouring, symmetric, ?_⟩
  rintro i n hn ⟨f,h0,h⟩
  have a (j) (hj : j < n) := hit i _ _ (h j hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl|rfl
  · have e := a 2 (by decide)
    change step _ (row (f 3) i) at e
    rw [← h0] at e
    exact avoid3 _ _ _ (a 0 (by decide)) (a 1 (by decide)) e
  · have e := a 4 (by decide)
    change step _ (row (f 5) i) at e
    rw [← h0] at e
    exact avoid5 _ _ _ _ _ (a 0 (by decide)) (a 1 (by decide))
      (a 2 (by decide)) (a 3 (by decide)) e

#print axioms lower
end FourColours


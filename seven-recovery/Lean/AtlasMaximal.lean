import Std

/-!
# Maximality of the seven explicit 17-word representatives

These finite checks use the Lean kernel. They neither assume nor establish
that the displayed representatives exhaust the isometry classes.
-/

namespace SevenAtlas
abbrev Letter := Fin 7
structure Word where
  a : Letter
  b : Letter
  c : Letter
  d : Letter
  deriving DecidableEq

def edge (i j : Letter) : Bool := i + 1 == j || j + 1 == i

/-- Separation in one coordinate; at most one agreement. -/
def compatible (x y : Word) : Bool :=
  (edge x.a y.a || edge x.b y.b || edge x.c y.c || edge x.d y.d) &&
  (!(x.a == y.a) || (x.b != y.b && x.c != y.c && x.d != y.d)) &&
  (!(x.b == y.b) || (x.c != y.c && x.d != y.d)) &&
  (!(x.c == y.c) || x.d != y.d)

def atlas : Vector (List Word) 7 := #v[
  [⟨0,0,0,0⟩, ⟨0,1,1,1⟩, ⟨0,2,3,6⟩, ⟨0,3,6,2⟩,
   ⟨1,0,5,6⟩, ⟨1,3,3,5⟩, ⟨1,6,0,4⟩, ⟨2,1,5,0⟩,
   ⟨2,3,0,1⟩, ⟨2,4,2,6⟩, ⟨3,0,4,1⟩, ⟨3,1,2,3⟩,
   ⟨4,4,6,0⟩, ⟨5,2,1,0⟩, ⟨6,2,5,5⟩, ⟨6,5,4,2⟩,
   ⟨6,6,1,6⟩],
  [⟨0,0,0,0⟩, ⟨0,1,1,2⟩, ⟨0,2,3,6⟩, ⟨1,3,4,4⟩,
   ⟨1,4,2,2⟩, ⟨1,5,0,3⟩, ⟨1,6,5,1⟩, ⟨2,0,4,6⟩,
   ⟨2,1,3,3⟩, ⟨2,6,2,4⟩, ⟨3,3,6,3⟩, ⟨3,4,4,1⟩,
   ⟨4,0,1,5⟩, ⟨4,6,4,3⟩, ⟨5,2,1,0⟩, ⟨6,5,5,4⟩,
   ⟨6,6,3,2⟩],
  [⟨0,0,0,0⟩, ⟨0,1,1,2⟩, ⟨0,2,3,6⟩, ⟨1,3,4,4⟩,
   ⟨1,4,2,2⟩, ⟨1,5,0,3⟩, ⟨1,6,5,1⟩, ⟨2,0,4,6⟩,
   ⟨2,1,5,3⟩, ⟨2,6,2,4⟩, ⟨3,3,6,3⟩, ⟨3,4,4,1⟩,
   ⟨4,0,1,5⟩, ⟨4,6,4,3⟩, ⟨5,2,1,0⟩, ⟨6,5,5,4⟩,
   ⟨6,6,3,2⟩],
  [⟨0,0,0,0⟩, ⟨0,1,1,2⟩, ⟨0,2,3,6⟩, ⟨1,3,4,4⟩,
   ⟨1,4,2,2⟩, ⟨1,5,0,5⟩, ⟨1,6,5,1⟩, ⟨2,0,4,6⟩,
   ⟨2,1,3,3⟩, ⟨2,6,2,4⟩, ⟨3,3,6,3⟩, ⟨3,4,4,1⟩,
   ⟨4,0,1,5⟩, ⟨4,6,4,3⟩, ⟨5,2,1,0⟩, ⟨6,5,5,4⟩,
   ⟨6,6,3,2⟩],
  [⟨0,0,0,0⟩, ⟨0,1,1,2⟩, ⟨0,2,3,6⟩, ⟨1,3,4,4⟩,
   ⟨1,4,2,2⟩, ⟨1,5,0,5⟩, ⟨1,6,5,1⟩, ⟨2,0,4,6⟩,
   ⟨2,1,5,3⟩, ⟨2,6,2,4⟩, ⟨3,3,6,3⟩, ⟨3,4,4,1⟩,
   ⟨4,0,1,5⟩, ⟨4,6,4,3⟩, ⟨5,2,1,0⟩, ⟨6,5,5,4⟩,
   ⟨6,6,3,2⟩],
  [⟨0,0,0,0⟩, ⟨0,1,1,2⟩, ⟨0,2,6,4⟩, ⟨0,6,2,5⟩,
   ⟨1,0,4,4⟩, ⟨1,4,0,5⟩, ⟨1,5,5,0⟩, ⟨1,6,6,2⟩,
   ⟨2,1,2,4⟩, ⟨2,2,0,6⟩, ⟨3,0,5,6⟩, ⟨3,6,0,4⟩,
   ⟨4,3,3,1⟩, ⟨5,0,6,5⟩, ⟨5,6,1,3⟩, ⟨6,4,6,3⟩,
   ⟨6,5,4,5⟩],
  [⟨0,0,0,0⟩, ⟨0,1,2,2⟩, ⟨0,2,4,6⟩, ⟨1,4,2,4⟩,
   ⟨1,5,4,1⟩, ⟨1,6,6,5⟩, ⟨2,1,4,3⟩, ⟨2,2,6,0⟩,
   ⟨2,3,1,2⟩, ⟨3,5,1,0⟩, ⟨3,6,3,4⟩, ⟨4,3,5,1⟩,
   ⟨4,4,3,6⟩, ⟨5,0,3,1⟩, ⟨5,6,5,3⟩, ⟨6,4,5,5⟩,
   ⟨6,5,0,2⟩]]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32000 in
theorem checked : ∀ i : Fin 7, ∀ a b c d : Letter,
    (atlas.get i).all (compatible ⟨a,b,c,d⟩) = false := by
  decide +kernel

theorem maximal (i : Fin 7) :
    ¬ ∃ x : Word, ∀ y ∈ atlas.get i, compatible x y = true := by
  rintro ⟨⟨a,b,c,d⟩, h⟩
  have e := List.all_eq_true.mpr h
  rw [checked] at e
  contradiction

def valid (ys : List Word) : Bool :=
  match ys with
  | [] => true
  | h :: t => (t.all (compatible h)) && valid t

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
theorem witnesses : ∀ i : Fin 7,
    (atlas.get i).length = 17 ∧ valid (atlas.get i) = true := by
  decide +kernel

/-- If the first seventeen rows can be carried to one of the displayed
lists by a compatibility-preserving map, no eighteenth row is possible.
The atlas exhaustiveness premise is supplied by the separate search. -/
theorem eighteen_forbidden (c : Fin 18 → Word)
    (pairs : ∀ i j : Fin 18, i ≠ j → compatible (c i) (c j) = true)
    (covered : ∃ (i : Fin 7) (transform : Word → Word),
      (∀ x y : Word, compatible x y = true → compatible (transform x) (transform y) = true) ∧
      (∀ y ∈ atlas.get i, ∃ k : Fin 17, transform (c k.castSucc) = y)) : False := by
  obtain ⟨i, transform, preserves, h⟩ := covered
  apply maximal i
  refine ⟨transform (c 17), ?_⟩
  intro y hy
  obtain ⟨k, rfl⟩ := h y hy
  have hne : (17 : Fin 18) ≠ k.castSucc := by
    intro he
    have ee : 17 = k.val := congrArg Fin.val he
    exact (Nat.ne_of_lt k.isLt) ee.symm
  exact preserves _ _ (pairs 17 k.castSucc hne)

#print axioms eighteen_forbidden
#print axioms maximal
#print axioms witnesses

end SevenAtlas

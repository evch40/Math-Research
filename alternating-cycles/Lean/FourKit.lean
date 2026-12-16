import OddBase

/-!
# A fixed-width substitution on the alternating odd cycles

Each positive letter has four substitutes of length three. Forward arcs
hold uniformly between the corresponding lists, and exposure is preserved.
-/

namespace OddCycle

structure EqualKit (m : Nat) (S : Nat → Rows) : Prop where
  code : ∀ a, Good m a → Code (m+1) 3 (S a)
  arcs : ∀ a b, Good m a → Good m b → Arc m a b →
     ∀ x ∈ S a, ∀ y ∈ S b, Hits (m+1) x y
  marked : ∀ a, Good m a → Mark m a → ∀ w ∈ S a, Marked (m+1) w
  size : ∀ a, Good m a → (S a).length = 4

namespace Four

def src (x : Nat) : Rows :=
  [[x+1,x-1,x-1],[x+2,x+1,x-1],[x-1,x,x+1],[x+1,x-1,x]]

def low (m : Nat) : Rows :=
  [[2*m+1,3,1],[2*m+2,5,3],[1,4,3],[3,1,2]]

def snk (x : Nat) : Rows :=
  [[x,x+2,x+1],[x+2,x+1,x],[x+3,x,x+2],[x+2,x+2,x+2]]

def high (m : Nat) : Rows :=
  [[2*m,2*m+2,2*m+1],[2*m+2,2*m+1,2*m],
   [2*m+1,2*m,2*m+2],[2*m,2*m+2,2*m]]

def S (m a : Nat) : Rows :=
  if a % 2 = 1 then if a = 1 then low m else src (a+1)
  else if a = 2*m then high m else snk a

variable {m a b : Nat}

def allTo (m : Nat) (U V : Rows) : Prop :=
  ∀ x ∈ U, ∀ y ∈ V, Hits m x y

theorem normalSrc (ha : Good m a) (ho : a%2 = 1) : Code (m+1) 3 (src (a+1)) := by
  unfold Good at ha
  simp [Code, Valid, Good, src, List.pairwise_cons, Hits, Arc]
  grind

theorem normalSnk (ha : Good m a) (ho : a%2 = 0) (hl : a ≠ 2*m) : Code (m+1) 3 (snk a) := by
  unfold Good at ha
  simp [Code, Valid, Good, snk, List.pairwise_cons, Hits, Arc]
  grind

theorem firstSrc (hm : 2 ≤ m) : Code (m+1) 3 (low m) := by
  simp [Code, Valid, Good, low, List.pairwise_cons, Hits, Arc]
  grind

theorem lastSnk (hm : 2 ≤ m) : Code (m+1) 3 (high m) := by
  simp [Code, Valid, Good, high, List.pairwise_cons, Hits, Arc]
  grind

theorem normalArcs (ha : Good m a) (hb : Good m b) (hab : Arc m a b) :
    allTo (m+1) (src (a+1)) (snk b) := by
  unfold Good at ha hb
  unfold Arc at hab
  simp [allTo, src, snk, Hits, Arc]
  repeat' apply And.intro
  all_goals omega

theorem firstArcs (_hm : 2 ≤ m) : allTo (m+1) (low m) (snk 2) := by
  simp [allTo, low, snk, Hits, Arc]
  repeat' apply And.intro
  all_goals omega

theorem lastArcs (hm : 2 ≤ m) : allTo (m+1) (src (2*m)) (high m) := by
  simp [allTo, src, high, Hits, Arc]
  repeat' apply And.intro
  all_goals omega

theorem code (hm : 2 ≤ m) (a : Nat) (ha : Good m a) : Code (m+1) 3 (S m a) := by
  unfold S
  split
  · split
    · exact firstSrc hm
    · exact normalSrc ha (by assumption)
  · split
    · exact lastSnk hm
    · exact normalSnk ha (by omega) (by assumption)

theorem cross (hm : 2 ≤ m) (a b : Nat) (ha : Good m a) (hb : Good m b)
    (hab : Arc m a b) : ∀ x ∈ S m a, ∀ y ∈ S m b, Hits (m+1) x y := by
  have h := normalArcs ha hb hab
  unfold Good at ha hb
  unfold Arc at hab
  change allTo (m+1) _ _
  rw [S, ite_eq_left (by omega : a % 2 = 1), S, ite_eq_right (by omega : ¬ b % 2 = 1)]
  split
  · rw [ite_eq_right (by omega : b ≠ 2*m), show b = 2 by omega]
    exact firstArcs hm
  · split
    · rw [show a+1 = 2*m by omega]
      exact lastArcs hm
    · exact h

theorem marked (_hm : 2 ≤ m) (a : Nat) (_ha : Good m a) (h : Mark m a) :
    ∀ w ∈ S m a, Marked (m+1) w := by
  rcases h with rfl | rfl
  · simp [S, low, Marked, Mark]
    grind
  · rw [S, ite_eq_right (by omega : ¬ (2*m)%2 = 1), ite_eq_left rfl]
    simp [high, Marked, Mark]
    grind

theorem size (m a : Nat) : (S m a).length = 4 := by
  unfold S
  split <;> split <;> rfl

end Four

theorem makeEqualKit {m : Nat} (hm : 2 ≤ m) : ∃ S, EqualKit m S :=
  ⟨Four.S m, Four.code hm, Four.cross hm, Four.marked hm, fun a _ => Four.size m a⟩

#print axioms makeEqualKit

end OddCycle

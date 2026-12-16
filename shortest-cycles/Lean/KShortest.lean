import KWalk
import KPath

/-!
# Nonalternating shortest odd cycles in Kneser graphs

For k=td+1, t≥1 and d≥3, *every* orientation of KG(2k+d,k)
has a simple shortest odd cycle of length 2t+3 with its first
three edges directed consecutively. No external coloring
or odd-girth theorem is assumed.
-/

open Finset
namespace Shortest

/-- At a mixed vertex (i+1 modulo n) the two successive edges point
in the same direction around the cycle. This includes wrap-around. -/
def Mixed {V : Type*} (R : V → V → Prop) (n : ℕ) (f : ℕ → V) (i : ℕ) : Prop :=
  (R (f i) (f ((i+1)%n)) ∧ R (f ((i+1)%n)) (f ((i+2)%n))) ∨
  (R (f ((i+2)%n)) (f ((i+1)%n)) ∧ R (f ((i+1)%n)) (f i))

/-- At most one exceptional vertex. For odd cycles this means exactly one. -/
def Alternating {V : Type*} (R : V → V → Prop) (n : ℕ) (f : ℕ → V) : Prop :=
  ∀ i < n, ∀ j < n, Mixed R n f i → Mixed R n f j → i = j

/-- A simple odd cycle, shortest even among all closed odd walks. -/
def ShortestCycle {V : Type*} (E : V → V → Prop) (n : ℕ) (f : ℕ → V) : Prop :=
  3 ≤ n ∧ MinimumOdd E n f ∧ ∀ i < n, ∀ j < n, f i = f j → i = j

theorem not_alternating {V : Type*} {R : V → V → Prop} {n : ℕ} {f : ℕ → V}
    (h : 4 ≤ n) (h1 : R (f 0) (f 1)) (h2 : R (f 1) (f 2)) (h3 : R (f 2) (f 3)) :
    ¬ Alternating R n f := by
  intro alt
  have h0 : Mixed R n f 0 := by
    apply Or.inl
    change R (f 0) (f (1%n)) ∧ R (f (1%n)) (f (2%n))
    rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 2 < n)]
    exact ⟨h1,h2⟩
  have hm : Mixed R n f 1 := by
    apply Or.inl
    change R (f 1) (f (2%n)) ∧ R (f (2%n)) (f (3%n))
    rw [Nat.mod_eq_of_lt (by omega : 2 < n), Nat.mod_eq_of_lt (by omega : 3 < n)]
    exact ⟨h2,h3⟩
  exact Nat.zero_ne_one (alt 0 (by omega) 1 (by omega) h0 hm)

variable {α : Type*} [LinearOrder α] {U : Finset α} {k d t : ℕ}
    {R : Vertex U k → Vertex U k → Prop}

/-- Section 5, Question 2 of Almási and Simonyi: uniform negative family. -/
theorem directed_shortest (ht : 1 ≤ t) (hd : 3 ≤ d) (hk : k = t*d+1)
    (hu : U.card = 2*k+d) (orient : Orientation (kg U k) R) :
    ∃ f : ℕ → Vertex U k, ShortestCycle (kg U k) (2*t+3) f ∧
      R (f 0) (f 1) ∧ R (f 1) (f 2) ∧ R (f 2) (f 3) ∧
      ¬ Alternating R (2*t+3) f := by
  have pos := Nat.mul_pos ht (by omega : 0 < d)
  obtain ⟨A,B,C,D,ab,bc,cd,overlap⟩ := directed_three (by omega : 2 ≤ k) hd hu orient
  obtain ⟨g,gd,ga,step⟩ := close_even (t := t) hu D A (by rw [inter_comm]; omega)
  let f : ℕ → Vertex U k
    | 0 => A
    | 1 => B
    | 2 => C
    | j+3 => g j
  have e : f 3 = D := gd
  have cl : Closed (kg U k) (2*t+3) f := by
    refine ⟨?_,ga⟩
    intro i hi
    match i with
    | 0 => exact (orient.cover A B).mpr (.inl ab)
    | 1 => exact (orient.cover B C).mpr (.inl bc)
    | 2 => rw [show 2+1 = 3 by rfl, e]; exact (orient.cover C D).mpr (.inl cd)
    | j+3 => exact step j (by omega)
  have min := minimum_of_closed hu hk cl
  have last : R (f 2) (f 3) := by rw [e]; exact cd
  exact ⟨f,⟨by omega,min,min.injective⟩,ab,bc,last,
    not_alternating (by omega : 4 ≤ 2*t+3) ab bc last⟩

/-- A concrete counterexample on the 4-subsets of an 11-element set. -/
theorem kg_eleven (hu : U.card = 11) {S : Vertex U 4 → Vertex U 4 → Prop}
    (orient : Orientation (kg U 4) S) :
    ∃ f, ShortestCycle (kg U 4) 5 f ∧ ¬ Alternating S 5 f := by
  obtain ⟨f,h,_,_,_,ha⟩ := directed_shortest (t := 1) (d := 3)
    (by decide) (by decide) rfl hu orient
  exact ⟨f,h,ha⟩

#print axioms directed_shortest
#print axioms kg_eleven

end Shortest

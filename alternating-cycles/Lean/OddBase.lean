import Std

/-!
# Ordered words on the alternating directed odd cycles

Positive words use letters 1 through 2m. A marked word admits an
incoming arc from the all-zero word. A proposed substitution must send
each arc to a complete directed rectangle and preserve weighted mass.
-/

namespace OddCycle

abbrev Word := List Nat
abbrev Rows := List Word

def Arc (m a b : Nat) : Prop :=
  (a = 0 ∧ (b = 1 ∨ b = 2*m)) ∨ (a % 2 = 1 ∧ (b = a+1 ∨ b+1 = a) ∧ 0 < b)

def Hits (m : Nat) : Word → Word → Prop
  | a::u, b::v => Arc m a b ∨ Hits m u v
  | _, _ => False

def Good (m a : Nat) : Prop := 0 < a ∧ a ≤ 2*m

def Valid (m d : Nat) (w : Word) : Prop :=
  w.length = d ∧ ∀ a ∈ w, Good m a

def Mark (m a : Nat) : Prop := a = 1 ∨ a = 2*m

def Marked (m : Nat) (w : Word) : Prop := ∃ a ∈ w, Mark m a

def Code (m d : Nat) (P : Rows) : Prop :=
  (∀ w ∈ P, Valid m d w) ∧ P.Pairwise (Hits m)

def wt (t : Nat) : Word → Nat
  | [] => 1
  | a :: w => (if a % 2 = 0 then t else 1) * wt t w

def mass (t : Nat) (P : Rows) : Nat := (P.map (wt t)).sum

structure Family (m d : Nat) (P : Rows) : Prop where
  code : Code m d P
  marked : ∀ w ∈ P, Marked m w
  weight : ∀ t, mass t P = (1+t)^d

structure Kit (m k : Nat) (S : Nat → Rows) : Prop where
  code : ∀ a, Good m a → Code (m+1) k (S a)
  arcs : ∀ a b, Good m a → Good m b → Arc m a b →
     ∀ x ∈ S a, ∀ y ∈ S b, Hits (m+1) x y
  marked : ∀ a, Good m a → Mark m a → ∀ w ∈ S a, Marked (m+1) w
  weight : ∀ a, Good m a → ∀ t, mass t (S a) =
     if a % 2 = 0 then (1+t)^k - 1 else 1

theorem wt_append (t : Nat) (u v : Word) : wt t (u ++ v) = wt t u * wt t v := by
  induction u with
  | nil => simp [wt]
  | cons a u ih => simp only [List.cons_append, wt, ih, Nat.mul_assoc]

theorem mass_append (t : Nat) (P Q : Rows) : mass t (P ++ Q) = mass t P + mass t Q := by
  simp [mass]

end OddCycle

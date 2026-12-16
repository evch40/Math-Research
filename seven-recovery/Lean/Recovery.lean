import Std

/-!
# Two-symbol recovery and zero-error separation in five uses

The 28 messages are the four cosets of the line spanned by 01123
with representatives 00000, 11630, 25210 and 63420 in (Z/7Z)^5.
The proofs below reduce the two finite tests in the Lean kernel.
They do not depend on an external list, solver or maximality claim.
-/

namespace SevenRecovery

abbrev Symbol := Fin 7
abbrev Word := Fin 5 → Symbol

def generators : Vector (Vector Symbol 5) 4 :=
  #v[#v[0, 0, 0, 0, 0], #v[1, 1, 6, 3, 0],
     #v[2, 5, 2, 1, 0], #v[6, 3, 4, 2, 0]]

def step : Vector Symbol 5 := #v[0, 1, 1, 2, 3]

def encode (m : Fin 28) (i : Fin 5) : Symbol :=
  (generators.get ⟨m.val / 7, by omega⟩).get i +
    (⟨m.val % 7, by omega⟩ : Symbol) * step.get i

def Separates (u v : Word) : Prop :=
  ∃ i : Fin 5, (u i + 1 = v i) ∨ (v i + 1 = u i)

def Recovers {n : Nat} (c : Fin n → Word) : Prop :=
  ∀ i j : Fin 5, i ≠ j → Function.Injective (fun m => (c m i, c m j))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem zero_error : ∀ m n : Fin 28, m ≠ n → Separates (encode m) (encode n) := by
  unfold Separates
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
theorem collision : ∀ m n : Fin 28, ∀ i j : Fin 5,
    encode m i = encode n i → encode m j = encode n j → i = j ∨ m = n := by
  decide +kernel

theorem two_symbols : Recovers encode := by
  intro i j h m n hmn
  exact (collision m n i j (congrArg Prod.fst hmn) (congrArg Prod.snd hmn)).resolve_left h

theorem lower_bound :
    ∃ c : Fin 28 → Word, Function.Injective c ∧ Recovers c ∧
      ∀ m n, m ≠ n → Separates (c m) (c n) := by
  refine ⟨encode, ?_, two_symbols, zero_error⟩
  intro m n h
  exact two_symbols 0 1 (by decide) (congrArg (fun x : Word => (x 0, x 1)) h)

#print axioms lower_bound

/-!
For two cosets with fifth coordinate normalized to zero, all seven offsets
must separate and have at most one zero. These are the two local tests
in the translation-period classification; changes of frame and the
subsequent path argument are in the paper.
-/

def admissible (a b c d e : Symbol) : Bool :=
  ((if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) +
    (if c = 0 then 1 else 0) + (if d = 0 then 1 else 0) +
    (if e = 0 then 1 else 0) ≤ 1 : Prop) &&
  (a == 1 || a == 6 || b == 1 || b == 6 || c == 1 ||
   c == 6 || d == 1 || d == 6 || e == 1 || e == 6)

/- In direction (1,1,r,2,3) a fourth difference 3 is impossible.
Difference -3 follows by reversing the pair, and 0 repeats two letters. -/
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem no_three :
    ∀ r : Symbol, r = 1 ∨ r = 2 → ∀ a b c : Symbol,
    ¬ ∀ t : Symbol,
      admissible (a+t) (b+t) (c+r*t) (3+2*t) (3*t) = true := by
  decide +kernel

/- If the first difference does not separate and is nonzero,
it has the same effect as the constant 2. -/
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem far_pair :
    ∀ b c d : Symbol,
      (∀ t : Symbol, admissible 2 (b+t) (c+t) (d+2*t) (3*t) = true) ↔
       ((b = 2 ∧ c = 5) ∨ (b = 5 ∧ c = 2)) ∧ (d = 1 ∨ d = 6) := by
  decide +kernel

#print axioms no_three
#print axioms far_pair

end SevenRecovery

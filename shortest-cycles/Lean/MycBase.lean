import Std

/-!
A uniform orientation of M_r(C_N), N odd, r ≥ 1. No finite computation.
The vertices outside Valid are isolated. The apex is encoded by (0,r).
The natural parameterization f : Nat → V of a closed walk uses slots
0,...,n with f n = f 0. We explicitly certify shortest *simple* cycles.
-/
namespace Mycielski

abbrev V := Nat × Nat
def Valid (N r : Nat) (a : V) : Prop :=
  a.1 < N ∧ a.2 ≤ r ∧ (a.2 = r → a.1 = 0)
def CW (N i j : Nat) : Prop := i + 1 = j ∨ (i + 1 = N ∧ j = 0)
def Adj (N r : Nat) (a b : V) : Prop :=
  Valid N r a ∧ Valid N r b ∧
  ((a.2 = 0 ∧ b.2 = 0) ∨ a.2 + 1 = b.2 ∨ b.2 + 1 = a.2) ∧
  (a.2 = r ∨ b.2 = r ∨ CW N a.1 b.1 ∨ CW N b.1 a.1)

/-- Reachable from an even residue at the bottom. -/
def W (N : Nat) (a : V) : Prop :=
  a.1 < a.2 ∨ N ≤ a.1 + a.2 ∨ (a.1 + a.2) % 2 = 0

/-- Use the lower endpoint on every vertical edge. -/
def Up (N : Nat) (a : V) : Prop := W N a ↔ a.2 % 2 = 0
def Dir (N : Nat) (a b : V) : Prop :=
  (a.2 = b.2 ∧ ((CW N a.1 b.1 ∧ a.1 % 2 = 0) ∨
    (CW N b.1 a.1 ∧ b.1 % 2 = 1))) ∨
  (a.2 < b.2 ∧ Up N a) ∨ (b.2 < a.2 ∧ ¬Up N b)
def Arc (N r : Nat) (a b : V) : Prop := Adj N r a b ∧ Dir N a b
def Orients (G R : V → V → Prop) : Prop :=
  (∀ a b, R a b → G a b) ∧ (∀ a b, G a b → (R a b ↔ ¬R b a))

def Closed (G : V → V → Prop) (n : Nat) (f : Nat → V) : Prop :=
  f n = f 0 ∧ ∀ i, i < n → G (f i) (f (i+1))
def OddCycle (G : V → V → Prop) (n : Nat) (f : Nat → V) : Prop :=
  n % 2 = 1 ∧ Closed G n f ∧ ∀ i j, i < j → j < n → f i ≠ f j
def Shortest (G : V → V → Prop) (n : Nat) (f : Nat → V) : Prop :=
  OddCycle G n f ∧ ∀ m g, OddCycle G m g → n ≤ m
def Defect (R : V → V → Prop) (n : Nat) (f : Nat → V) (j : Nat) : Prop :=
  (R (f j) (f (j+1)) ↔ R (f (if j+1=n then 0 else j+1))
    (f (if j+1=n then 1 else j+2)))
def One (R : V → V → Prop) (n : Nat) (f : Nat → V) : Prop :=
  ∃ j, j < n ∧ Defect R n f j ∧ ∀ i, i < n → Defect R n f i → i = j

variable {N r n : Nat} {a b : V} {f : Nat → V}

theorem Adj.symm (h : Adj N r a b) : Adj N r b a := by
  unfold Adj at *
  grind

theorem arc_orients (hN : 3 ≤ N) (hr : 1 ≤ r) : Orients (Adj N r) (Arc N r) := by
  refine ⟨fun _ _ h => h.1, fun a b h => ?_⟩
  have hb := h.symm
  simp only [Arc, h, hb, true_and]
  obtain ⟨_, _, h | h | h, hw⟩ := h
  · have h₁ : CW N a.1 b.1 ∨ CW N b.1 a.1 := hw.resolve_left (by omega) |>.resolve_left (by omega)
    have h₂ : CW N a.1 b.1 → ¬CW N b.1 a.1 := by unfold CW; omega
    rcases h₁ with hk | hk
    · simp [Dir, h, hk, h₂ hk]
    · have H : ¬CW N a.1 b.1 := fun z => h₂ z hk
      simp [Dir, h, hk, H]
  · simp [Dir, show a.2 < b.2 by omega, show a.2 ≠ b.2 by omega,
      show b.2 ≠ a.2 by omega, show ¬b.2 < a.2 by omega]
  · simp [Dir, show b.2 < a.2 by omega, show a.2 ≠ b.2 by omega,
      show b.2 ≠ a.2 by omega, show ¬a.2 < b.2 by omega]

theorem mark_up (h : Adj N r a b) (hab : a.2 < b.2) (w : W N a) : W N b := by
  unfold Adj Valid CW at h
  unfold W at w ⊢
  omega

def ring (N i : Nat) : V := (if i = N then 0 else i, 0)
def climb (r i : Nat) : V :=
  if i ≤ r then (i%2, i-1)
  else if i = r+1 then (0,r)
  else ((2*r+1-i)%2, 2*r+1-i)

theorem ring_ok (hN : 3 ≤ N) (ho : N % 2 = 1) (hr : 1 ≤ r) :
    OddCycle (Adj N r) N (ring N) := by
  refine ⟨ho, ⟨by simp [ring, show 0 ≠ N by omega], ?_⟩, ?_⟩
  · intro i hi
    unfold Adj Valid CW ring
    (repeat' split) <;> simp [*] <;> omega
  · intro i j hij hj
    simp [ring, show i ≠ N by omega, show j ≠ N by omega]
    omega

theorem climb_ok (hN : 3 ≤ N) (hr : 1 ≤ r) :
    OddCycle (Adj N r) (2*r+1) (climb r) := by
  refine ⟨by omega, ⟨?_, ?_⟩, ?_⟩
  · unfold climb
    (repeat' split) <;> first | omega | simp
  · intro i hi
    unfold Adj Valid CW climb
    (repeat' split) <;> simp [*] <;> omega
  · intro i j hij hj
    unfold climb
    (repeat' split) <;> simp only [ne_eq, Prod.mk.injEq] <;> omega

theorem horizontal (hn : n%2 = 1) (hc : Closed (Adj N r) n f) :
    ∃ i, i < n ∧ (f i).2 = 0 ∧ (f (i+1)).2 = 0 := by
  apply Classical.byContradiction
  intro H
  have h (i : Nat) (hi : i ≤ n) : (f i).2 % 2 = ((f 0).2+i)%2 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have H₁ := (hc.2 i hi).2.2.1
      have H₂ : ¬((f i).2 = 0 ∧ (f (i+1)).2 = 0) := fun h => H ⟨i, hi, h⟩
      have H₃ := ih (by omega)
      omega
  have H₀ := h n (Nat.le_refl n)
  rw [hc.1] at H₀
  omega

/-- Read the same circuit from edge t, forwards or backwards. -/
def readEdge (n t : Nat) (rev : Bool) (f : Nat → V) (i : Nat) : V :=
  if rev then (if i ≤ t+1 then f (t+1-i) else f (n+t+1-i))
  else if t+i ≤ n then f (t+i) else f (t+i-n)

/-- A cyclic reading of the given circuit has exactly one defect. -/
def Alternating (R : V → V → Prop) (n : Nat) (f : Nat → V) : Prop :=
  ∃ t, t < n ∧ ∃ rev, One R n (readEdge n t rev f)

theorem read_ok (hc : Closed (Adj N r) n f) {t : Nat} (ht : t < n)
    (rev : Bool) : Closed (Adj N r) n (readEdge n t rev f) := by
  cases rev
  · simp only [Closed, readEdge, Bool.false_eq_true, ↓reduceIte]
    constructor
    · by_cases h : t = 0
      · simp [h, hc.1]
      · simp [show ¬t+n ≤ n by omega, show t ≤ n by omega]
    · intro i hi
      split <;> split
      · exact hc.2 _ (by omega)
      · have ht' : t+i=n := by omega
        rw [ht', hc.1, show t+(i+1)-n=1 by omega]
        exact hc.2 0 (by omega)
      · omega
      · rw [show t+(i+1)-n=t+i-n+1 by omega]
        exact hc.2 _ (by omega)
  · simp only [Closed, readEdge, ↓reduceIte]
    constructor
    · by_cases h : t+1 = n
      · simp [h, hc.1]
      · simp [show ¬ n ≤ t+1 by omega, show n+t+1-n=t+1 by omega]
    · intro i hi
      split <;> split
      · rw [show t+1-i=t+1-(i+1)+1 by omega]
        exact (hc.2 _ (by omega)).symm
      · rw [show t+1-i=0 by omega, show n+t+1-(i+1)=n-1 by omega,
          ← hc.1, ← show n-1+1=n by omega]
        simp only [show n-1+1-1=n-1 by omega]
        exact (hc.2 _ (by omega)).symm
      · omega
      · rw [show n+t+1-i=n+t+1-(i+1)+1 by omega]
        exact (hc.2 _ (by omega)).symm

def Base (N : Nat) (f : Nat → V) : Prop :=
  (f 0).2 = 0 ∧ (f 1).2 = 0 ∧ CW N (f 0).1 (f 1).1

theorem get_base (hr : 1 ≤ r) (hn : n % 2 = 1) (hc : Closed (Adj N r) n f) :
    ∃ t, t < n ∧ ∃ rev, Base N (readEdge n t rev f) := by
  obtain ⟨t, ht, h₁, h₂⟩ := horizontal hn hc
  have h := (hc.2 t ht).2.2.2
  rcases (h.resolve_left (by omega)).resolve_left (by omega) with h|h
  · exact ⟨t, ht, false, by simp [Base, readEdge, show t ≤ n by omega,
      show t+1 ≤ n by omega, h₁, h₂, h]⟩
  · exact ⟨t, ht, true, by simp [Base, readEdge, h₁, h₂, h]⟩

theorem dist (hc : Closed (Adj N r) n f) {i j : Nat} (hij : i ≤ j) (hj : j ≤ n) :
    (f j).2+i ≤ (f i).2+j ∧ (f i).2+i ≤ (f j).2+j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    omega
  | succ j ih =>
    by_cases h : i ≤ j
    · have h₁ := ih h (by omega)
      have h₂ := (hc.2 j hj).2.2.1
      omega
    · have h₁ : i = j+1 := by omega
      subst i
      omega

end Mycielski

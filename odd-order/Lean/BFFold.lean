import BFOrder

/-! Folded cubes in the even-parity representation. A step changes all
bits except one. An odd closed walk must exempt every coordinate. -/
namespace BFN.Sweep
open Finset
abbrev BitVec (g : ℕ) := Fin g → Bool
variable {g ℓ r : ℕ}

def Adj (x y : BitVec g) : Prop :=
  ∃ i : Fin g, ∀ j : Fin g, x j = y j ↔ j = i

def On (S : Finset (BitVec g)) (x y : ↥S) := Adj x.val y.val

theorem symmetric (S : Finset (BitVec g)) :
    ∀ ⦃x y⦄, On S x y → On S y x := by
  rintro x y ⟨i,hi⟩
  exact ⟨i,fun j => eq_comm.trans (hi j)⟩

theorem track {S : Finset (BitVec g)} {u v : ↥S} {n : ℕ}
    (w : Walk (On S) n u v) :
    ∃ T : Finset (Fin g), #T ≤ n ∧
      ∀ j ∉ T, (u.val j = v.val j ↔ n%2=0) := by
  induction w with
  | nil => exact ⟨∅,le_rfl,fun _ _ => by simp⟩
  | @cons n u z v h _ ih =>
    obtain ⟨i,hi⟩ := h
    obtain ⟨T,hT,out⟩ := ih
    refine ⟨insert i T, (card_insert_le _ _).trans (by omega),?_⟩
    intro j hj
    rw [mem_insert,not_or] at hj
    have h₁ := (hi j).not.mpr hj.1
    have h₂ := out j hj.2
    revert h₁ h₂
    cases u.val j <;> cases z.val j <;> cases v.val j <;> simp <;> omega

theorem length_bound {S : Finset (BitVec g)} {u : ↥S} {n : ℕ}
    (w : Walk (On S) n u u) (hn : n%2=1) : g ≤ n := by
  obtain ⟨T,hT,h⟩ := track w
  have eq : T = univ := eq_univ_of_forall fun j => by
    by_contra hj
    have := (h j hj).mp rfl
    omega
  simpa [eq] using hT

theorem irreflexive (S : Finset (BitVec g)) (h : 1 < g) :
    ∀ x, ¬On S x x := by
  intro x e
  have := length_bound (Walk.single e) rfl
  omega

def L (s : ℕ) (j : Fin g) : Bool :=
  (decide (s%2=1)) ^^ (decide (j.val<s))

def pair (g a b : ℕ) : BitVec g := fun j => L a j ^^ L b j
def base (g : ℕ) : BitVec g := fun _ => false

theorem pair_sym (a b : ℕ) : pair g a b = pair g b a := by
  funext j
  exact Bool.xor_comm _ _

@[simp] theorem pair_self (a : ℕ) : pair g a a = base g := by
  funext j
  exact Bool.xor_self _

theorem pair_wrap (a : ℕ) (h : g%2=1) : pair g a g = pair g a 0 := by
  funext j
  simp [pair,L,h,j.isLt]

theorem pair_step (a b : ℕ) (h : a < g) :
    Adj (pair g a b) (pair g (a+1) b) := by
  refine ⟨⟨a,h⟩, fun j => ?_⟩
  simp only [pair,Bool.xor_left_inj,Fin.ext_iff,L]
  by_cases p : a%2=1
  · have q : ¬ (a+1)%2=1 := by omega
    by_cases x : j.val<a <;> by_cases y : j.val<a+1 <;> simp [p,q,x,y] <;> omega
  · have q : (a+1)%2=1 := by omega
    by_cases x : j.val<a <;> by_cases y : j.val<a+1 <;> simp [p,q,x,y] <;> omega

#print axioms length_bound
end BFN.Sweep

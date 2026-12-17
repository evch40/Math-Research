import SGReduction
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.Chain

/-! ## Cyclic incidence words and dihedral wedge scores -/

namespace Shortest.Tel

abbrev Word := List ℕ
abbrev Wedge := List (Bool × Bool × Bool)

def proj (g j : ℕ) (W : Word) : Wedge :=
  W.map fun a => (a.testBit ((j+g-1)%g),a.testBit j,a.testBit ((j+1)%g))

def swap (x : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (x.2.2,x.2.1,x.1)

structure Inv {g : ℕ} (D : Wedge → ZMod g) : Prop where
  rot : ∀ A B, D (A++B) = D (B++A)
  rev : ∀ A, D A.reverse = D A
  flip : ∀ A, D (A.map swap) = D A

def score {g : ℕ} (D : Wedge → ZMod g) (W : Word) :=
  ∑ j ∈ Finset.range g, D (proj g j W)

structure Valid (g n k : ℕ) (W : Word) : Prop where
  len : W.length = n
  size : ∀ j < g, W.countP (fun a => a.testBit j) = k
  indep : ∀ a ∈ W, ∀ j < g, a.testBit j = true → a.testBit ((j+1)%g) = false
  stable : ∀ j < g, ((W.map fun a => a.testBit j) ++
    (W.map fun a => a.testBit j).take 1).IsChain (fun x y => x = true → y = false)

def rep {α : Type*} (W : List α) : ℕ → List α
  | 0 => []
  | n+1 => W ++ rep W n

def word {α : Type*} (X A Y B : List α) (m t : ℕ) : List α :=
  rep X m ++ A ++ rep Y t ++ B

end Shortest.Tel

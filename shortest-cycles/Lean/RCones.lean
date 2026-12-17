import RWidth

/-!
# Covering a ray by affine domains

Small positions on a variable ray use one cone per parity of h.
For the remaining positions use the parities and half-sizes of the
two nonnegative slacks.  Trees may subdivide a free variable at zero
any finite number of times.  A successful check covers every legal pair.
-/

namespace Shortest.Tel.Master.Ribbon
open Aff

def xZero (z : Aff) : Aff := ⟨z.b, 0, z.t⟩
def xPos (z : Aff) : Aff := ⟨z.b+z.s, z.s, z.t⟩
def yZero (z : Aff) : Aff := ⟨z.b, z.s, 0⟩
def yPos (z : Aff) : Aff := ⟨z.b+z.t, z.s, z.t⟩

def inspect (P : Aff → Aff → Link → Bool) : Tree → Aff → Aff → Bool
  | .leaf w, a, b => P a b w
  | .x l r, a, b => inspect P l (xZero a) (xZero b) && inspect P r (xPos a) (xPos b)
  | .y l r, a, b => inspect P l (yZero a) (yZero b) && inspect P r (yPos a) (yPos b)

def basic (δ i : ℕ) : Aff × Aff := (⟨5+δ,2,0⟩,⟨i,0,0⟩)

def pair (k δ ε : ℕ) : Aff × Aff := (⟨5+δ+ε,2,2⟩,⟨k+δ,2,0⟩)

def initial (c : Option ℕ) : List (Aff × Aff) :=
  (List.range 2).flatMap fun δ =>
    match c with
    | none => [basic δ 0]
    | some k => (List.range k).map (basic δ) ++ (List.range 2).map (pair k δ)

def forest (P : Aff → Aff → Link → Bool) : List (Aff × Aff) → List Tree → Bool
  | [], [] => true
  | z :: zs, t :: ts => inspect P t z.1 z.2 && forest P zs ts
  | _, _ => false

def passes (P : Aff → Aff → Link → Bool) (c : Option ℕ) (ts : List Tree) : Bool :=
  forest P (initial c) ts

variable {P : Aff → Aff → Link → Bool}

private theorem found {t : Tree} {a b : Aff} (p : Point) (ok : inspect P t a b) :
    ∃ u v : Aff, ∃ q : Point, ∃ w : Link, eval q u = eval p a ∧
      eval q v = eval p b ∧ P u v w := by
  induction t generalizing a b p with
  | leaf w => exact ⟨a,b,p,w,rfl,rfl,ok⟩
  | x l r il ir =>
    simp only [inspect,Bool.and_eq_true] at ok
    obtain ⟨_|i,j⟩ := p
    · simpa [xZero,eval] using il (0,j) ok.1
    · have step (z : Aff) : eval (i,j) (xPos z) = eval (i+1,j) z := by
        simp [eval,xPos,mul_add]; omega
      simpa only [step] using ir (i,j) ok.2
  | y l r il ir =>
    simp only [inspect,Bool.and_eq_true] at ok
    obtain ⟨i,_|j⟩ := p
    · simpa [yZero,eval] using il (i,0) ok.1
    · have step (z : Aff) : eval (i,j) (yPos z) = eval (i,j+1) z := by
        simp [eval,yPos,mul_add]; omega
      simpa only [step] using ir (i,j) ok.2

private theorem tree_for {zs : List (Aff × Aff)} {ts : List Tree}
    (ok : forest P zs ts) {z : Aff × Aff} (hz : z ∈ zs) :
    ∃ t, inspect P t z.1 z.2 := by
  induction zs generalizing ts with
  | nil => contradiction
  | cons a zs ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      rw [forest,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ⟨t,ok.1⟩
      · exact ih ok.2 hz

theorem initial_cover {c : Option ℕ} {h i : ℕ} (hh : 5 ≤ h) (hi : i < width c h) :
    ∃ z ∈ initial c, ∃ p : Point, eval p z.1 = h ∧ eval p z.2 = i := by
  cases c with
  | none =>
    have hz : i=0 := by rw [width] at hi; omega
    refine ⟨basic ((h-5)%2) 0,List.mem_flatMap.mpr ⟨(h-5)%2, List.mem_range.mpr
      (by omega),List.mem_cons_self⟩,((h-5)/2,0),?_⟩
    simp only [basic,eval]
    omega
  | some k =>
    rw [width] at hi
    by_cases he : i < k
    · refine ⟨basic ((h-5)%2) i,List.mem_flatMap.mpr ⟨(h-5)%2,List.mem_range.mpr
        (by omega),List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_range.mpr he,rfl⟩)⟩,
        ((h-5)/2,0),?_⟩
      simp only [basic,eval]
      omega
    · let a := i-k
      let b := h+k-5-i
      refine ⟨pair k (a%2) (b%2),List.mem_flatMap.mpr ⟨a%2,List.mem_range.mpr
        (by omega),List.mem_append_right _ (List.mem_map.mpr ⟨b%2,List.mem_range.mpr
          (by omega),rfl⟩)⟩,(a/2,b/2),?_⟩
      simp only [pair,eval,a,b]
      omega

theorem passes_spec {c : Option ℕ} {ts : List Tree} {h i : ℕ}
    (ok : passes P c ts) (hh : 5 ≤ h) (hi : i < width c h) :
    ∃ a b : Aff, ∃ p : Point, ∃ w : Link,
      eval p a = h ∧ eval p b = i ∧ P a b w := by
  obtain ⟨z,hz,p,ha,hb⟩ := initial_cover hh hi
  obtain ⟨t,ht⟩ := tree_for ok hz
  exact ha ▸ hb ▸ found p ht

#print axioms passes_spec
end Shortest.Tel.Master.Ribbon

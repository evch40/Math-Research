import MasterMask
import TelCheck

/-! ## A common parametrization of the twenty projection templates

The template indices are zero based: A is 0, ..., T is 19.
Coordinate j of a column is stored as bit j. The twenty families are
those in Section 3 of the paper.
-/

namespace Shortest.Tel.Master

open Tile Finset

def gir (h : ℕ) := 2*h+1

def phase (h : ℕ) (q : ℤ) : ℕ := (q % (gir h : ℤ)).toNat

def mask (h : ℕ) (q : ℤ) (drops : List ℤ) : ℕ :=
  mkCol (gir h) fun j =>
    decide (∃ u < h, phase h (q + 2*(u : ℤ)) = j) &&
      !(drops.any fun z => phase h (q + z) == j)

def runF (h : ℕ) (l r : ℤ) : Word :=
  (List.range (r-l+1).toNat).map (fun i : ℕ => mask h (l+(i : ℤ)) [])

def runB (h : ℕ) (r l : ℤ) : Word := (runF h l r).reverse

def terms (h r : ℕ) : Word × Word × Word × Word :=
  let g := (gir h : ℤ)
  let a := (h : ℤ)
  let F := runF h
  let B := runB h
  let u := fun i => [mask h i [0]]
  let d := fun i => [mask h i [0,2]]
  let P := F 0 (g-1)
  let J := u (-2)
  let H := B (g-2) 5
  let t := fun A i C => (P,A,B i (i-g+1),C)
  let s := fun A => (P,A,[],[])
  match r with
  | 0 => t (F 0 (a-2) ++ u (a-1) ++ F (a+2) (g-2)) (-1)
      (B (g-1) (a+1) ++ u (a-2) ++ B (a-3) (-1))
  | 1 => t (F 0 (a-3) ++ u (a-2) ++ F (a+1) (g-2)) (-3)
      (B (g-1) (a+2) ++ u (a-1) ++ B (a-2) (-1))
  | 2 => t (u 0 ++ F 3 a) (a+1) (F (a+1) (g-1) ++ u 0 ++ F 3 (g-1))
  | 3 => t (u 0 ++ F 3 (g-2)) (-3) (B (g-1) (a+2) ++ u (a-1) ++ B (a-2) (-1))
  | 4 => t J (-3) (B (g-3) (-1) ++ u (-4) ++ B (g-5) 1)
  | 5 => t (u 0 ++ F 3 (a+1)) (a+2) (F (a+2) g ++ u 1 ++ F 4 (g-1))
  | 6 => t (u 0 ++ F 3 a) (a+1) (F (a+1) (g-2) ++ u (-1) ++ F 2 (g-1))
  | 7 => t J (-3) (B (g-3) (a+2-g) ++ u (a-1) ++ B (a-2) 1)
  | 8 => s (d 0 ++ F 5 (2*g-1))
  | 9 => t J (-3) (B (g-3) 0 ++ u 1 ++ F 4 (g-1))
  | 10 => t J (-3) (B (g-3) 4 ++ u 1 ++ F 0 (g-1))
  | 11 => t J (-3) (B (g-3) 1 ++ u 0 ++ F 3 (g-1))
  | 12 => t J (-3) (B (g-3) 3 ++ u 0 ++ F 1 (g-1))
  | 13 => s (H ++ d 0 ++ F (-1) (g-1))
  | 14 => s (H ++ u 2 ++ u (-1) ++ F 0 (g-1))
  | 15 => s (B (g-2) 4 ++ d (-1) ++ F 0 (g-1))
  | 16 => s (u 0 ++ u 3 ++ F 6 (2*g-1))
  | 17 => s ([mask h 0 [2], mask h 5 [g-5]] ++ F 6 (2*g-1))
  | 18 => s (J ++ F 1 (g-2) ++ B (g-3) (a+1) ++ u (a-2) ++ B (a-3) (-1))
  | _ => s (J ++ F 1 (g-2) ++ u (-5) ++ B (g-6) (-1))

def coef (h r : ℕ) : ℤ :=
  match r with
  | 0 | 1 | 4 | 11 | 14 => 1
  | 2 | 3 | 7 | 12 | 13 | 15 => -1
  | 5 | 16 => -(h : ℤ)
  | 6 => (h : ℤ)
  | 8 => 1-(h : ℤ)
  | 9 | 17 => -2
  | 10 => 2
  | 18 => -3
  | _ => 3

abbrev single (r : ℕ) := r = 8 ∨ 13 ≤ r

inductive Tag | U | L | C deriving DecidableEq

def cut (h r j : ℕ) : Option Bool :=
  let g := gir h
  let a := j ≤ h-3 ∨ j = g-1
  let b := h-1 ≤ j ∧ j ≤ g-4
  match r with
  | 0 => if a then some false else if b then some true else none
  | 1 | 3 => if a then some true else none
  | 2 => if 1 ≤ j ∧ j ≤ g-3 then some false else none
  | 4 => if a ∨ b then some true else none
  | 5 => if 2 ≤ j ∧ j ≤ g-2 then some false else none
  | 6 => if j ≤ g-2 then some false else none
  | 7 => if j ≤ g-4 ∨ j = g-1 then some true else none
  | 9 | 10 | 11 | 12 =>
    if r = 10 ∧ j = g-1 then some false
    else if (if 11 ≤ r then 1 else 2) ≤ j ∧ j ≤ g-4 ∧ j ≠ h-1 then some true
    else none
  | _ => none

def raw (h r j : ℕ) : Tile :=
  let (X,A,Y,B) := terms h r
  let p := proj (gir h) j
  if single r then one (p X) (p A) else two (p X) (p A) (p Y) (p B)

def refineTile (sign : Option Bool) (z : Tile) (tag : Tag) : Tile :=
  match tag, z with
  | .U, _ => z
  | _, one x a => one x a
  | .L, two x a y b =>
    if sign = some true then two x (x++a) y b else two x a y (y++b)
  | .C, two x a y b =>
    if sign = some true then one y (b++a) else one x (a++b)

def piece (h r j : ℕ) := refineTile (cut h r j) (raw h r j)

theorem raw_eq {h : ℕ} {D : Wedge → ZMod (gir h)} (H : Inv D) (N r j : ℕ) :
    val D (N+1) (raw h r j) =
    if single r then val D (N+1) (piece h r j .C)
    else if cut h r j = none then val D (N+1) (piece h r j .U)
    else val D N (piece h r j .L) + val D (N+1) (piece h r j .C) := by
  by_cases hs : single r
  · rw [ite_eq_left hs]
    simp only [piece,raw,hs,ite_true,refineTile]
  rw [ite_eq_right hs]
  split
  · rfl
  · unfold piece raw
    obtain ⟨x,a,y,b⟩ := terms h r
    simp only [hs,ite_false,refineTile]
    split
    · exact split_left H _ _ _ _ _
    · exact split_right D _ _ _ _ _

theorem raw_score {h : ℕ} (D : Wedge → ZMod (gir h)) (N r : ℕ) :
    (∑ j ∈ Finset.range (gir h), val D (N+1) (raw h r j)) =
    let (X,A,Y,B) := terms h r
    if single r then score D (rep X (N+1) ++ A)
    else ∑ m ∈ Finset.range (N+2), score D (word X A Y B m (N+1-m)) := by
  unfold raw
  obtain ⟨x,a,y,b⟩ := terms h r
  by_cases hs : single r
  · simp only [hs,ite_true,val,score,proj,List.map_append,rep_map]
  · simp only [hs,ite_false,val,score,proj,word,List.map_append,rep_map]
    rw [sum_comm]

end Shortest.Tel.Master


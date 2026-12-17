import Ribbon

/-! ## Symbolic columns and ribbons at the seams of a tile -/

namespace Shortest.Tel.Master.Ribbon

open Aff

inductive Seg
  | asc (l r : Aff)
  | desc (r l : Aff)
  | spot (q : Aff) (drops : List Aff)
  deriving Repr

def Seg.word (p : Point) (h : ℕ) : Seg → Word
  | .asc l r => runF h (eval p l) (eval p r)
  | .desc r l => runB h (eval p r) (eval p l)
  | .spot q drops => [mask h (eval p q) (drops.map (eval p))]

def ground (p : Point) (h : ℕ) (s : List Seg) : Word := s.flatMap (Seg.word p h)

inductive Shape (α : Type)
  | one (x a : List α)
  | two (x a y c : List α)
  deriving Repr

def asTile {α : Type} (f : List α → Wedge) : Shape α → Tile
  | .one x a => .one (f x) (f a)
  | .two x a y c => .two (f x) (f a) (f y) (f c)

def outline (p : Point) (h j : ℕ) : Shape Seg → Tile :=
  asTile (fun s => proj (gir h) j (ground p h s))

def realise (p : Point) : Shape Atom → Tile := asTile (read p)

structure Link where
  exchange : Bool
  reflect : Bool
  endSwap : Bool
  u : Strip
  v : Strip
  m : Strip
  n : Strip
  deriving Repr

end Shortest.Tel.Master.Ribbon


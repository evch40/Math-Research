import RForms

/-! ## Width of a ray of projection indices -/

namespace Shortest.Tel.Master.Ribbon

inductive Tree
  | leaf (w : Link)
  | x (zero pos : Tree)
  | y (zero pos : Tree)
  deriving Repr

def width (c : Option ℕ) (h : ℕ) : ℕ :=
  match c with
  | none => 1
  | some k => h+k-4

end Shortest.Tel.Master.Ribbon

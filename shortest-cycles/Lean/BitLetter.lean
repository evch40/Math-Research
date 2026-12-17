import MasterBase

/-! ## Local wedge letters indexed by the relative phase of a column -/

namespace Shortest.Tel.Master

abbrev Bit := Bool × Bool × Bool

def neutral (even : Bool) : Bit := (even,!even,even)

def letter (d : ℤ) : Bit :=
  if d=1 then (false,false,true) else if d=2 then (true,false,false)
  else neutral (decide (d%2=0))

def remove (g d : ℤ) (drops : List ℤ) (b : Bit) : Bit :=
  let keep := fun i : ℤ => !(drops.any fun a => d+a==i || d+a==i+g || d+a==i+2*g)
  (b.1 && keep (-1), b.2.1 && keep 0, b.2.2 && keep 1)

end Shortest.Tel.Master

import FourBase

namespace FourColours
open Finset

/-- Restrict a graph to the specified set; off that set all vertices are isolated. -/
def outside (E : Graph) (S : Finset V) : Graph :=
  fun v w => E v w ∧ v ∈ S ∧ w ∈ S

end FourColours


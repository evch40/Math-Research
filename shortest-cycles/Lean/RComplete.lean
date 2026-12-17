import RSeams
import RJobsProof

/-!
# Uniform projected matching for all odd girths at least eleven
-/

namespace Shortest.Tel.Master

theorem matches_all {h : ℕ} {D : Wedge → ZMod (gir h)}
    (hh : 5 ≤ h) (H : Inv D) (N : ℕ) : Matches h D N :=
  Ribbon.jobs_match hh (Ribbon.jobs_proved hh H)

#print axioms matches_all
end Shortest.Tel.Master


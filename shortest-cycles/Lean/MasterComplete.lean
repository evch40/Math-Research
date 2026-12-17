import MasterThreshold
import PacketProof
import RComplete

/-!
# Alternating shortest odd cycles in Schrijver graphs

For every 1 ≤ d < k a single orientation of SG(2k+d,k) works on
every shortest odd cycle exactly in the two divisibility cases.
-/

namespace Shortest.Tel.Master

/-- The twenty-family certificate, including all parameter values. -/
theorem cancel {h : ℕ} (hh : 3 ≤ h) : Cancels h := by
  intro D H N
  by_cases h₃ : h=3
  · subst h
    exact cancel7 H N
  by_cases h₄ : h=4
  · subst h
    exact cancel9 H N
  have he : 5 ≤ h := by omega
  exact master_cancel he H N (matches_all he H N)

/-- The deficit-two obstruction at every odd girth at least five. -/
theorem deficit_two {h d : ℕ} (hh : 2 ≤ h) (hd : 3 ≤ d) :
    ¬ SGGood (2*(h*d-2)+d) (h*d-2) := by
  by_cases h₂ : h=2
  · subst h; exact five_obstruction hd
  have h₃ : 3 ≤ h := by omega
  exact obstruction h₃ hd (cancel h₃)

end Shortest.Tel.Master

namespace Shortest

open Tel.Master

/-- Complete classification in the nontriangular regime. -/
theorem schrijver_iff {n k d : ℕ} (hn : n=2*k+d) (hd : 1 ≤ d) (hk : d < k) :
    SGGood n k ↔ d ∣ k ∨ d ∣ k+1 := by
  obtain ⟨h,hh,h₁,h₂⟩ := ceiling hd hk
  exact (sg_threshold hn hd hh h₁ h₂ (fun h₃ => deficit_two hh h₃)).trans
    (arithmetic h₁ h₂)

#print axioms Tel.Master.cancel
#print axioms Tel.Master.deficit_two
#print axioms schrijver_iff
end Shortest

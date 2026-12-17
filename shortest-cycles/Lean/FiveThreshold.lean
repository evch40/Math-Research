import TelFive
import TelBridge
import FiveLegal

/-!
# Good orientations at odd girth five

All templates, wedge sums, and the reduction from larger deficits
are checked in the kernel; neither a finite search nor an external
algebraic checker is used as a hypothesis.
-/

namespace Shortest.Tel

theorem five_obstruction {d : ℕ} (hd : 3 ≤ d) :
    ¬ SGGood (2*(2*d-2)+d) (2*d-2) := by
  intro good
  let N := d-3
  have hn : 2*(2*d-2)+d = 5*(N+1)+6 := by unfold N; omega
  have hk : 2*d-2 = 2*(N+1)+2 := by unfold N; omega
  rw [hn,hk] at good
  obtain ⟨f,hf,_⟩ := sg_odd_girth (k:=2*(N+1)+2) (d:=d) (n:=5*(N+1)+6) (r:=2)
    (by omega) (by decide) (by omega) (by omega) (by omega)
  obtain ⟨D,H,hw⟩ := bridge good ⟨f,hf⟩
  apply five_impossible H N
  · intro w x a y b h m t eq
    apply hw
    rw [← eq]
    exact legal_arms h m t
  · intro w x a h
    exact hw _ (legal_singles h (N+1))

/-- Exact positive residues for d < k ≤ 2d. -/
theorem five_threshold {n k d : ℕ} (hn : n=2*k+d) (hk : d < k)
    (hl : k ≤ 2*d) : SGGood n k ↔ k=2*d ∨ k+1=2*d := by
  rw [sg_threshold hn (by omega : 1 ≤ d) (by decide : 2 ≤ 2)
    hl (by omega) (fun hd => five_obstruction hd)]
  omega

#print axioms five_obstruction
#print axioms five_threshold
end Shortest.Tel

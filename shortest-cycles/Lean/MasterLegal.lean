import MasterPeriod
import Mathlib.Tactic.Ring

/-! ## Universal legality of the twenty families -/
namespace Shortest.Tel.Master
namespace Legal

set_option maxHeartbeats 1600000

local macro "seam" : tactic => `(tactic| (unfold Step same; omega))

private theorem row0 {h : ℕ} (hh : 3 ≤ h) : Good h 0 := by
  have start : G h = 2*(h:ℤ)+1 := by unfold G gir; omega
  simp only [Good,terms,show ¬ single 0 by decide,ite_false]
  refine two_frame hh (-1)
    (((fwd h 0 ((h:ℤ)-2) (by omega)).cat (U hh ((h:ℤ)-1)) (by seam)).cat (fwd h ((h:ℤ)+2) (G h-2) (by omega)) (by seam))
    (((bwd h (G h-1) ((h:ℤ)+1) (by omega)).cat (U hh ((h:ℤ)-2)).rev (by seam)).cat (bwd h ((h:ℤ)-3) (-1) (by omega)) (by seam))
    (by seam) (by seam) (by seam) (by seam) (by seam) (by seam) (by omega) ?_
  intro j _
  have p0 := K_period h j 0
  have p1 := K_period h j (-1)
  ring_nf at p0 p1 ⊢
  omega

private theorem row1 {h : ℕ} (hh : 3 ≤ h) : Good h 1 := by
  have start : G h = 2*(h:ℤ)+1 := by unfold G gir; omega
  simp only [Good,terms,show ¬ single 1 by decide,ite_false]
  refine two_frame hh (-3)
    (((fwd h 0 ((h:ℤ)-3) (by omega)).cat (U hh ((h:ℤ)-2)) (by seam)).cat (fwd h ((h:ℤ)+1) (G h-2) (by omega)) (by seam))
    (((bwd h (G h-1) ((h:ℤ)+2) (by omega)).cat (U hh ((h:ℤ)-1)).rev (by seam)).cat (bwd h ((h:ℤ)-2) (-1) (by omega)) (by seam))
    (by seam) (by seam) (by seam) (by seam) (by seam) (by seam) (by omega) ?_
  intro j _
  have p0 := K_period h j 0
  have p1 := K_period h j (-1)
  ring_nf at p0 p1 ⊢
  omega

private theorem row2 {h : ℕ} (hh : 3 ≤ h) : Good h 2 := by
  have start : G h = 2*(h:ℤ)+1 := by unfold G gir; omega
  simp only [Good,terms,show ¬ single 2 by decide,ite_false]
  refine two_frame hh ((h:ℤ)+1)
    ((U hh 0).cat (fwd h 3 (h:ℤ) (by omega)) (by seam))
    (((fwd h ((h:ℤ)+1) (G h-1) (by omega)).cat (U hh 0) (by seam)).cat (fwd h 3 (G h-1) (by omega)) (by seam))
    (by seam) (by seam) (by seam) (by seam) (by seam) (by seam) (by omega) ?_
  intro j _
  have p0 := K_period h j 0
  ring_nf at p0 ⊢
  omega

private theorem row3 {h : ℕ} (hh : 3 ≤ h) : Good h 3 := by
  have start : G h = 2*(h:ℤ)+1 := by unfold G gir; omega
  simp only [Good,terms,show ¬ single 3 by decide,ite_false]
  refine two_frame hh (-3)
    ((U hh 0).cat (fwd h 3 (G h-2) (by omega)) (by seam))
    (((bwd h (G h-1) ((h:ℤ)+2) (by omega)).cat (U hh ((h:ℤ)-1)).rev (by seam)).cat (bwd h ((h:ℤ)-2) (-1) (by omega)) (by seam))
    (by seam) (by seam) (by seam) (by seam) (by seam) (by seam) (by omega) ?_
  intro j _
  have p0 := K_period h j 0
  have p1 := K_period h j (-1)
  ring_nf at p0 p1 ⊢
  omega

private theorem row4 {h : ℕ} (hh : 3 ≤ h) : Good h 4 := by
  have start : G h = 2*(h:ℤ)+1 := by unfold G gir; omega
  simp only [Good,terms,show ¬ single 4 by decide,ite_false]
  refine two_frame hh (-3)
    (U hh (-2)).rev
    (((bwd h (G h-3) (-1) (by omega)).cat (U hh (-4)).rev (by seam)).cat (bwd h (G h-5) 1 (by omega)) (by seam))
    (by seam) (by seam) (by seam) (by seam) (by seam) (by seam) (by omega) ?_
  intro j _
  have p0 := K_period h j (-2)
  have p1 := K_period h j (-4)
  ring_nf at p0 p1 ⊢
  omega

private theorem row5 {h : ℕ} (hh : 3 ≤ h) : Good h 5 := by
  have start : G h = 2*(h:ℤ)+1 := by unfold G gir; omega
  simp only [Good,terms,show ¬ single 5 by decide,ite_false]
  refine two_frame hh ((h:ℤ)+2)
    ((U hh 0).cat (fwd h 3 ((h:ℤ)+1) (by omega)) (by seam))
    (((fwd h ((h:ℤ)+2) (G h) (by omega)).cat (U hh 1) (by seam)).cat (fwd h 4 (G h-1) (by omega)) (by seam))
    (by seam) (by seam) (by seam) (by seam) (by seam) (by seam) (by omega) ?_
  intro j _
  have p0 := K_period h j 0
  have p1 := K_period h j 1
  ring_nf at p0 p1 ⊢
  omega

private theorem row6 {h : ℕ} (hh : 3 ≤ h) : Good h 6 := by
  have start : G h = 2*(h:ℤ)+1 := by unfold G gir; omega
  simp only [Good,terms,show ¬ single 6 by decide,ite_false]
  refine two_frame hh ((h:ℤ)+1)
    ((U hh 0).cat (fwd h 3 (h:ℤ) (by omega)) (by seam))
    (((fwd h ((h:ℤ)+1) (G h-2) (by omega)).cat (U hh (-1)) (by seam)).cat (fwd h 2 (G h-1) (by omega)) (by seam))
    (by seam) (by seam) (by seam) (by seam) (by seam) (by seam) (by omega) ?_
  intro j _
  have p0 := K_period h j 0
  have p1 := K_period h j (-1)
  ring_nf at p0 p1 ⊢
  omega

private theorem row7 {h : ℕ} (hh : 3 ≤ h) : Good h 7 := by
  have start : G h = 2*(h:ℤ)+1 := by unfold G gir; omega
  simp only [Good,terms,show ¬ single 7 by decide,ite_false]
  refine two_frame hh (-3)
    (U hh (-2)).rev
    (((bwd h (G h-3) ((h:ℤ)+2-G h) (by omega)).cat (U hh ((h:ℤ)-1)).rev (by seam)).cat (bwd h ((h:ℤ)-2) 1 (by omega)) (by seam))
    (by seam) (by seam) (by seam) (by seam) (by seam) (by seam) (by omega) ?_
  intro j _
  have p0 := K_period h j (-2)
  have p1 := K_period h j ((h:ℤ)+2-G h)
  ring_nf at p0 p1 ⊢
  omega

private theorem row8 {h : ℕ} (hh : 3 ≤ h) : Good h 8 := by
  have start : G h = 2*(h:ℤ)+1 := by unfold G gir; omega
  simp only [Good,terms,show single 8 by decide,ite_true]
  refine single_frame hh
    ((D hh 0).cat (fwd h 5 (2*G h-1) (by omega)) (by seam))
    (by seam) (by seam) (by seam) (by omega) ?_
  intro j _
  have p0 := K_period h j 0
  have p1 := K_period h j (G h)
  ring_nf at p0 p1 ⊢
  omega

private theorem row9 {h : ℕ} (hh : 3 ≤ h) : Good h 9 := by
  have start : G h = 2*(h:ℤ)+1 := by unfold G gir; omega
  simp only [Good,terms,show ¬ single 9 by decide,ite_false]
  refine two_frame hh (-3)
    (U hh (-2)).rev
    (((bwd h (G h-3) 0 (by omega)).cat (U hh 1) (by seam)).cat (fwd h 4 (G h-1) (by omega)) (by seam))
    (by seam) (by seam) (by seam) (by seam) (by seam) (by seam) (by omega) ?_
  intro j _
  have p0 := K_period h j 0
  have p1 := K_period h j (-2)
  ring_nf at p0 p1 ⊢
  omega

private theorem row10 {h : ℕ} (hh : 3 ≤ h) : Good h 10 := by
  have start : G h = 2*(h:ℤ)+1 := by unfold G gir; omega
  simp only [Good,terms,show ¬ single 10 by decide,ite_false]
  refine two_frame hh (-3)
    (U hh (-2)).rev
    (((bwd h (G h-3) 4 (by omega)).cat (U hh 1).rev (by seam)).cat (fwd h 0 (G h-1) (by omega)) (by seam))
    (by seam) (by seam) (by seam) (by seam) (by seam) (by seam) (by omega) ?_
  intro j _
  have p0 := K_period h j 0
  have p1 := K_period h j (-2)
  ring_nf at p0 p1 ⊢
  omega

private theorem row11 {h : ℕ} (hh : 3 ≤ h) : Good h 11 := by
  have start : G h = 2*(h:ℤ)+1 := by unfold G gir; omega
  simp only [Good,terms,show ¬ single 11 by decide,ite_false]
  refine two_frame hh (-3)
    (U hh (-2)).rev
    (((bwd h (G h-3) 1 (by omega)).cat (U hh 0) (by seam)).cat (fwd h 3 (G h-1) (by omega)) (by seam))
    (by seam) (by seam) (by seam) (by seam) (by seam) (by seam) (by omega) ?_
  intro j _
  have p0 := K_period h j 0
  have p1 := K_period h j (-2)
  ring_nf at p0 p1 ⊢
  omega

private theorem row12 {h : ℕ} (hh : 3 ≤ h) : Good h 12 := by
  have start : G h = 2*(h:ℤ)+1 := by unfold G gir; omega
  simp only [Good,terms,show ¬ single 12 by decide,ite_false]
  refine two_frame hh (-3)
    (U hh (-2)).rev
    (((bwd h (G h-3) 3 (by omega)).cat (U hh 0).rev (by seam)).cat (fwd h 1 (G h-1) (by omega)) (by seam))
    (by seam) (by seam) (by seam) (by seam) (by seam) (by seam) (by omega) ?_
  intro j _
  have p0 := K_period h j 0
  have p1 := K_period h j (-2)
  ring_nf at p0 p1 ⊢
  omega

private theorem row13 {h : ℕ} (hh : 3 ≤ h) : Good h 13 := by
  have start : G h = 2*(h:ℤ)+1 := by unfold G gir; omega
  simp only [Good,terms,show single 13 by decide,ite_true]
  refine single_frame hh
    (((bwd h (G h-2) 5 (by omega)).cat (D hh 0).rev (by seam)).cat (fwd h (-1) (G h-1) (by omega)) (by seam))
    (by seam) (by seam) (by seam) (by omega) ?_
  intro j _
  have p0 := K_period h j 0
  have p1 := K_period h j (-1)
  ring_nf at p0 p1 ⊢
  omega

private theorem row14 {h : ℕ} (hh : 3 ≤ h) : Good h 14 := by
  have start : G h = 2*(h:ℤ)+1 := by unfold G gir; omega
  simp only [Good,terms,show single 14 by decide,ite_true]
  refine single_frame hh
    ((((bwd h (G h-2) 5 (by omega)).cat (U hh 2).rev (by seam)).cat (U hh (-1)).rev (by seam)).cat (fwd h 0 (G h-1) (by omega)) (by seam))
    (by seam) (by seam) (by seam) (by omega) ?_
  intro j _
  have p0 := K_period h j 0
  have p1 := K_period h j (-1)
  ring_nf at p0 p1 ⊢
  omega

private theorem row15 {h : ℕ} (hh : 3 ≤ h) : Good h 15 := by
  have start : G h = 2*(h:ℤ)+1 := by unfold G gir; omega
  simp only [Good,terms,show single 15 by decide,ite_true]
  refine single_frame hh
    (((bwd h (G h-2) 4 (by omega)).cat (D hh (-1)).rev (by seam)).cat (fwd h 0 (G h-1) (by omega)) (by seam))
    (by seam) (by seam) (by seam) (by omega) ?_
  intro j _
  have p0 := K_period h j 0
  have p1 := K_period h j (-1)
  ring_nf at p0 p1 ⊢
  omega

private theorem row16 {h : ℕ} (hh : 3 ≤ h) : Good h 16 := by
  have start : G h = 2*(h:ℤ)+1 := by unfold G gir; omega
  simp only [Good,terms,show single 16 by decide,ite_true]
  refine single_frame hh
    (((U hh 0).cat (U hh 3) (by seam)).cat (fwd h 6 (2*G h-1) (by omega)) (by seam))
    (by seam) (by seam) (by seam) (by omega) ?_
  intro j _
  have p0 := K_period h j 0
  have p1 := K_period h j (G h)
  ring_nf at p0 p1 ⊢
  omega

private theorem row17 {h : ℕ} (hh : 3 ≤ h) : Good h 17 := by
  have start : G h = 2*(h:ℤ)+1 := by unfold G gir; omega
  simp only [Good,terms,show single 17 by decide,ite_true]
  refine single_frame hh
    ((R hh).cat (fwd h 6 (2*G h-1) (by omega)) (by seam))
    (by seam) (by seam) (by seam) (by omega) ?_
  intro j _
  have p0 := K_period h j 0
  have p1 := K_period h j (G h)
  ring_nf at p0 p1 ⊢
  omega

private theorem row18 {h : ℕ} (hh : 3 ≤ h) : Good h 18 := by
  have start : G h = 2*(h:ℤ)+1 := by unfold G gir; omega
  simp only [Good,terms,show single 18 by decide,ite_true]
  refine single_frame hh
    (((((U hh (-2)).cat (fwd h 1 (G h-2) (by omega)) (by seam)).cat (bwd h (G h-3) ((h:ℤ)+1) (by omega)) (by seam)).cat (U hh ((h:ℤ)-2)).rev (by seam)).cat (bwd h ((h:ℤ)-3) (-1) (by omega)) (by seam))
    (by seam) (by seam) (by seam) (by omega) ?_
  intro j _
  have p0 := K_period h j (-2)
  have p1 := K_period h j (-1)
  ring_nf at p0 p1 ⊢
  omega

private theorem row19 {h : ℕ} (hh : 3 ≤ h) : Good h 19 := by
  have start : G h = 2*(h:ℤ)+1 := by unfold G gir; omega
  simp only [Good,terms,show single 19 by decide,ite_true]
  refine single_frame hh
    ((((U hh (-2)).cat (fwd h 1 (G h-2) (by omega)) (by seam)).cat (U hh (-5)).rev (by seam)).cat (bwd h (G h-6) (-1) (by omega)) (by seam))
    (by seam) (by seam) (by seam) (by omega) ?_
  intro j _
  have p0 := K_period h j (-5)
  have p1 := K_period h j (-1)
  ring_nf at p0 p1 ⊢
  omega

/-- Every displayed incidence word, with arbitrary repetitions, gives a
stable closed walk of the correct order, row weight, and odd length. -/
theorem legal_master {h r : ℕ} (hh : 3 ≤ h) (hr : r < 20) : Good h r := by
  have H : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row0 hh
  · exact row1 hh
  · exact row2 hh
  · exact row3 hh
  · exact row4 hh
  · exact row5 hh
  · exact row6 hh
  · exact row7 hh
  · exact row8 hh
  · exact row9 hh
  · exact row10 hh
  · exact row11 hh
  · exact row12 hh
  · exact row13 hh
  · exact row14 hh
  · exact row15 hh
  · exact row16 hh
  · exact row17 hh
  · exact row18 hh
  · exact row19 hh

#print axioms legal_master
end Legal
end Shortest.Tel.Master

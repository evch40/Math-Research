import BFSweep

/-! Count an unordered pair of distinct cuts once and charge the
interior of each block path to its moving and stationary indices. -/
namespace BFN.Sweep
open Finset
variable {g ℓ r : ℕ}
namespace Cuts
variable (C : Cuts g ℓ r)

theorem widths : (∑ i ∈ range r, (C.w i - 1)) + r = g := by
  have H : ∀ j ≤ r, (∑ i ∈ range j, (C.w i - 1)) + j = C.p j := by
    intro j hj
    induction j with
    | zero => simp [C.start]
    | succ j ih =>
      have := C.pos _ hj
      rw [sum_range_succ,C.step _ hj]
      specialize ih (by omega)
      omega
  exact (H _ le_rfl).trans C.stop

theorem card_sides : #C.sides ≤ (r-1) * (∑ i ∈ range r, (C.w i - 1)) := by
  have mx : ∀ n, (r-1) * (∑ i ∈ range n, (C.w i - 1)) =
      ∑ i ∈ range n, (r-1) * (C.w i - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,mul_add,ih,sum_range_succ]
  rw [sides,mx]
  apply card_biUnion_le.trans
  refine sum_le_sum fun i hi => ?_
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _j ∈ (range r).erase i, (C.w i - 1) := by
      refine sum_le_sum fun j _ => ?_
      rw [insides]
      exact card_image_le.trans (card_range _).le
    _ = _ := by
      rw [sum_const_nat (m:=C.w i - 1) (fun _ _ => rfl),card_erase_of_mem hi,card_range]

theorem card_corners : 2 * #C.corners + r ≤ r*r := by
  have h : #C.corners ≤ ∑ i ∈ range r, i := by
    rw [corners]
    apply card_biUnion_le.trans
    exact sum_le_sum fun i _ => card_image_le.trans (card_range _).le
  have ar : ∀ n, 2 * (∑ i ∈ range n, i) + n = n*n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      nlinarith
  have := ar r
  omega

theorem card (m : ℕ) (hr : r=m+1) :
    2 * (#C.vertices) + m * (m+1) ≤ 2+2*m*g := by
  have h : #C.vertices ≤ #C.corners + #C.sides + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1)
  have s := C.card_sides
  rw [show r-1=m by omega] at s
  have b := C.card_corners
  have eq := congrArg (m * ·) C.widths
  rw [mul_add] at eq
  subst r
  nlinarith

theorem order {k : ℕ} (hg : g=2*k+1) (hk : 1 ≤ k) :
    HasOrder k ℓ #C.vertices := by
  classical
  exact ⟨↥C.vertices,inferInstance,On C.vertices,symmetric _,
    irreflexive _ (by omega),fun _ _ w h => hg ▸ length_bound w h,
    C.blocked,Fintype.card_coe _⟩

end Cuts
end BFN.Sweep

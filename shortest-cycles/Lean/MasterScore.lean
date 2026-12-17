import MasterLegal
import TelBridge

/-! ## Scoring the compressed words

The arm coefficients sum to zero, whereas the singleton coefficients
sum to minus one modulo the odd girth. No primality assumption is used.
-/
namespace Shortest.Tel.Master

open Finset

def Cancels (h : ℕ) : Prop :=
  ∀ {D : Wedge → ZMod (gir h)}, Inv D → ∀ N : ℕ,
    ∑ r ∈ range 20, ∑ j ∈ range (gir h),
      (coef h r : ZMod (gir h)) * val D (N+1) (raw h r j) = 0

theorem total (h : ℕ) (x y : ZMod (gir h)) :
    (∑ r ∈ range 20, (coef h r : ZMod (gir h)) * (if single r then x else y)) = -x := by
  have z : ((2*h+1 : ℕ) : ZMod (gir h)) = 0 := ZMod.natCast_self (gir h)
  have eq : ((2 : ZMod (gir h)) * h + 1) = 0 := by
    rwa [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at z
  rw [show -x=-(2*(h : ZMod (gir h))+1+1)*x by rw [eq]; simp]
  simp only [sum_range_succ,sum_range_zero,zero_add]
  simp [single,coef]
  ring

private theorem factor {h : ℕ} (c : ZMod (gir h)) (f : ℕ → ZMod (gir h)) (a : ℕ) :
    ∑ j ∈ range a, c * f j = c * ∑ j ∈ range a, f j := by
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ,sum_range_succ,ih,mul_add]

theorem row_value {h N r : ℕ} (hh : 3 ≤ h) (hr : r < 20)
    {D : Wedge → ZMod (gir h)} {x : ZMod (gir h)}
    (hx : ∀ W, Legal.Fits h (N+1) W → score D W = x) :
    (∑ j ∈ range (gir h), (coef h r : ZMod (gir h))* val D (N+1) (raw h r j)) =
        (coef h r : ZMod (gir h)) * if single r then x else (N+2 : ℕ) • x := by
  rw [factor _ (fun j => val D (N+1) (raw h r j)),raw_score]
  have a := Legal.legal_master hh hr
  unfold Legal.Good at a
  generalize terms h r = Z at a ⊢
  obtain ⟨X,A,Y,B⟩ := Z
  by_cases hs : single r
  · simp only [hs,ite_true] at a ⊢
    rw [hx _ (a _)]
  · simp only [hs,ite_false] at a ⊢
    have e : (∑ m ∈ range (N+2), score D (word X A Y B m (N+1-m))) = ∑ _ ∈ range (N+2), x := by
      refine sum_congr rfl ?_
      intro m hm
      have hi := mem_range.mp hm
      have b := a m (N+1-m)
      rw [show m+(N+1-m)=N+1 by omega] at b
      exact hx _ b
    rw [e,sum_const,card_range]

theorem score_zero {h N : ℕ} (hh : 3 ≤ h) (hc : Cancels h)
    {D : Wedge → ZMod (gir h)} (H : Inv D) {x : ZMod (gir h)}
    (hx : ∀ W, Legal.Fits h (N+1) W → score D W = x) : x = 0 := by
  have e := hc H N
  have p := total h x ((N+2 : ℕ) • x)
  refine neg_eq_zero.mp (p.symm.trans (Eq.trans ?_ e))
  exact sum_congr rfl fun _ hr => (row_value hh (mem_range.mp hr) hx).symm

#print axioms score_zero
end Shortest.Tel.Master

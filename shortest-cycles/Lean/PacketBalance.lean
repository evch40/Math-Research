import PacketCoverage
import Mathlib.Tactic.Ring

/-!
# Cancellation by packet weights

Coverage is formal over any additive commutative group. Here the coefficient
ring is Z/(2h+1); in particular the pooled rays must be counted with their
full lengths. The only remaining premise is equality of the projected tiles.
-/

namespace Shortest.Tel.Master
open Finset

variable {h : ℕ}

def factor (h : ℕ) (p : Packet) (x : Ray) : ZMod (gir h) :=
  (coef h x.r : ZMod (gir h)) * (if p.pool then x.len else 1)

def Balanced (h : ℕ) (p : Packet) : Prop :=
  (if p.pool then p.anchor.len = 1 else ∀ x ∈ p.rest, x.len = p.anchor.len) ∧
    ((p.anchor :: p.rest).map (factor h p)).sum = 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem balance (hh : 5 ≤ h) : ∀ p ∈ packets h, Balanced h p := by
  have hz : 2 * (h : ZMod (gir h)) + 1 = 0 := by
    have hz := ZMod.natCast_self (gir h)
    unfold gir at *
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at hz
    exact hz
  simp only [packets, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩
  all_goals simp [Balanced, factor, coef]
  all_goals try ring1
  · trans (-1 : ZMod (gir h)) * (2*h+1)
    · ring
    rw [hz,mul_zero]
  · trans (2 : ZMod (gir h))*h + 1
    · ring
    exact hz
  · trans (-1 : ZMod (gir h)) * (2*h+1)
    · ring
    rw [hz,mul_zero]
  · trans (-2 : ZMod (gir h)) * (2*h+1)
    · ring
    rw [hz,mul_zero]
  · rw [Nat.cast_sub (show 1 ≤ h by omega),Nat.cast_sub (show 3 ≤ h by omega),
      Nat.cast_sub (show 2 ≤ h by omega)]
    trans (-1 : ZMod (gir h)) * (2*h+1)
    · ring
    rw [hz,mul_zero]
  · rw [Nat.cast_sub (show 2 ≤ h by omega),Nat.cast_sub (show 4 ≤ h by omega),
      Nat.cast_sub (show 3 ≤ h by omega)]
    trans (3-2*(h : ZMod (gir h))) * (2*h+1)
    · ring
    rw [hz,mul_zero]

#print axioms balance
end Shortest.Tel.Master

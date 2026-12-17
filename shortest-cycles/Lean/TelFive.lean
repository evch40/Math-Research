import FiveBase
import TelCheck

/-! ## The five-row projection certificate

Each line treats a single row, ordered by template then cyclic index.
The two move lists after a cut transport the shortened sum and the endpoint.
No native decision procedure or external oracle is used.
-/

namespace Shortest.Tel
private def plan : List Script :=
  [(none,[],[]),
   (some false,[.endSwap],[.endSwap,.reflect,.slide]),
   (some false,[],[]),
   (none,[],[]),
   (none,[],[]),
   (none,[.endSwap,.slide,.exchange],[]),
   (some true,[.exchange],[.endSwap,.reflect,.slide,.reflect]),
   (some true,[.exchange,.slide,.exchange,.slide,.slide,.reflect],[.reflect,.slide,.slide]),
   (none,[],[]),
   (none,[.endSwap,.slide,.exchange],[]),
   (none,[],[]),
   (some false,[.exchange,.slide,.slide,.slide,.slide,.slide,.exchange,.slide,.reflect],[.slide,.slide]),
   (none,[.endSwap,.slide,.reflect],[]),
   (none,[],[]),
   (none,[],[]),
   (none,[],[]),
   (some false,[.exchange,.slide,.slide,.slide,.slide],[.slide,.slide,.slide]),
   (none,[.slide,.exchange,.slide,.reflect],[]),
   (none,[],[]),
   (none,[],[]),
   (some false,[.endSwap,.exchange,.slide,.slide,.slide,.slide,.slide],[]),
   (none,[],[]),
   (none,[.endSwap,.slide,.exchange],[]),
   (none,[.endSwap,.slide,.reflect],[]),
   (none,[.exchange,.slide,.exchange],[]),
   (none,[.exchange,.slide,.exchange],[]),
   (none,[],[]),
   (none,[.endSwap,.slide,.reflect],[]),
   (none,[.endSwap,.slide,.exchange],[]),
   (none,[.exchange,.slide,.reflect],[]),
   (none,[],[]),
   (some true,[.exchange,.slide],[.endSwap]),
   (none,[.slide,.slide,.exchange,.slide,.slide,.reflect],[]),
   (some false,[.endSwap,.slide],[]),
   (none,[.endSwap,.exchange],[]),
   (none,[.exchange,.slide,.exchange,.slide],[]),
   (some false,[.exchange,.slide,.slide,.slide,.slide,.slide],[.slide,.slide,.slide]),
   (none,[.slide],[]),
   (some false,[.endSwap,.slide,.slide,.slide,.exchange,.slide,.reflect],[.endSwap,.reflect]),
   (none,[.endSwap,.slide,.slide,.reflect],[]),
   (none,[],[]),
   (none,[.endSwap,.exchange],[]),
   (some true,[.endSwap,.exchange],[.endSwap]),
   (none,[],[]),
   (some false,[],[]),
   (some false,[.exchange,.slide,.slide,.slide,.slide,.slide,.slide,.exchange,.slide,.reflect],[.endSwap,.slide,.slide,.reflect]),
   (some false,[.exchange,.slide,.slide,.slide,.slide],[.slide,.slide,.slide]),
   (some true,[.slide,.slide,.slide,.slide,.slide,.slide,.slide,.slide,.exchange,.slide,.slide,.reflect],[.slide,.slide,.reflect]),
   (none,[.slide,.slide,.slide,.exchange,.slide,.slide,.reflect],[]),
   (none,[.slide,.slide,.exchange,.slide,.reflect],[]),
   (none,[.slide,.slide],[]),
   (some false,[.slide,.slide],[.slide,.slide]),
   (some false,[.slide,.slide,.slide,.slide,.exchange,.slide,.slide,.slide,.slide,.reflect],[]),
   (some false,[.endSwap,.exchange,.slide],[.slide]),
   (some false,[.endSwap,.exchange,.slide,.slide,.slide,.slide,.slide,.exchange,.slide,.slide,.reflect],[.endSwap,.slide,.slide,.reflect]),
   (none,[.slide],[]),
   (some false,[.exchange,.slide,.slide,.slide,.slide],[.slide,.slide,.slide]),
   (some false,[.exchange,.slide,.slide,.slide,.slide,.slide,.exchange,.slide,.slide,.reflect],[.slide,.slide,.slide]),
   (some false,[.slide,.slide,.slide,.slide,.exchange,.slide,.slide,.reflect],[.endSwap,.slide,.reflect]),
   (some false,[],[.endSwap,.slide,.reflect]),
   (none,[.endSwap,.slide,.slide,.reflect],[]),
   (none,[.slide,.slide,.slide],[]),
   (none,[.slide,.slide,.slide],[]),
   (none,[.slide],[]),
   (none,[.endSwap,.slide,.slide,.reflect],[]),
   (none,[],[]),
   (none,[.slide,.slide,.slide],[]),
   (none,[.slide,.slide,.slide],[]),
   (none,[.endSwap,.slide,.reflect],[]),
   (none,[.endSwap,.slide,.reflect],[]),
   (none,[.endSwap,.slide,.reflect],[]),
   (none,[.slide,.slide],[]),
   (none,[],[]),
   (none,[.slide],[]),
   (none,[.endSwap,.slide,.slide,.reflect],[])]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private theorem solved : zero 5 24 (run (deck 5 arms singles) plan) = true := by
  decide +kernel

theorem five_cancellation {D : Wedge → ZMod 5} (H : Inv D) (N : ℕ) :
    ((deck 5 arms singles).map (rawVal D N)).sum = 0 :=
  certify H N 24 _ _ solved


/-- No dihedrally invariant wedge functional can give the orientation
    total on the indicated 12 families and three single cycles. -/
theorem five_impossible {D : Wedge → ZMod 5} (H : Inv D) (N : ℕ)
    (ha : ∀ w x a y b, (w,x,a,y,b) ∈ arms →
      ∀ m t, m+t=N+1 → score D (word x a y b m t) = 2 * ((5*(N+1)+6 : ℕ) : ZMod 5))
    (hb : ∀ w x a, (w,x,a) ∈ singles →
      score D (rep x (N+1) ++ a) = 2 * ((5*(N+1)+6 : ℕ) : ZMod 5)) : False := by
  have eq := tally D N arms singles _ ha hb
  rw [five_cancellation H,
    show (arms.map Prod.fst).sum=30 by decide +kernel,
    show (singles.map Prod.fst).sum=9 by decide +kernel,
    show ((30 : ℕ) : ZMod 5) = 0 by decide,zero_mul,zero_add] at eq
  have ez : ((5*(N+1)+6 : ℕ) : ZMod 5) = 1 := by
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add]
    decide
  rw [ez] at eq
  exact (by decide : (0 : ZMod 5) ≠ (↑(9 : ℕ)) * (2 * 1)) eq

#print axioms five_impossible

#print axioms five_cancellation
end Shortest.Tel

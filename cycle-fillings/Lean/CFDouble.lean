import CFBase

/-! Endpoints of one half-request and the set of sending ranks.
The two positive integers a,b encode the rational threshold 2+b/a. -/
open Finset
namespace CycleFill

def emissions (a b n r p : ℕ) : Finset ℕ :=
  (range (p+1)).filter (fun j =>
    a*((4*span n r-n)+4*(p-span n r)+4) + 2*b*(p-span n r) < 2*a*min j (p-j))

def receiver {n : ℕ} [NeZero n] (t : ZMod n) (r : ℕ) (σ : Bool) (u : ℕ) (opp : Bool) :=
  (if σ then t+r else t-r) + (u : ZMod n) + (if opp then ↑(n/2) else 0)

end CycleFill

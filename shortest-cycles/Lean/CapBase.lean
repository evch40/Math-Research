import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sort

namespace Caps
variable {α : Type*} [DecidableEq α]

def AmbLarge (f : Finset α → Bool) (H : Finset α) : Prop :=
  ∃ i ∈ H, ∃ j ∈ H, f (H.erase i) ≠ f (H.erase j)

def Mixed (f : Finset α → Bool) (B : Finset α) (i j : α) : Prop :=
  f (insert i B) ≠ f (insert j B)

def AmbSmall (f : Finset α → Bool) (V B : Finset α) : Prop :=
  ∃ i ∈ V \ B, ∃ j ∈ V \ B, Mixed f B i j

def Exceptions (V : Finset α) (d e : Nat) (f : Finset α → Bool) (s : Bool) : Prop :=
  ∀ T ∈ V.powersetCard d, ∀ U ∈ V.powersetCard d, f T ≠ s → f U ≠ s → e < (T ∩ U).card

end Caps

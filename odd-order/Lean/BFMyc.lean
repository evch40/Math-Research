import BFBase
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# A square-tiled graph on h levels of the odd cycle
Each slot names one unoriented edge, with a preferred traversal.
-/

namespace BFN

abbrev Res (h : ℕ) := ZMod (2*h+1)
abbrev MV (h : ℕ) := Option (Fin h × Res h)
abbrev MS (h : ℕ) := Bool × Fin h × Res h

def level (h i : ℕ) (z : Res h) : MV h :=
  if hi : i < h then some (⟨i,hi⟩,z) else none

def base {h : ℕ} (e : MS h) : MV h := level h e.2.1.val e.2.2
def tip {h : ℕ} (e : MS h) : MV h :=
  level h (if e.1 then e.2.1.val+1 else e.2.1.val-1) (e.2.2+1)

def ME (h : ℕ) (x y : MV h) : Prop :=
  ∃ e : MS h, (x = base e ∧ y = tip e) ∨ (x = tip e ∧ y = base e)

variable {h i : ℕ}

theorem up (hi : i < h) (z : Res h) :
    ME h (level h i z) (level h (i+1) (z+1)) :=
  ⟨(true,⟨i,hi⟩,z), Or.inl ⟨rfl,rfl⟩⟩

theorem down (hi : i < h) (z : Res h) :
    ME h (level h i z) (level h (i-1) (z+1)) :=
  ⟨(false,⟨i,hi⟩,z), Or.inl ⟨rfl,rfl⟩⟩

theorem msym : ∀ ⦃x y⦄, ME h x y → ME h y x := by
  rintro x y ⟨e, (⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩
  · exact ⟨e,Or.inr ⟨rfl,rfl⟩⟩
  · exact ⟨e,Or.inl ⟨rfl,rfl⟩⟩

theorem mv_card (h : ℕ) : Fintype.card (MV h) = h*(2*h+1)+1 := by
  simp [MV,Res,ZMod.card]

theorem ms_card (h : ℕ) : Fintype.card (MS h) = 2*h*(2*h+1) := by
  simp [MS,Res,ZMod.card,Nat.mul_assoc]

end BFN


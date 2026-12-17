import BFSweepCount
import BFCutoff

/-! Block length ℓ and a final nonempty remainder give the best
possible uniform factor over the whole wedge 1 ≤ ℓ ≤ k. -/
namespace BFN
open Finset
variable {k ℓ m : ℕ}

namespace Sweep

private theorem total {k ℓ m : ℕ} (hl : 1≤ℓ) (h : ℓ≤k) (e : m=2*k/ℓ) :
    2≤m ∧ m*ℓ≤2*k ∧ 2*k < (m+1)*ℓ := by
  subst m
  refine ⟨(Nat.le_div_iff_mul_le hl).mpr (by omega),Nat.div_mul_le_self _ _,?_⟩
  rw [Nat.mul_comm (_+1) ℓ]
  exact Nat.lt_mul_div_succ _ hl

def regular (hl : 1≤ℓ) (h : ℓ≤k) (e : m=2*k/ℓ) :
    Cuts (2*k+1) ℓ (m+1) where
  p i := min (i*ℓ) (2*k+1)
  w i := min ((i+1)*ℓ) (2*k+1) - min (i*ℓ) (2*k+1)
  start := by simp
  stop := min_eq_right (total hl h e).2.2
  step := by
    intro i _
    rw [Nat.add_mul]
    omega
  pos := by
    intro i hi
    have hi' := (Nat.mul_le_mul_right ℓ (show i≤m by omega)).trans (total hl h e).2.1
    rw [Nat.add_mul]
    omega
  cap := by
    intro i _
    rw [Nat.add_mul]
    omega
  bound i _ := min_le_right _ _
  odd := by omega
  many := by have := (total hl h e).1; omega

theorem estimate (hl : 1 ≤ ℓ) (h : ℓ ≤ k) (e : m=2*k/ℓ) :
    2 * eta k ℓ + m * (m-1) ≤ 2 + 4*k*m := by
  let C := regular hl h e
  have s := C.card m rfl
  have b := eta_le (C.order rfl (by omega))
  have t := (total hl h e).1
  have z : m * (m-1) + m = m*m := by
    rw [← Nat.mul_succ,show (m-1).succ=m by omega]
  nlinarith

end Sweep

theorem four_uniform (hl : 1≤ℓ) (h : ℓ≤k) :
    k^2+k+1 ≤ eta k ℓ * ℓ ∧ eta k ℓ * ℓ ≤ 4*k^2 := by
  refine ⟨(quadratic hl h).1,?_⟩
  let m := 2*k/ℓ
  have s := Sweep.estimate hl h (m:=m) rfl
  have hm : 2 ≤ m := (Nat.le_div_iff_mul_le hl).mpr (by omega)
  have two : 2 ≤ m*(m-1) := Nat.mul_le_mul hm (show 1 ≤ m-1 by omega)
  have e : eta k ℓ ≤ 2*k*m := by nlinarith
  calc
    _ ≤ 2*k*m*ℓ := Nat.mul_le_mul_right _ e
    _ = 2*k*(m*ℓ) := by ring
    _ ≤ 2*k*(2*k) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = _ := by ring

theorem four_attained (hk : 1≤k) : eta k k * k = 4*k^2 := by
  rw [((cutoff hk le_rfl).2.mpr (by omega))]
  ring

#print axioms Sweep.estimate
#print axioms four_uniform
#print axioms four_attained
end BFN

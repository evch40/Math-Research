import Mathlib.Analysis.InnerProductSpace.Basic

/-!
Symplectic minimization in adapted coordinates.

Take X = G' ⊕ Y ⊕ Y with (a,b,c) denoting Sa + b + Jc and Y=K⁻.
Here S anticommutes with the complex structure, so J in these coordinates is
(a,b,c) ↦ (−ka,−c,b). Feasible vectors over a are precisely (a,b,0).
The positive metric M is symplectic. Its stationary lift (a,u a,0) has
vanishing middle coordinate after applying M. Consequently the induced
minimized metric is the first coordinate of M applied to this lift.

The argument is algebraic: no finite dimension, inverse, determinant,
or a priori invariance of the minimizing graph is assumed. Existence and
stationarity of the lift are inputs, as are the symplectic metric data.
-/

namespace SymplecticTransfer
section Algebra

variable {F Y : Type*} [AddCommGroup F] [AddCommGroup Y]
abbrev X (F Y : Type*) := F × Y × Y

def J (k : F →+ F) (x : X F Y) : X F Y := (-k x.1, -x.2.2, x.2.1)
def lift (u : F → Y) (a : F) : X F Y := (a, u a, 0)
def cost (m : X F Y →+ X F Y) (u : F → Y) (a : F) : F :=
  (m (lift u a)).1

theorem square (k : F →+ F) (hk : ∀ a, k (k a) = -a) (x : X F Y) :
    J k (J k x) = -x := by
  rcases x with ⟨a,b,c⟩
  simp [J, hk]

theorem stationary_unique (m : X F Y →+ X F Y)
    (hc : ∀ y : Y, (m (0,y,0)).2.1 = 0 → y = 0)
    (u : F → Y) (hu : ∀ a, (m (lift u a)).2.1 = 0)
    (a : F) (b : Y) (hb : (m (a,b,0)).2.1 = 0) : b = u a := by
  apply sub_eq_zero.mp
  apply hc
  have e : (0,b-u a,0) = ((a,b,0) : X F Y) - lift u a := by
    simp [lift]
  rw [e, map_sub]
  change (m (a,b,0)).2.1 - (m (lift u a)).2.1 = 0
  rw [hb,hu,sub_zero]

theorem invariant (k : F →+ F) (m : X F Y →+ X F Y)
    (hm : ∀ x, m (J k (m x)) = J k x)
    (hc : ∀ y : Y, (m (0,y,0)).2.1 = 0 → y = 0)
    (u : F → Y) (hu : ∀ a, (m (lift u a)).2.1 = 0) (a : F) :
    J k (m (lift u a)) = lift u (-k (cost m u a)) := by
  have hb : (m (J k (m (lift u a)))).2.1 = 0 := by
    rw [hm]
    simp [J,lift]
  unfold J at hb ⊢
  rw [hu] at hb ⊢
  have he := stationary_unique m hc u hu _ _ hb
  rw [he]
  rfl

theorem minimized_symplectic (k : F →+ F)
    (m : X F Y →+ X F Y)
    (hm : ∀ x, m (J k (m x)) = J k x)
    (hc : ∀ y : Y, (m (0,y,0)).2.1 = 0 → y = 0)
    (u : F → Y) (hu : ∀ a, (m (lift u a)).2.1 = 0) (a : F) :
    cost m u (k (cost m u a)) = k a := by
  have h := hm (lift u a)
  rw [invariant k m hm hc u hu] at h
  have eq1 : cost m u (-k (cost m u a)) = - k a := congrArg Prod.fst h
  have neg : ∀ v, cost m u (-v) = -cost m u v := by
    intro v
    have he : ((-v,-u v,0) : X F Y) = -lift u v := by simp [lift]
    have hneg : (m (-v,-u v,0)).2.1 = 0 := by
      rw [he, map_neg]
      change -(m (lift u v)).2.1 = 0
      rw [hu,neg_zero]
    have hb := stationary_unique m hc u hu _ _ hneg
    have hL : lift u (-v) = -lift u v := by
      rw [← he]
      unfold lift
      rw [hb]
    unfold cost
    rw [hL,map_neg]
    rfl
  rw [neg] at eq1
  exact neg_injective eq1

end Algebra

#print axioms square
#print axioms stationary_unique
#print axioms invariant
#print axioms minimized_symplectic

end SymplecticTransfer

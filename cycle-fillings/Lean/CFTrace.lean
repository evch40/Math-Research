import CFBase
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Modulo two, every cut in a sphere that splits its two
boundary vertices is crossed by an edge of that sphere. -/
open Finset
open scoped Classical
namespace CycleFill
variable {n : ℕ} [NeZero n] {V : Type*} [Fintype V]
namespace Faces
variable {G : Metric n V} (K : Faces G)

private theorem swapZero (A : V → V → ZMod 2) (s : ∀ x y, A x y = A y x)
    (d : ∀ x, A x x = 0) : (∑ x, ∑ y, A x y) = 0 := by
  rw [← Fintype.sum_prod_type' A]
  apply sum_involution (fun p _ => (p.2,p.1))
  · rintro ⟨x,y⟩ _
    change A x y + A y x = 0
    rw [s x y]
    generalize A y x = u
    exact (show ∀ w : ZMod 2, w+w=0 by decide) u
  · rintro ⟨x,y⟩ _ h e
    obtain rfl : y=x := congrArg Prod.fst e
    exact h (d _)
  · intros; exact mem_univ _
  · intros; rfl

private theorem permute (F : V → V → ZMod n → ZMod 2) :
    (∑ x, ∑ y, ∑ i, F x y i) = ∑ i, ∑ x, ∑ y, F x y i := by
  rw [sum_comm (s:= (univ : Finset (ZMod n))) (t:=(univ : Finset V))]
  exact sum_congr rfl (fun _ _ => sum_comm)

private theorem trace (M : V → V → ZMod 2) :
    (∑ x, ∑ y, ∑ z, if K.cell x y z then M x y else 0) =
    ∑ i : ZMod n, (M (G.c i) (G.c (i+1)) + M (G.c (i+1)) (G.c i)) := by
  have h : ∀ x y z, (if K.cell x y z then M x y else 0) =
      M x y * (if K.cell x y z then 1 else 0) := by
    intro x y z; split <;> simp
  simp_rw [h, ← Finset.mul_sum, K.boundary, Finset.mul_sum]
  rw [permute]
  apply sum_congr rfl
  intro i _
  simp [mul_add, mul_ite, ite_and, sum_add_distrib]

private noncomputable def test (A B : V → Prop) (x y : V) : ZMod 2 := if A x ∧ B y then 1 else 0

private theorem splitZero (A B : V → Prop)
    (cl : ∀ x y z, A x → B y → K.cell x y z → A z ∨ B z)
    (dj : ∀ z, A z → B z → False) :
    (∑ x, ∑ y, ∑ z, if K.cell x y z then
      (if A x ∧ B y then (1 : ZMod 2) else 0) else 0) = 0 := by
  let F := fun x y z => if K.cell x y z ∧ A x ∧ B y ∧ A z then (1 : ZMod 2) else 0
  let H := fun x y z => if K.cell x y z ∧ A x ∧ B y ∧ B z then (1 : ZMod 2) else 0
  have eq : ∀ x y z, (if K.cell x y z then
       (if A x ∧ B y then (1 : ZMod 2) else 0) else 0) = F x y z + H x y z := by
    intro x y z
    dsimp [F,H]
    by_cases h : K.cell x y z
    · by_cases h1 : A x
      · by_cases h2 : B y
        · rcases cl x y z h1 h2 h with h3|h3
          · simp [h,h1,h2,h3,show ¬B z from dj z h3]
          · simp [h,h1,h2,h3,show ¬A z from fun ha => dj z ha h3]
        · simp [h2]
      · simp [h1]
    · simp [h]
  simp_rw [eq,sum_add_distrib]
  have a : (∑ x, ∑ y, ∑ z, F x y z) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro y _
    apply swapZero
    · intro x z
      have ht : K.cell x y z ↔ K.cell z y x := ⟨fun h => K.left h,fun h => K.left h⟩
      simp [F,ht,and_comm,and_left_comm,and_assoc]
    · intro x
      have ht : ¬ K.cell x y x := by
        intro h
        have := K.edge (K.right h)
        simp [G.diag] at this
      simp [F,ht]
  rw [a, zero_add]
  apply sum_eq_zero
  intro x _
  apply swapZero
  · intro y z
    have ht : K.cell x y z ↔ K.cell x z y := ⟨fun h => K.right h,fun h => K.right h⟩
    simp [H,ht,and_comm,and_left_comm,and_assoc]
  · intro y
    have ht : ¬ K.cell x y y := by
      intro h
      have := K.edge (K.left h)
      simp [G.diag] at this
    simp [H,ht]

/-- A subset of a nondegenerate sphere closed under its unit edges
contains the right endpoint whenever it contains the left one. -/
theorem across (K : Faces G) (t : ZMod n) {r : ℕ} (hr : 0<r) (hs : 2*r<n)
    (B : V → Prop) (hB : ∀ y, B y → G.d (G.c t) y = r)
    (hL : B (G.c (t-r)))
    (step : ∀ y z, B y → G.d (G.c t) z = r → G.d y z = 1 → B z) :
    B (G.c (t+r)) := by
  by_contra hh
  let A := fun x => G.d (G.c t) x + 1 = r
  let M := test A B
  have cl : ∀ x y z, A x → B y → K.cell x y z → A z ∨ B z := by
    intro x y z hx hy h
    dsimp [A] at *
    have u := G.tri (G.c t) x z
    have v := G.tri (G.c t) z y
    have e := K.edge (K.right h)
    have e' := K.edge (K.left h)
    have := hB _ hy
    by_cases hz : G.d (G.c t) z = r
    · exact Or.inr (step _ _ hy hz (by rw [G.sym]; exact e'))
    · exact Or.inl (by omega)
  have no : ∀ z, A z → B z → False := by
    intro z h hb
    dsimp [A] at h
    have := hB _ hb
    omega
  have hz := (K.trace M).symm.trans (K.splitZero A B cl no)
  have term : ∀ i : ZMod n, M (G.c i) (G.c (i+1)) + M (G.c (i+1)) (G.c i) =
      if t-r = i then (1 : ZMod 2) else 0 := by
    intro i
    let j := (i-t).val
    have lj : j < n := ZMod.val_lt _
    have ji : t+j = i := by
      dsimp [j]; rw [ZMod.natCast_zmod_val,add_sub_cancel]
    have fj : t+↑(j+1) = i+1 := by push_cast; rw [← add_assoc,ji]
    have a := G.iso t j (by omega)
    have b := G.iso t (j+1) (by omega)
    rw [ji] at a
    rw [fj] at b
    have u : ¬ (A (G.c i) ∧ B (G.c (i+1))) := by
      rintro ⟨u,v⟩
      dsimp [A] at u
      have h := hB _ v
      have je : j+1=r := by omega
      rw [je] at fj
      exact hh (by rwa [fj])
    have w : A (G.c (i+1)) ∧ B (G.c i) ↔ t-r=i := by
      constructor
      · rintro ⟨w,v⟩
        dsimp [A] at w
        have h := hB _ v
        have je : j+r=n := by omega
        have z : (j : ZMod n) + r = 0 := by
          rw [← Nat.cast_add,je,ZMod.natCast_self]
        rw [sub_eq_iff_eq_add,← ji,add_assoc,z,add_zero]
      · intro h
        rw [← h]
        refine ⟨?_,hL⟩
        have x : t-r+1 = t-↑(r-1) := by rw [Nat.cast_sub hr]; push_cast; ring
        dsimp [A]
        rw [x,G.nearL _ (by omega)]
        omega
    simp [M,test,u,w]
  simp_rw [term] at hz
  simp at hz
end Faces
end CycleFill

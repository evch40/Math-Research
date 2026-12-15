import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
Finite-dimensional step of the positive-measure cross argument.
In the paper P and A below absorb the adjoint and the signature J.
No analytic or operator-theoretic theorem is assumed in this module.
-/

namespace PositiveCrosses

open Module

variable {𝕜 U V W : Type*} [Field 𝕜]
  [AddCommGroup U] [Module 𝕜 U]
  [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] [FiniteDimensional 𝕜 W]

/-- The ranks of three successive blocks fit in the ambient space V. -/
theorem rectangle_bound (P A : V →ₗ[𝕜] W) (B D : U →ₗ[𝕜] V)
    (hPB : P.comp B = 0) (hPD : P.comp D = 0) (hAB : A.comp B = 0) :
    finrank 𝕜 P.range + finrank 𝕜 B.range + finrank 𝕜 (A.comp D).range ≤
    finrank 𝕜 V := by
  obtain ⟨s, hs⟩ :=
    P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  obtain ⟨t, ht⟩ :=
    (A.comp D).rangeRestrict.exists_rightInverse_of_surjective
      (A.comp D).range_rangeRestrict
  have sp (x : P.range) : P (s x) = x.val :=
    congrArg Subtype.val (DFunLike.congr_fun hs x)
  have ta (z : (A.comp D).range) : A (D (t z)) = z.val :=
    congrArg Subtype.val (DFunLike.congr_fun ht z)
  let X := P.range × B.range
  let Z := (A.comp D).range
  let C : X →ₗ[𝕜] V :=
    s.comp (LinearMap.fst 𝕜 P.range B.range) +
      B.range.subtype.comp (LinearMap.snd 𝕜 P.range B.range)
  let F : X × Z →ₗ[𝕜] V :=
    C.comp (LinearMap.fst 𝕜 X Z) + (D.comp t).comp (LinearMap.snd 𝕜 X Z)
  have pb : ∀ y : B.range, P y.val = 0 := fun y =>
    (LinearMap.range_le_ker_iff.mpr hPB) y.property
  have ab : ∀ y : B.range, A y.val = 0 := fun y =>
    (LinearMap.range_le_ker_iff.mpr hAB) y.property
  have pd (u : U) : P (D u) = 0 := DFunLike.congr_fun hPD u
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    rintro ⟨⟨x,y⟩,z⟩ h
    change s x + y.val + D (t z) = 0 at h
    have hx : x = 0 := by
      apply Subtype.ext
      change x.val = (0 : W)
      simpa only [map_add, sp, pb, pd, map_zero, add_zero] using congrArg P h
    subst x
    rw [map_zero, zero_add] at h
    have hz : z = 0 := by
      apply Subtype.ext
      change z.val = (0 : W)
      simpa only [map_add, ab, ta, map_zero, zero_add] using congrArg A h
    subst z
    rw [map_zero, map_zero, add_zero] at h
    have hy : y = 0 := Subtype.ext h
    subst y
    rfl
  simpa only [X, Z, Module.finrank_prod] using
    LinearMap.finrank_le_finrank_of_injective hi

/-- If nonzero cross products have rank at least R, the fourth vanishes. -/
theorem rectangle_zero (P A : V →ₗ[𝕜] W) (B D : U →ₗ[𝕜] V) (R : ℕ)
    (hPB : P.comp B = 0) (hPD : P.comp D = 0) (hAB : A.comp B = 0)
    (hP : R ≤ finrank 𝕜 P.range) (hB : R ≤ finrank 𝕜 B.range)
    (hmin : A.comp D ≠ 0 → R ≤ finrank 𝕜 (A.comp D).range)
    (hn : finrank 𝕜 V < 3 * R) : A.comp D = 0 := by
  by_contra h
  have := rectangle_bound P A B D hPB hPD hAB
  specialize hmin h
  omega

/-- Equality in the rank bound forces both pivot ranks to be minimal. -/
theorem rectangle_rigid (P A : V →ₗ[𝕜] W) (B D : U →ₗ[𝕜] V) (R : ℕ)
    (hPB : P.comp B = 0) (hPD : P.comp D = 0) (hAB : A.comp B = 0)
    (hP : R ≤ finrank 𝕜 P.range) (hB : R ≤ finrank 𝕜 B.range)
    (hD : R ≤ finrank 𝕜 (A.comp D).range)
    (hn : finrank 𝕜 V = 3 * R) :
    finrank 𝕜 P.range = R ∧ finrank 𝕜 B.range = R := by
  have := rectangle_bound P A B D hPB hPD hAB
  omega

#print axioms rectangle_bound
#print axioms rectangle_zero
#print axioms rectangle_rigid

end PositiveCrosses

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
open Module
open scoped ComplexConjugate

namespace CoordinateLines

/-!
The two coordinate-line descent properties in CyclicThreshold.tex.
For any finite linear transform, the admissible vectors respecting the
real lines of a pattern in both domains form a real vector space. Cutting
it at one active time coordinate produces another *realized* pattern,
with dimension exactly one less. For any transform satisfying Parseval,
a deleted line is determined by all the other lines. These statements
do not assert the semialgebraic dimension estimates or the whole
sparse phase retrieval threshold theorem.
-/

variable {I J : Type}

local instance complexFinite : FiniteDimensional ℝ ℂ :=
  Complex.equivRealProdCLM.symm.toLinearEquiv.finiteDimensional

/-- A zero label forces a zero coordinate; nonzero labels specify real
lines through the origin, with no choice of orientation. -/
def onLine (a z : ℂ) : Prop := ∃ r : ℝ, z = r • a

private theorem onLine_refl (a : ℂ) : onLine a a :=
  ⟨1, by simp⟩

private theorem onLine_trans {a b c : ℂ} (ab : onLine a b) (bc : onLine b c) :
    onLine a c := by
  rcases ab with ⟨s,rfl⟩
  rcases bc with ⟨t,rfl⟩
  exact ⟨t*s, (mul_smul _ _ _).symm⟩

private theorem onLine_symm {a b : ℂ} (ab : onLine a b) (hb : b ≠ 0) :
    onLine b a := by
  rcases ab with ⟨s,rfl⟩
  have hs : s ≠ 0 := fun h => hb (by simp [h])
  exact ⟨s⁻¹, (inv_smul_smul₀ hs a).symm⟩

private theorem onLine_im {a b : ℂ} (ab : onLine a b) :
    (conj a * b).im = 0 := by
  rcases ab with ⟨s,rfl⟩
  simp only [Complex.mul_im, Complex.conj_im, Complex.conj_re,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

private theorem im_onLine {a b : ℂ} (ha : a ≠ 0)
    (zero : (conj a * b).im = 0) : onLine a b := by
  have im : (b/a).im = 0 := by
    rw [Complex.div_im, ← sub_div]
    simp only [Complex.mul_im, Complex.conj_im, Complex.conj_re] at zero
    have hx : b.im*a.re - b.re*a.im = 0 := by linarith
    rw [hx,zero_div]
  have eq : b/a = ↑(b/a).re := by
    apply Complex.ext <;> simp [im]
  exact ⟨(b/a).re, by rw [Complex.real_smul]; exact (div_eq_iff ha).mp eq⟩

variable (F : (I → ℂ) →ₗ[ℝ] (J → ℂ))

/-- Time and transformed coordinates, regarded as real-linear forms. -/
def coord (s : I ⊕ J) : (I → ℂ) →ₗ[ℝ] ℂ :=
  match s with
  | .inl i => LinearMap.proj i
  | .inr j => (LinearMap.proj j).comp F

def lineSpace (d : I → ℂ) : Submodule ℝ (I → ℂ) where
  carrier := {v | ∀ s, onLine (coord F s d) (coord F s v)}
  zero_mem' := by
    intro s
    exact ⟨0, by simp⟩
  add_mem' := by
    intro x y hx hy s
    obtain ⟨a,ha⟩ := hx s
    obtain ⟨b,hb⟩ := hy s
    exact ⟨a+b, by rw [map_add, ha, hb, add_smul]⟩
  smul_mem' := by
    intro c x hx s
    obtain ⟨a,ha⟩ := hx s
    exact ⟨c*a, by rw [map_smul, ha, mul_smul]⟩

theorem mem_self (d : I → ℂ) : d ∈ lineSpace F d :=
  fun _ => onLine_refl _

def cut (d : I → ℂ) (i : I) : Submodule ℝ (I → ℂ) :=
  lineSpace F d ⊓ (coord F (.inl i)).ker

theorem mem_cut {d v : I → ℂ} {i : I} :
    v ∈ cut F d i ↔ v ∈ lineSpace F d ∧ v i = 0 := Iff.rfl

variable [Fintype I] [Fintype J]

/-- One real affine combination of two vectors keeps the union of
their active coordinates in the two domains. -/
private theorem union_active (x y : I → ℂ) :
    ∃ t : ℝ, ∀ s, coord F s (x + t • y) = 0 →
      coord F s x = 0 ∧ coord F s y = 0 := by
  let bad := fun s => (-(coord F s x) / coord F s y).re
  obtain ⟨t,ht⟩ := (Set.finite_range bad).exists_notMem
  refine ⟨t, ?_⟩
  intro s eq
  rw [map_add,map_smul,Complex.real_smul] at eq
  by_cases hy : coord F s y = 0
  · exact ⟨by simpa [hy] using eq, hy⟩
  · have h : (t : ℂ) = -coord F s x / coord F s y :=
      (eq_div_iff hy).mpr (eq_neg_of_add_eq_zero_right eq)
    exact False.elim (ht ⟨s, by simp [bad, ← h]⟩)

/-- A single vector in a subspace realizes all possible nonzero coordinates. -/
private theorem active_vector (U : Submodule ℝ (I → ℂ)) :
    ∃ z ∈ U, ∀ s, coord F s z = 0 →
      ∀ v ∈ U, coord F s v = 0 := by
  classical
  suffices ∀ S : Finset (I ⊕ J), ∃ z ∈ U, ∀ s ∈ S, coord F s z = 0 →
      ∀ v ∈ U, coord F s v = 0 by
    obtain ⟨z,hz,full⟩ := this Finset.univ
    exact ⟨z,hz,fun s => full s (Finset.mem_univ s)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0,U.zero_mem,by simp⟩
  | @insert s S _ ih =>
    obtain ⟨x,hx,old⟩ := ih
    by_cases hs : ∀ v ∈ U, coord F s v = 0
    · refine ⟨x,hx,?_⟩
      intro j hj h
      rcases Finset.mem_insert.mp hj with rfl|hm
      · exact hs
      · exact old j hm h
    · push Not at hs
      obtain ⟨y,hy,ne⟩ := hs
      obtain ⟨t,ht⟩ := union_active F x y
      refine ⟨x+t • y,U.add_mem hx (U.smul_mem t hy),?_⟩
      intro j hj h
      obtain ⟨ex,ey⟩ := ht j h
      rcases Finset.mem_insert.mp hj with rfl|hm
      · exact False.elim (ne ey)
      · exact old j hm ex

/-- The whole cut space is an actual coordinate-line space. It need not
have the same support as the old pattern minus just one coordinate. -/
theorem cut_is_realized (d : I → ℂ) (i : I) :
    ∃ z ∈ cut F d i, lineSpace F z = cut F d i := by
  obtain ⟨z,hz,full⟩ := active_vector F (cut F d i)
  obtain ⟨hd,hi⟩ := (mem_cut F).mp hz
  refine ⟨z,hz,Submodule.ext (fun v => ⟨?_,?_⟩)⟩
  · intro hv
    apply (mem_cut F).mpr
    refine ⟨fun s => onLine_trans (hd s) (hv s),?_⟩
    obtain ⟨t,ht⟩ := hv (.inl i)
    change v i = t • z i at ht
    simpa [hi] using ht
  · intro hv s
    by_cases h : coord F s z = 0
    · exact ⟨0,by rw [full s h v hv,zero_smul]⟩
    · exact onLine_trans (onLine_symm (hd s) h) (((mem_cut F).mp hv).1 s)

section Dimension

omit [Fintype J] in
private theorem cut_drop (d : I → ℂ) (i : I) (hi : d i ≠ 0) :
    finrank ℝ (cut F d i) + 1 = finrank ℝ (lineSpace F d) := by
  let U := lineSpace F d
  let W := cut F d i
  let decomp : (W × ℝ) →ₗ[ℝ] U :=
    { toFun := fun v => ⟨v.1.val + v.2 • d,
          U.add_mem ((mem_cut F).mp v.1.property).1 (U.smul_mem _ (mem_self F d))⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        change (x.1.val + y.1.val) + (x.2 + y.2) • d =
          (x.1.val + x.2 • d) + (y.1.val + y.2 • d)
        rw [add_smul, add_add_add_comm]
      map_smul' := by
        intro c x
        apply Subtype.ext
        change c • x.1.val + (c*x.2) • d = c • (x.1.val + x.2 • d)
        rw [smul_add,mul_smul] }
  have bij : Function.Bijective decomp := by
    constructor
    · intro x y eq
      have hx := ((mem_cut F).mp x.1.property).2
      have hy := ((mem_cut F).mp y.1.property).2
      have e : x.1.val + x.2 • d = y.1.val + y.2 • d :=
        congrArg Subtype.val eq
      have at_i := congrFun e i
      simp only [Pi.add_apply,Pi.smul_apply,hx,hy,zero_add] at at_i
      have sc : x.2 = y.2 := smul_left_injective ℝ hi at_i
      rw [sc] at e
      exact Prod.ext (Subtype.ext (add_right_cancel e)) sc
    · intro v
      obtain ⟨a,ha⟩ := v.property (.inl i)
      change v.val i = a • d i at ha
      have hs : v.val - a • d ∈ W :=
        (mem_cut F).mpr ⟨U.sub_mem v.property (U.smul_mem a (mem_self F d)),
          by simp [ha]⟩
      refine ⟨(⟨v.val - a • d,hs⟩,a), Subtype.ext ?_⟩
      exact sub_add_cancel _ _
  have eq := (LinearEquiv.ofBijective decomp bij).finrank_eq
  rw [finrank_prod,finrank_self] at eq
  exact eq

/-- Cutting any active time coordinate loses exactly one real dimension
and gives another realizable pattern. -/
theorem coordinateLineDescent (d : I → ℂ) (i : I) (hi : d i ≠ 0) :
    ∃ z ∈ cut F d i, lineSpace F z = cut F d i ∧
      finrank ℝ (lineSpace F z) + 1 = finrank ℝ (lineSpace F d) := by
  obtain ⟨z,hz,eq⟩ := cut_is_realized F d i
  exact ⟨z,hz,eq,by rw [eq]; exact cut_drop F d i hi⟩

end Dimension

/-- The one omitted time line is forced by all other lines. The
hypotheses also allow zero coordinates, which stay zero. -/
theorem deletedLineForced
    (parseval : ∀ x y, (∑ i, conj (x i) * y i) =
      ∑ j, conj (F x j) * F y j)
    (d v : I → ℂ) (i : I) (hi : d i ≠ 0)
    (rest : ∀ j, j ≠ i → onLine (d j) (v j))
    (freq : ∀ j, onLine (F d j) (F v j)) : onLine (d i) (v i) := by
  classical
  apply im_onLine hi
  have h := congrArg Complex.im (parseval d v)
  rw [Complex.im_sum,Complex.im_sum] at h
  rw [Finset.sum_eq_single i (fun j _ hji => onLine_im (rest j hji))
      (by simp), Finset.sum_eq_zero (fun j _ => onLine_im (freq j))] at h
  exact h

end CoordinateLines

#print axioms CoordinateLines.coordinateLineDescent
#print axioms CoordinateLines.deletedLineForced


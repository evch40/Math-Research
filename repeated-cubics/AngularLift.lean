import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Finite angular-lift obstruction used by the checker for
"Cross-Wigner zeros near the cubic discriminant".

Angles are in units of π/4. A half-plane with normal number k
restricts an argument to one of the intervals (k+8s−2,k+8s+2).
The inputs of the graph lemma are these interval tests, not
floating-point approximations to any angle.
-/

namespace AngularLift

open Set

def arc (a b : ℤ) : ℤ := (b-a+12)%8-4

def inside (θ : ℝ) (a : ℤ) : Prop := (a : ℝ) - 2 < θ ∧ θ < (a : ℝ) + 2

theorem overlap {θ : ℝ} {a b : ℤ} (ha : inside θ a) (hb : inside θ b) :
    -4 < b-a ∧ b-a < 4 := by
  have hl : (-4 : ℝ) < ((b-a : ℤ) : ℝ) := by
    rw [Int.cast_sub]
    linarith [ha.1, hb.2]
  have hr : ((b-a : ℤ) : ℝ) < (4 : ℝ) := by
    rw [Int.cast_sub]
    linarith [ha.2, hb.1]
  exact_mod_cast And.intro hl hr

theorem liftedStep {θ : ℝ} {a b r s : ℤ}
    (ha : inside θ (a + 8*r)) (hb : inside θ (b + 8*s)) :
    arc a b = b+8*s - (a+8*r) := by
  have h := overlap ha hb
  unfold arc
  omega

/-- An edge in one half-plane has the same chart offset at both ends. -/
theorem sameChart {θ : ℝ → ℝ} {k r s : ℤ}
    (hc : ContinuousOn θ (Icc 0 1))
    (cover : ∀ t ∈ Icc (0:ℝ) 1, ∃ n : ℤ, inside (θ t) (k+8*n))
    (ha : inside (θ 0) (k+8*r)) (hb : inside (θ 1) (k+8*s)) :
    r = s := by
  have skip (n : ℤ) : ∀ t ∈ Icc (0:ℝ) 1, θ t ≠ (((k+8*n+4 : ℤ) : ℝ)) := by
    intro t ht he
    obtain ⟨m, hm⟩ := cover t ht
    have hz : inside (θ t) (k+8*n+4) := by
      unfold inside
      rw [he]
      constructor <;> linarith
    have := overlap hz hm
    omega
  rcases lt_trichotomy r s with hrs | hrs | hrs
  · have hab : ((k+8*r+4 : ℤ) : ℝ) ∈ Icc (θ 0) (θ 1) := by
      have hgap : ((k+8*r+4 : ℤ) : ℝ) ≤ ((k+8*s-4 : ℤ) : ℝ) := by
        exact_mod_cast show k+8*r+4 ≤ k+8*s-4 by omega
      rw [Int.cast_sub, Int.cast_ofNat] at hgap
      constructor
      · rw [Int.cast_add, Int.cast_ofNat]
        linarith [ha.2]
      · linarith [hb.1]
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num) hc hab
    exact False.elim (skip r t ht he)
  · exact hrs
  · have hab : ((k+8*s+4 : ℤ) : ℝ) ∈ Icc (θ 1) (θ 0) := by
      have hgap : ((k+8*s+4 : ℤ) : ℝ) ≤ ((k+8*r-4 : ℤ) : ℝ) := by
        exact_mod_cast show k+8*s+4 ≤ k+8*r-4 by omega
      rw [Int.cast_sub, Int.cast_ofNat] at hgap
      constructor
      · rw [Int.cast_add, Int.cast_ofNat]
        linarith [hb.2]
      · linarith [ha.1]
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (by norm_num) hc hab
    exact False.elim (skip s t ht he)

/-- If the breadth-first test finds an inconsistent graph of chart
increments, there is no continuous real argument compatible with the
input charts. The vertex and edge sets need not be finite. -/
theorem potential {V E : Type*} (src dst : E → V) (normal : V → ℤ)
    (edge : E → ℤ) (angle : V → ℝ) (curve : E → ℝ → ℝ)
    (ha : ∀ v, ∃ m : ℤ, inside (angle v) (normal v + 8*m))
    (hc : ∀ e, ContinuousOn (curve e) (Icc 0 1))
    (hl : ∀ e, curve e 0 = angle (src e))
    (hr : ∀ e, curve e 1 = angle (dst e))
    (he : ∀ e, ∀ t ∈ Icc (0:ℝ) 1, ∃ n : ℤ, inside (curve e t) (edge e+8*n)) :
    ∃ label : V → ℤ, ∀ e, label (dst e) - label (src e) =
      arc (normal (src e)) (edge e) + arc (edge e) (normal (dst e)) := by
  let m (v : V) : ℤ := Classical.choose (ha v)
  have hm (v : V) : inside (angle v) (normal v + 8*m v) := Classical.choose_spec (ha v)
  refine ⟨fun v => normal v + 8*m v, ?_⟩
  intro e
  obtain ⟨r, h0⟩ := he e 0 (by simp)
  obtain ⟨s, h1⟩ := he e 1 (by simp)
  have h := sameChart (hc e) (he e) h0 h1
  subst s
  rw [hl] at h0
  rw [hr] at h1
  rw [liftedStep (hm _) h0, liftedStep h1 (hm _)]
  ring

/-- The compressed affine test. All coefficients are measured in units
of the compressor h. The constant is one of the seven terms, with
coordinate and midpoint 1 and half-width 0. -/
theorem margin (x m d a c : Fin 7 → ℝ) (E : ℝ)
    (hx : ∀ j, |x j| ≤ 1)
    (hm : ∀ j, |m j-x j| ≤ d j)
    (hc : ∀ j, |a j-c j| ≤ 1)
    (pass : 7+E < ∑ j, (a j*m j - |a j| * d j)) :
    E < ∑ j, c j*x j := by
  have h (j : Fin 7) : a j*m j - |a j| * d j - c j*x j ≤ 1 := by
    have left : a j * (m j-x j) ≤ |a j| * d j := by
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hm j) (abs_nonneg _)
    have right : (a j-c j)*x j ≤ 1 := by
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      exact (mul_le_mul (hc j) (hx j) (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
    linarith
  have total : ∑ j, (a j*m j - |a j| * d j - c j*x j) ≤ ∑ _j : Fin 7, (1 : ℝ) :=
    Finset.sum_le_sum fun j _ => h j
  rw [Finset.sum_sub_distrib] at total
  norm_num at total
  rw [Finset.sum_sub_distrib] at pass
  linarith

/-- The vertex reserves control an interior Bernstein coefficient
(normalized by the appropriate binomial coefficient). -/
theorem interior {L R B E t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hl : E < L) (hr : E < R)
    (herr : |(1-t)*L+t*R-B| ≤ E) : 0 < B := by
  have ge : min L R ≤ (1-t)*L+t*R := by
    have a := mul_le_mul_of_nonneg_left (min_le_left L R) (sub_nonneg.mpr ht')
    have b := mul_le_mul_of_nonneg_left (min_le_right L R) ht
    linarith
  have he : E < min L R := lt_min hl hr
  linarith [(abs_le.mp herr).2]

/-- Positive scalar projections of a tensor Bernstein patch stay
positive at every pair of barycentric coordinates, including end
points. The two supplied weight arrays encode the two monomial rows. -/
theorem patch {n m : ℕ} (p : Fin n → Fin m → ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ)
    (hp : ∀ i j, 0 < p i j)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (su : ∃ i, 0 < u i) (sv : ∃ j, 0 < v j) :
    0 < ∑ i, ∑ j, u i * v j * p i j := by
  obtain ⟨i, hi⟩ := su
  obtain ⟨j, hj⟩ := sv
  have h (i : Fin n) (j : Fin m) : 0 ≤ u i * v j * p i j :=
    mul_nonneg (mul_nonneg (hu _) (hv _)) (hp i j).le
  refine Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => h a b) ?_
  refine ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun b _ => h i b) ?_⟩
  exact ⟨j, Finset.mem_univ _, mul_pos (mul_pos hi hj) (hp i j)⟩

#print axioms margin
#print axioms interior
#print axioms patch
#print axioms overlap
#print axioms liftedStep
#print axioms sameChart
#print axioms potential

end AngularLift

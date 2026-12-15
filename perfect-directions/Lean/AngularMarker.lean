import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

open Finset

/-!
# Signed half-cubes for exact angular exclusion

The input aᵢ is the real projection of the i-th displacement. A corner
is retained if the product of the signs is +1. In odd dimension, the
projected list is symmetric iff at least one coordinate is zero. In
the other case exactly one extreme is retained, with a uniform gap
given a common lower bound on the absolute values of the inputs.
-/

namespace AngularMarker

variable {ι : Type} [Fintype ι] [DecidableEq ι]
noncomputable section

/-- 'true' is the negative sign. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

def parity (σ : ι → Bool) : ℝ := ∏ i, sgn (σ i)

def proj (a : ι → ℝ) (σ : ι → Bool) : ℝ := ∑ i, sgn (σ i) * a i

def radius (a : ι → ℝ) : ℝ := ∑ i, |a i|

def opp (σ : ι → Bool) (i : ι) : Bool := !(σ i)

def turn (j : ι) (σ : ι → Bool) (i : ι) : Bool :=
  if i = j then σ i else !(σ i)

def top (a : ι → ℝ) (i : ι) : Bool := decide (a i < 0)

private lemma sgn_not (b : Bool) : sgn (!b) = - sgn b := by
  cases b <;> simp [sgn]

omit [DecidableEq ι] in
private lemma parity_cases (σ : ι → Bool) :
    parity σ = 1 ∨ parity σ = -1 := by
  apply sq_eq_one_iff.mp
  unfold parity
  rw [← Finset.prod_pow]
  have h (i : ι) : sgn (σ i) ^ 2 = 1 := by cases e : σ i <;> simp [sgn]
  simp [h]

omit [DecidableEq ι] in
private lemma parity_opp (ho : Odd (Fintype.card ι)) (σ : ι → Bool) :
    parity (opp σ) = -parity σ := by
  have h (i : ι) : sgn (opp σ i) = (-1 : ℝ) * sgn (σ i) := by
    simp [opp, sgn_not]
  simp only [parity, h, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, ho.neg_one_pow]
  rw [neg_one_mul]

omit [DecidableEq ι] in
private lemma proj_opp (a : ι → ℝ) (σ : ι → Bool) :
    proj a (opp σ) = -proj a σ := by
  simp [proj, opp, sgn_not]

omit [Fintype ι] [DecidableEq ι] in
private lemma opp_opp (σ : ι → Bool) : opp (opp σ) = σ := by
  funext i
  simp [opp]

omit [Fintype ι] in
private lemma turn_inv (j : ι) : Function.Involutive (turn j) := by
  intro σ
  funext i
  by_cases hij : i = j <;> simp [turn, hij]

private lemma parity_turn (ho : Odd (Fintype.card ι)) (j : ι) (σ : ι → Bool) :
    parity (turn j σ) = parity σ := by
  have h (i : ι) : sgn (turn j σ i) =
      (if i = j then (-1 : ℝ) else 1) * sgn (opp σ i) := by
    by_cases hij : i = j <;> simp [turn, opp, sgn_not, hij]
  unfold parity
  simp only [h, Finset.prod_mul_distrib]
  have c : (∏ i : ι, if i = j then (-1 : ℝ) else 1) = -1 := by
    simp
  rw [c]
  change (-1 : ℝ) * parity (opp σ) = parity σ
  rw [parity_opp ho]
  ring

/-- At a zero projected coordinate, negating all the other signs pairs
the entire retained list with its reflection, including multiplicities. -/
theorem zero_pairing (ho : Odd (Fintype.card ι)) (a : ι → ℝ) (j : ι)
    (hj : a j = 0) :
    ∃ e : Equiv.Perm (ι → Bool), ∀ σ,
      parity (e σ) = parity σ ∧ proj a (e σ) = -proj a σ := by
  refine ⟨Function.Involutive.toPerm (turn j) (turn_inv j), ?_⟩
  intro σ
  refine ⟨parity_turn ho j σ, ?_⟩
  change proj a (turn j σ) = -proj a σ
  rw [← proj_opp]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hij : i = j
  · subst i
    simp [hj]
  · simp [turn, hij, opp]

omit [Fintype ι] [DecidableEq ι] in
private lemma hit (a : ι → ℝ) (i : ι) :
    sgn (top a i) * a i = |a i| := by
  by_cases h : a i < 0
  · simp [top, sgn, h, abs_of_neg h]
  · simp [top, sgn, h, abs_of_nonneg (not_lt.mp h)]

omit [DecidableEq ι] in
private lemma proj_top (a : ι → ℝ) : proj a (top a) = radius a := by
  simp [proj, hit, radius]

omit [DecidableEq ι] in
private lemma gap (a : ι → ℝ) (δ : ℝ) (ha : ∀ i, δ ≤ |a i|)
    (σ : ι → Bool) (hn : σ ≠ top a) : proj a σ ≤ radius a - 2 * δ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  have hnsgn : sgn (σ j) = -sgn (top a j) := by
    cases h : σ j <;> cases h' : top a j <;> simp_all [sgn]
  have hl (i : ι) (_ : i ∈ (univ : Finset ι)) : 0 ≤ |a i| - sgn (σ i) * a i := by
    cases h : σ i
    · simpa [sgn] using le_abs_self (a i)
    · simp only [sgn, ite_true, neg_one_mul]
      exact sub_nonneg.mpr (neg_le_abs (a i))
  have hs := Finset.single_le_sum hl (mem_univ j)
  rw [Finset.sum_sub_distrib, hnsgn, neg_mul, hit] at hs
  change |a j| - -|a j| ≤ radius a - proj a σ at hs
  linarith [ha j]

omit [DecidableEq ι] in
/-- A common lower bound δ on the projected displacements separates
the retained extreme from every other retained corner by at least
2δ in absolute projected size. -/
theorem isolated_extreme (ho : Odd (Fintype.card ι)) (a : ι → ℝ)
    (δ : ℝ) (ha : ∀ i, δ ≤ |a i|) :
    ∃ σ, parity σ = 1 ∧ |proj a σ| = radius a ∧
      ∀ τ, parity τ = 1 → τ ≠ σ → |proj a τ| ≤ radius a - 2 * δ := by
  have hr : 0 ≤ radius a := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have two (τ : ι → Bool) (h : τ ≠ top a) (h' : opp τ ≠ top a) :
      |proj a τ| ≤ radius a - 2 * δ := by
    have hl := gap a δ ha (opp τ) h'
    rw [proj_opp] at hl
    exact abs_le.mpr ⟨neg_le.mp hl, gap a δ ha τ h⟩
  rcases parity_cases (top a) with ht | ht
  · refine ⟨top a, ht, ?_, ?_⟩
    · rw [proj_top, abs_of_nonneg hr]
    · intro τ hτ hn
      refine two τ hn ?_
      intro he
      have hx := congrArg parity he
      rw [parity_opp ho, hτ, ht] at hx
      linarith
  · refine ⟨opp (top a), ?_, ?_, ?_⟩
    · rw [parity_opp ho, ht, neg_neg]
    · rw [proj_opp, abs_neg, proj_top, abs_of_nonneg hr]
    · intro τ hτ hn
      apply two τ
      · intro he
        rw [he, ht] at hτ
        linarith
      · intro he
        have hx := congrArg opp he
        rw [opp_opp] at hx
        exact hn hx

/-- Symmetry of the projected half-cube, with multiplicities:
the two lists have equal sums against every real test. -/
def Balanced (a : ι → ℝ) : Prop :=
  ∀ F : ℝ → ℝ, (∑ σ : ι → Bool, if parity σ = 1 then F (proj a σ) else 0) =
    ∑ σ : ι → Bool, if parity σ = 1 then F (-proj a σ) else 0

/-- The retained list has symmetric projections exactly in directions
orthogonal to one of its generating displacements. -/
theorem balanced_iff (ho : Odd (Fintype.card ι)) (a : ι → ℝ) :
    Balanced a ↔ ∃ i, a i = 0 := by
  constructor
  · intro hb
    by_contra hn
    have hpos (i : ι) : 0 < |a i| := abs_pos.mpr fun h => hn ⟨i, h⟩
    have hne : (univ : Finset ι).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_univ]
      exact ho.pos)
    obtain ⟨j, hj, hm⟩ := Finset.exists_min_image univ (fun i => |a i|) hne
    have hjp := hpos j
    have hr : 0 < radius a := Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨j, hj, hjp⟩
    obtain ⟨σ, hp, he, hg⟩ := isolated_extreme ho a |a j| fun i => hm i (mem_univ i)
    let F := fun x : ℝ => if x = proj a σ then (1 : ℝ) else 0
    have hl : 0 < ∑ τ : ι → Bool, if parity τ = 1 then F (proj a τ) else 0 := by
      apply Finset.sum_pos'
      · intro τ _
        simp only [F]
        split
        · split <;> simp
        · simp
      · exact ⟨σ, mem_univ σ, by simp [hp, F]⟩
    rw [hb F] at hl
    have hzero (τ : ι → Bool) (hτ : parity τ = 1) : -proj a τ ≠ proj a σ := by
      intro h
      by_cases heq : τ = σ
      · rw [heq] at h
        have : proj a σ = 0 := by linarith
        rw [this, abs_zero] at he
        linarith
      · have hu := hg τ hτ heq
        rw [← h, abs_neg] at he
        linarith
    have hz : (∑ τ : ι → Bool, if parity τ = 1 then F (-proj a τ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro τ _
      by_cases hτ : parity τ = 1
      · simp [hτ, F, hzero τ hτ]
      · simp [hτ]
    exact (ne_of_gt hl) hz
  · rintro ⟨j, hj⟩ F
    obtain ⟨e, he⟩ := zero_pairing ho a j hj
    apply Fintype.sum_equiv e
    intro σ
    rw [(he σ).1, (he σ).2, neg_neg]

end
end AngularMarker

#print axioms AngularMarker.zero_pairing
#print axioms AngularMarker.isolated_extreme
#print axioms AngularMarker.balanced_iff

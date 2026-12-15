import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Finset Module
open scoped InnerProductSpace
namespace AngularJet

/-! The signed-jet argument and its matching tensor count.
No assertion about existence of analytic jets is assumed beyond the
two explicit signed Gram hypotheses. -/

variable {P N : Type} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [NormedAddCommGroup N] [InnerProductSpace ℂ N]
variable {l : ℕ}

/-- The signed Gram matrix of the two sign blocks, in reverse triangular form. -/
structure Jet (x : Fin l → P) (y : Fin l → N) : Prop where
  below : ∀ i j : Fin l, i.val + j.val + 1 < l →
    ⟪x i, x j⟫_ℂ = ⟪y i, y j⟫_ℂ
  anti : ∀ i j : Fin l, i.val + j.val + 1 = l →
    ⟪x i, x j⟫_ℂ ≠ ⟪y i, y j⟫_ℂ

/-- Every initial segment of the full signed family is independent. -/
theorem Jet.initial {x : Fin l → P} {y : Fin l → N} (h : Jet x y)
    {m : ℕ} (e : Fin m → Fin l) (he : ∀ i, (e i).val = i.val) (a : Fin m → ℂ)
    (hx : ∑ i, a i • x (e i) = 0) (hy : ∑ i, a i • y (e i) = 0) :
    ∀ i, a i = 0 := by
  classical
  intro k
  by_contra hk
  let S := univ.filter fun j => a j ≠ 0
  have ne : S.Nonempty := ⟨k, by simp [S, hk]⟩
  let j := S.max' ne
  have hj : a j ≠ 0 := (mem_filter.mp (S.max'_mem ne)).2
  let i : Fin l := ⟨l - 1 - (e j).val, by omega⟩
  have ij : i.val + (e j).val + 1 = l := by dsimp [i]; omega
  have heq : ∑ k, a k * (⟪x i, x (e k)⟫_ℂ - ⟪y i, y (e k)⟫_ℂ) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← inner_smul_right, ← inner_sum, hx, hy,
      inner_zero_right, sub_zero]
  rw [sum_eq_single_of_mem j (mem_univ j)] at heq
  · exact mul_ne_zero hj (sub_ne_zero.mpr (h.anti i (e j) ij)) heq
  · intro b _ hb
    by_cases ha : a b = 0
    · simp [ha]
    have bl : b < j := lt_of_le_of_ne
      (S.le_max' b (by simp [S, ha])) hb
    have il : i.val + (e b).val + 1 < l := by rw [he] at ij ⊢; omega
    simp [h.below i (e b) il]

theorem Jet.swap {x : Fin l → P} {y : Fin l → N} (h : Jet x y) : Jet y x where
  below i j hlt := (h.below i j hlt).symm
  anti i j heq := (h.anti i j heq).symm

/-- Projection to either sign block is injective on the early isotropic block. -/
theorem Jet.first {x : Fin l → P} {y : Fin l → N} (h : Jet x y)
    {m : ℕ} (hm : 2*m ≤ l) (e : Fin m → Fin l)
    (he : ∀ i, (e i).val = i.val) : LinearIndependent ℂ (x ∘ e) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a hx
  change ∑ i, a i • x (e i) = 0 at hx
  apply h.initial e he a hx
  have h0 : ∀ i j : Fin m, ⟪x (e i), x (e j)⟫_ℂ = ⟪y (e i), y (e j)⟫_ℂ :=
    fun i j => h.below _ _ (by rw [he, he]; omega)
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have hxx := congrArg (fun u : P => ⟪u, u⟫_ℂ) hx
  simpa only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, h0,
    inner_zero_left] using hxx

/-- The entire jet block has full rank; each sign has at least half rounded down. -/
theorem Jet.inertia [FiniteDimensional ℂ P] [FiniteDimensional ℂ N]
    {x : Fin l → P} {y : Fin l → N} (h : Jet x y) :
    l ≤ finrank ℂ P + finrank ℂ N ∧ l / 2 ≤ min (finrank ℂ P) (finrank ℂ N) := by
  have li : LinearIndependent ℂ (fun i => (x i, y i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha
    have hx := congrArg Prod.fst ha
    have hy := congrArg Prod.snd ha
    apply h.initial id (fun _ => rfl) a
    · simpa only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, id_eq] using hx
    · simpa only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero, id_eq] using hy
  let e := Fin.castLE (show l / 2 ≤ l by omega)
  have hp : ∀ i, (e i).val = i.val := fun _ => rfl
  constructor
  · simpa only [Fintype.card_fin, finrank_prod] using li.fintype_card_le_finrank
  · apply le_min
    · simpa only [Fintype.card_fin] using
        (h.first (by omega) e hp).fintype_card_le_finrank
    · simpa only [Fintype.card_fin] using
        (h.swap.first (by omega) e hp).fintype_card_le_finrank

/-- Mixed jet bounds, after ordering the multi-indices lexicographically. -/
theorem slab_counts [FiniteDimensional ℂ P] [FiniteDimensional ℂ N]
    {d : ℕ} (m : Fin d → ℕ) (order : ∀ i, 2 ≤ m i)
    (hl : l = ∏ i, (m i + 1))
    {x : Fin l → P} {y : Fin l → N} (h : Jet x y) :
    3 ^ d ≤ finrank ℂ P + finrank ℂ N ∧
    (3 ^ d - 1) / 2 ≤ min (finrank ℂ P) (finrank ℂ N) := by
  have hprod : 3 ^ d ≤ l := by
    rw [hl]
    calc
      3 ^ d = ∏ _i : Fin d, (3 : ℕ) := by simp
      _ ≤ ∏ i, (m i + 1) := Finset.prod_le_prod fun i _ => by have := order i; omega
  have hcounts := h.inertia
  omega

/-- Pair of sign counts under successive tensoring by sign pattern (2,1).
The initial counts (1,0) correspond to a rank-one positive projector. -/
def tensorSigns : ℕ → ℕ × ℕ
| 0 => (1, 0)
| n+1 =>
  let (a,b) := tensorSigns n
  (2*a+b, a+2*b)

theorem tensor_counts (d : ℕ) :
    (tensorSigns d).1 = (3 ^ d + 1) / 2 ∧
    (tensorSigns d).2 = (3 ^ d - 1) / 2 := by
  have ht : (tensorSigns d).1 + (tensorSigns d).2 = 3 ^ d ∧
      (tensorSigns d).1 = (tensorSigns d).2 + 1 := by
    induction d with
    | zero => simp [tensorSigns]
    | succ d ih =>
      simp only [tensorSigns, pow_succ]
      omega
  omega

/-- The obstruction and sufficient inequalities on a projection of size d.
The first pair is for ordinary rank comparison, the second for strict. -/
theorem thresholds (d r : ℕ) (hr : 0 < r) :
    ((tensorSigns d).1 ≤ r ↔ 3 ^ d ≤ 2*r - 1) ∧
    ((tensorSigns d).2 ≤ r ↔ 3 ^ d ≤ 2*r + 1) := by
  have hd : (3 : ℕ)^d % 2 = 1 := by
    induction d with
    | zero => decide
    | succ d ih => rw [pow_succ]; omega
  have ht := tensor_counts d
  omega

#print axioms AngularJet.Jet.initial
#print axioms AngularJet.Jet.first
#print axioms AngularJet.Jet.inertia
#print axioms AngularJet.slab_counts
#print axioms AngularJet.tensor_counts
#print axioms AngularJet.thresholds
end AngularJet

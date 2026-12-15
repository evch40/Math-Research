import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The weighted path comparison for Kirchhoff optimization

These results prove the level-path energy and cut-defect estimates in
Section 3 of *Kirchhoff-index augmentation I*. They are formulated for the
finite electrical data after elimination of the nonterminals. No graph
elimination theorem or end-to-end approximation result is asserted here.
-/

open Finset
namespace Kirchhoff
noncomputable section
variable {E L P : Type*} [Fintype E] [Fintype L] [Fintype P]

/-- Cauchy--Schwarz along the gaps crossed by a single oriented edge.
The coefficients are allowed to be arbitrary nonnegative reals. -/
lemma segment_bound (s d b : L → ℝ)
    (hs : ∀ l, 0 ≤ s l) (hd : ∀ l, 0 < d l) :
    (∑ l, s l * b l) ^ 2 ≤
      (∑ l, s l * d l) * ∑ l, s l * (b l ^ 2 / d l) := by
  let f := fun l => Real.sqrt (s l * d l)
  let g := fun l => b l * f l / d l
  have hf (l : L) : f l ^ 2 = s l * d l :=
    Real.sq_sqrt (mul_nonneg (hs l) (hd l).le)
  have hfg (l : L) : f l * g l = s l * b l := by
    dsimp [g]
    rw [← mul_div_assoc, mul_left_comm (f l), ← sq, hf]
    have hl := hd l
    field_simp
  have hg (l : L) : g l ^ 2 = s l * (b l ^ 2 / d l) := by
    dsimp [g]
    rw [div_pow, mul_pow, hf]
    have hl := hd l
    field_simp
  simpa only [hf, hfg, hg] using sum_mul_sq_le_sq_mul_sq univ f g

/-- Entries of S indicate which level gaps are crossed by each edge.
For increasing levels, d gives their widths. -/
def span (S : E → L → ℝ) (d : L → ℝ) (e : E) : ℝ :=
  ∑ l, S e l * d l

/-- Flux across a level cut in the reference potential. -/
def flux (S : E → L → ℝ) (c : E → ℝ) (d : L → ℝ) (l : L) : ℝ :=
  ∑ e, c e * span S d e * S e l

/-- Conductance across a level cut, without the voltage factor. -/
def capacity (S : E → L → ℝ) (c : E → ℝ) (l : L) : ℝ :=
  ∑ e, c e * S e l

/-- Energy of a potential determined by its successive level increments. -/
def levelEnergy (S : E → L → ℝ) (c : E → ℝ) (b : L → ℝ) : ℝ :=
  ∑ e, c e * (span S b e) ^ 2

/-- Replacing the terminal network by the path of level cuts can only
raise the energy of a potential constant on each level. -/
theorem level_energy_le (S : E → L → ℝ) (c : E → ℝ) (d b : L → ℝ)
    (hs : ∀ e l, 0 ≤ S e l) (hc : ∀ e, 0 ≤ c e) (hd : ∀ l, 0 < d l) :
    levelEnergy S c b ≤ ∑ l, flux S c d l * (b l ^ 2 / d l) := by
  calc
    _ ≤ ∑ e, c e * (span S d e * ∑ l, S e l * (b l ^ 2 / d l)) := by
      exact sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_left (segment_bound (S e) d b (hs e) hd) (hc e)
    _ = _ := by
      simp only [flux, mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => sum_congr rfl fun e _ => ?_
      ring

/-- The restriction of the usual electrical dual principle to
level-constant potentials. The signed amount going across each level cut
is given by I, with sign corresponding to the level increment. -/
def DualBound (S : E → L → ℝ) (c : E → ℝ) (I : L → ℝ) (R : ℝ) : Prop :=
  ∀ b : L → ℝ, 2 * (∑ l, I l * b l) - levelEnergy S c b ≤ R

/-- The path lower bound, valid for arbitrary zero-sum demands after
restricting the dual inequality to level-constant tests. -/
theorem path_lower (S : E → L → ℝ) (c : E → ℝ) (d I : L → ℝ) (R : ℝ)
    (hs : ∀ e l, 0 ≤ S e l) (hc : ∀ e, 0 ≤ c e) (hd : ∀ l, 0 < d l)
    (hq : ∀ l, 0 < flux S c d l) (hdual : DualBound S c I R) :
    (∑ l, d l * I l ^ 2 / flux S c d l) ≤ R := by
  let b := fun l => I l * d l / flux S c d l
  calc
    _ = 2 * (∑ l, I l * b l) - ∑ l, flux S c d l * (b l ^ 2 / d l) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun l _ => ?_
      have hp := hq l
      have hw := hd l
      dsimp [b]
      field_simp
      ring
    _ ≤ 2 * (∑ l, I l * b l) - levelEnergy S c b :=
      sub_le_sub_left (level_energy_le S c d b hs hc hd) _
    _ ≤ R := hdual b

/-- For pair demands this is the total weight separated by a cut. -/
def cutMass (w : P → ℝ) (I : P → L → ℝ) (l : L) : ℝ :=
  ∑ p, w p * I p l ^ 2

/-- Sum the path comparison over all weighted terminal pairs. -/
theorem weighted_path (S : E → L → ℝ) (c : E → ℝ) (d : L → ℝ)
    (w R : P → ℝ) (I : P → L → ℝ)
    (hs : ∀ e l, 0 ≤ S e l) (hc : ∀ e, 0 ≤ c e) (hd : ∀ l, 0 < d l)
    (hq : ∀ l, 0 < flux S c d l) (hw : ∀ p, 0 ≤ w p)
    (hdual : ∀ p, DualBound S c (I p) (R p)) :
    (∑ l, d l * (cutMass w I l / flux S c d l)) ≤ ∑ p, w p * R p := by
  calc
    _ = ∑ p, w p * ∑ l, d l * I p l ^ 2 / flux S c d l := by
      simp only [cutMass, sum_div, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => sum_congr rfl fun l _ => ?_
      ring
    _ ≤ _ := sum_le_sum fun p _ =>
      mul_le_mul_of_nonneg_left
        (path_lower S c d (I p) (R p) hs hc hd hq (hdual p)) (hw p)

/-- Loss detected by the old terminal network. -/
def defect (S : E → L → ℝ) (c : E → ℝ) (d : L → ℝ) : ℝ :=
  ∑ e, c e * span S d e * (1 - span S d e)

/-- Discrete coarea identity, including edges crossing multiple gaps. -/
lemma sum_capacity_gap (S : E → L → ℝ) (c : E → ℝ) (d : L → ℝ) :
    (∑ l, d l * (capacity S c l - flux S c d l)) = defect S c d := by
  simp only [capacity, flux, ← sum_sub_distrib, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  calc
    _ = c e * (1 - span S d e) * ∑ l, S e l * d l := by
      rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      ring
    _ = _ := by change c e * (1 - span S d e) * span S d e = _; ring

/-- One cut contributes a nonnegative deficit; its size controls the
mismatch between its original conductance g and the common flux q. -/
lemma one_cut (m q g b B : ℝ) (hm : 0 ≤ m) (hq : 0 < q)
    (hg : q ≤ g) (hb : m * g ≤ b) (hB : b ≤ B) :
    m ^ 2 * (g - q) ≤ B * (b / q - m) := by
  have hmq : m * q ≤ b := (mul_le_mul_of_nonneg_left hg hm).trans hb
  have h₀ : 0 ≤ m * (g - q) / q :=
    div_nonneg (mul_nonneg hm (sub_nonneg.mpr hg)) hq.le
  have h₁ : m * (g - q) / q ≤ b / q - m := by
    calc
      _ ≤ (b - m * q) / q := div_le_div_of_nonneg_right (by linarith) hq.le
      _ = _ := by field_simp
  calc
    _ = m * q * (m * (g - q) / q) := by field_simp
    _ ≤ B * (m * (g - q) / q) :=
      mul_le_mul_of_nonneg_right (hmq.trans hB) h₀
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁
      ((mul_nonneg hm hq.le).trans (hmq.trans hB))

variable {E₀ : Type*} [Fintype E₀]

/-- The central cut-defect estimate. S and c describe the augmented
terminal network; S₀ and c₀ describe the original one. The equal-flux
assumption is the consequence of using a zero-drop harmonic extension.
The hypotheses on m and B say, respectively, that m is a lower bound
on the mass-to-conductance cut ratios and B bounds every cut mass. -/
theorem cut_defect
    (S : E → L → ℝ) (c : E → ℝ) (S₀ : E₀ → L → ℝ) (c₀ : E₀ → ℝ)
    (d : L → ℝ) (w R : P → ℝ) (I : P → L → ℝ) (m B : ℝ)
    (hs : ∀ e l, 0 ≤ S e l) (hc : ∀ e, 0 ≤ c e)
    (hs₀ : ∀ e l, 0 ≤ S₀ e l) (hc₀ : ∀ e, 0 ≤ c₀ e)
    (hd : ∀ l, 0 < d l) (hn : ∑ l, d l = 1)
    (hspan : ∀ e, span S₀ d e ≤ 1)
    (hflux : ∀ l, flux S c d l = flux S₀ c₀ d l) (hq : ∀ l, 0 < flux S c d l)
    (hw : ∀ p, 0 ≤ w p) (hdual : ∀ p, DualBound S c (I p) (R p))
    (hm : 0 ≤ m) (hB : 0 ≤ B)
    (hmin : ∀ l, m * capacity S₀ c₀ l ≤ cutMass w I l)
    (hmax : ∀ l, cutMass w I l ≤ B) :
    m ^ 2 * defect S₀ c₀ d ≤ B * ((∑ p, w p * R p) - m) := by
  have hgap (l : L) : flux S c d l ≤ capacity S₀ c₀ l := by
    rw [hflux]
    refine sum_le_sum fun e _ => ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (hc₀ e) (hspan e)) (hs₀ e l)
  calc
    _ = ∑ l, d l * (m ^ 2 * (capacity S₀ c₀ l - flux S c d l)) := by
      rw [← sum_capacity_gap, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [hflux]
      ring
    _ ≤ ∑ l, d l * (B * (cutMass w I l / flux S c d l - m)) := by
      exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
        (one_cut _ _ _ _ _ hm (hq l) (hgap l) (hmin l) (hmax l)) (hd l).le
    _ = B * ((∑ l, d l * (cutMass w I l / flux S c d l)) - m) := by
      calc
        _ = B * ((∑ l, d l * (cutMass w I l / flux S c d l)) - (∑ l, d l) * m) := by
          rw [sum_mul, ← sum_sub_distrib, mul_sum]
          refine sum_congr rfl fun l _ => ?_
          ring
        _ = _ := by rw [hn, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sub_le_sub (weighted_path S c d w R I hs hc hd hq hw hdual) le_rfl) hB

/-- Distance of a level to the nearer end of the reference interval. -/
def fold (x : ℝ) : ℝ := min x (1 - x)

lemma folded_drop (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    (fold y - fold x) ^ 2 ≤ (y - x) * (1 - (y - x)) := by
  have h : |fold y - fold x| ≤ y - x ∧ |fold y - fold x| ≤ 1 - (y - x) := by
    unfold fold
    rcases le_total x (1 - x) with h₁|h₁ <;>
      rcases le_total y (1 - y) with h₂|h₂
    · rw [min_eq_left h₁, min_eq_left h₂]
      constructor <;> apply abs_le.mpr <;> constructor <;> linarith
    · rw [min_eq_left h₁, min_eq_right h₂]
      constructor <;> apply abs_le.mpr <;> constructor <;> linarith
    · rw [min_eq_right h₁, min_eq_left h₂]
      constructor <;> apply abs_le.mpr <;> constructor <;> linarith
    · rw [min_eq_right h₁, min_eq_right h₂]
      constructor <;> apply abs_le.mpr <;> constructor <;> linarith
  simpa only [← sq, sq_abs] using
    mul_le_mul h.1 h.2 (abs_nonneg _) (sub_nonneg.mpr hxy)

/-- Old energy of the test that folds the potential toward its endpoints.
Each edge has its lower and upper endpoint potentials recorded separately. -/
def foldedEnergy (c lo hi : E₀ → ℝ) : ℝ :=
  ∑ e, c e * (fold (hi e) - fold (lo e)) ^ 2

lemma folded_le_defect (S₀ : E₀ → L → ℝ) (c₀ lo hi : E₀ → ℝ) (d : L → ℝ)
    (hc₀ : ∀ e, 0 ≤ c₀ e)
    (hlo : ∀ e, 0 ≤ lo e) (hord : ∀ e, lo e ≤ hi e) (hhi : ∀ e, hi e ≤ 1)
    (hvolt : ∀ e, span S₀ d e = hi e - lo e) :
    foldedEnergy c₀ lo hi ≤ defect S₀ c₀ d := by
  refine sum_le_sum fun e _ => ?_
  rw [hvolt, mul_assoc]
  exact mul_le_mul_of_nonneg_left (folded_drop _ _ (hlo e) (hord e) (hhi e)) (hc₀ e)

/-- Stability of near-minimizing cuts, in squared form. The last two
hypotheses are the variational resistance inequality for the folded test
and the near-optimality bound, respectively. The conclusion controls
the largest folded level β in terms of the common error budget ε. -/
theorem cut_stability
    (S : E → L → ℝ) (c : E → ℝ) (S₀ : E₀ → L → ℝ) (c₀ lo hi : E₀ → ℝ)
    (d : L → ℝ) (w R : P → ℝ) (I : P → L → ℝ) (m B D β ε : ℝ)
    (hs : ∀ e l, 0 ≤ S e l) (hc : ∀ e, 0 ≤ c e)
    (hs₀ : ∀ e l, 0 ≤ S₀ e l) (hc₀ : ∀ e, 0 ≤ c₀ e)
    (hd : ∀ l, 0 < d l) (hn : ∑ l, d l = 1)
    (hlo : ∀ e, 0 ≤ lo e) (hord : ∀ e, lo e ≤ hi e) (hhi : ∀ e, hi e ≤ 1)
    (hvolt : ∀ e, span S₀ d e = hi e - lo e)
    (hflux : ∀ l, flux S c d l = flux S₀ c₀ d l) (hq : ∀ l, 0 < flux S c d l)
    (hw : ∀ p, 0 ≤ w p) (hdual : ∀ p, DualBound S c (I p) (R p))
    (hm : 0 ≤ m) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hmin : ∀ l, m * capacity S₀ c₀ l ≤ cutMass w I l)
    (hmax : ∀ l, cutMass w I l ≤ B)
    (hdiam : β ^ 2 ≤ D * foldedEnergy c₀ lo hi)
    (hnear : (∑ p, w p * R p) ≤ m + ε) :
    (m * β) ^ 2 ≤ D * B * ε := by
  have hspan (e : E₀) : span S₀ d e ≤ 1 := by
    rw [hvolt]
    exact (sub_le_self _ (hlo e)).trans (hhi e)
  have hdef := cut_defect S c S₀ c₀ d w R I m B hs hc hs₀ hc₀ hd hn
    hspan hflux hq hw hdual hm hB hmin hmax
  have hfold := folded_le_defect S₀ c₀ lo hi d hc₀ hlo hord hhi hvolt
  calc
    _ = m ^ 2 * β ^ 2 := mul_pow _ _ _
    _ ≤ m ^ 2 * (D * defect S₀ c₀ d) := mul_le_mul_of_nonneg_left
      (hdiam.trans (mul_le_mul_of_nonneg_left hfold hD)) (sq_nonneg _)
    _ = D * (m ^ 2 * defect S₀ c₀ d) := by ring
    _ ≤ D * (B * ((∑ p, w p * R p) - m)) := mul_le_mul_of_nonneg_left hdef hD
    _ ≤ D * (B * ε) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith) hB) hD
    _ = _ := by ring

#print axioms Kirchhoff.level_energy_le
#print axioms Kirchhoff.path_lower
#print axioms Kirchhoff.weighted_path
#print axioms Kirchhoff.cut_defect
#print axioms Kirchhoff.cut_stability

end
end Kirchhoff

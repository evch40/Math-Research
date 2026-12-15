import Std

/-!
# Resource accounting for multichannel conflict-avoiding codes

This file verifies the finite counting step of the capacity bound, **conditional**
on the within-word difference inequalities and the short-order charge.
The input lists may encode (channel,residue) or (channel pair,residue) by
any injective natural-number labels. The constraints below are inequalities
on the actual lengths of these lists. This file does not formalize Kneser's
theorem, the construction of the charge, or the asymptotic matching argument.
-/

namespace MultichannelCapacity

/-- A finite list of distinct labels cannot use more than its ambient pool. -/
theorem labelBound (used pool : List Nat)
    (h : used.Nodup) (hs : used ⊆ pool) : used.length ≤ pool.length := by
  induction used generalizing pool with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp h
    have hxp : x ∈ pool := hs (by simp)
    have sub : xs ⊆ pool.erase x := by
      intro y hy
      have ne : y ≠ x := by
        intro e
        apply hx
        exact e ▸ hy
      exact (List.mem_erase_of_ne ne).mpr (hs (by simp [hy]))
    have bound := ih (pool.erase x) hxs sub
    rw [List.length_erase_of_mem hxp] at bound
    have hp : 0 < pool.length := by
      cases pool <;> simp_all
    simp only [List.length_cons]
    omega

/-- Only active rows are listed. For each unordered off-diagonal pair
the resource list will be read in the order in which the rows occur. -/
structure Word where
  rows : List Nat
  size : Nat → Nat
  labels : Nat → Nat → List Nat

namespace Word

def weight (A : Word) (r : List Nat) : Int :=
  (r.map (fun i => (A.size i : Int))).sum

def diagonal (A : Word) (r : List Nat) : List Nat :=
  r.flatMap (fun i => A.labels i i)

def toLater (A : Word) (i : Nat) (r : List Nat) : List Nat :=
  r.flatMap (A.labels i)

def crossing (A : Word) : List Nat → List Nat
  | [] => []
  | i :: r => A.toLater i r ++ A.crossing r

def diagOK (A : Word) (i : Nat) : Prop :=
  2 * ((A.size i : Int) - 1) ≤ ((A.labels i i).length : Int)

def pairOK (A : Word) (i j : Nat) : Prop :=
  (A.size i : Int) + A.size j - 1 ≤ ((A.labels i j).length : Int)

structure Regular (A : Word) (M w : Int) : Prop where
  distinct : A.rows.Nodup
  nonempty : 1 ≤ (A.rows.length : Int)
  range : (A.rows.length : Int) ≤ M
  total : A.weight A.rows = w
  diag : ∀ i ∈ A.rows, A.diagOK i
  pairs : ∀ i ∈ A.rows, ∀ j ∈ A.rows, i ≠ j → A.pairOK i j

theorem diagonalBound (A : Word) (r : List Nat)
    (h : ∀ i ∈ r, A.diagOK i) :
    2 * (A.weight r - r.length) ≤ ((A.diagonal r).length : Int) := by
  induction r with
  | nil => simp [weight, diagonal]
  | cons i r ih =>
    have hi := h i (by simp)
    unfold diagOK at hi
    have hr := ih (fun j hj => h j (by simp [hj]))
    simp only [weight, diagonal, List.map_cons, List.sum_cons, List.flatMap_cons,
      List.length_cons, List.length_append, Int.natCast_add] at hr ⊢
    omega

theorem toLaterBound (A : Word) (i : Nat) (r : List Nat)
    (h : ∀ j ∈ r, A.pairOK i j) :
    (r.length : Int) * ((A.size i : Int) - 1) + A.weight r ≤
      ((A.toLater i r).length : Int) := by
  induction r with
  | nil => simp [weight, toLater]
  | cons j r ih =>
    have hj := h j (by simp)
    unfold pairOK at hj
    have hr := ih (fun k hk => h k (by simp [hk]))
    simp only [weight, toLater, List.map_cons, List.sum_cons, List.flatMap_cons,
      List.length_cons, List.length_append, Int.natCast_add, Int.natCast_one,
      Int.add_mul, Int.one_mul] at hr ⊢
    omega

theorem crossingBound (A : Word) (r : List Nat)
    (nd : r.Nodup) (h : ∀ i ∈ r, ∀ j ∈ r, i ≠ j → A.pairOK i j) :
    ((r.length : Int) - 1) * (2 * A.weight r - r.length) ≤
      2 * ((A.crossing r).length : Int) := by
  induction r with
  | nil => simp [weight, crossing]
  | cons i r ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    have ha := A.toLaterBound i r (by
      intro j hj
      apply h i (by simp) j (by simp [hj])
      intro eq
      exact hn (eq.symm ▸ hj))
    have hb := ih ht (by
      intro j hj k hk
      exact h j (by simp [hj]) k (by simp [hk]))
    have heq : (((i :: r).length : Int) - 1) *
        (2 * A.weight (i :: r) - (i :: r).length) =
        2 * ((r.length : Int) * ((A.size i : Int) - 1) + A.weight r)
          + ((r.length : Int) - 1) * (2 * A.weight r - r.length) := by
      simp only [weight, List.map_cons, List.sum_cons, List.length_cons,
        Int.natCast_add, Int.natCast_one]
      grind
    rw [heq, crossing, List.length_append, Int.natCast_add]
    omega

def gap (A : Word) (M : Int) : Int :=
  ((A.rows.length : Int) - 1) * (M - A.rows.length)

def diagUsed (A : Word) := A.diagonal A.rows
def crossUsed (A : Word) := A.crossing A.rows

theorem gapNonneg (A : Word) {M w : Int} (h : A.Regular M w) :
    0 ≤ A.gap M := by
  have lo := h.nonempty
  have hi := h.range
  exact Int.mul_nonneg (by omega) (by omega)

/-- Counting all diagonal labels and one orientation per unordered pair
gives the paper's cost inequality multiplied by 2(2w-M). -/
theorem localCost (A : Word) {M w : Int} (hw : M ≤ w) (h : A.Regular M w) :
    2 * (2*w-M) * (w-1) + 2 * A.gap M ≤
    (2*w-M) * (A.diagUsed.length : Int) + 4 * (A.crossUsed.length : Int) := by
  have lo := h.nonempty
  have hi := h.range
  have hd := A.diagonalBound A.rows h.diag
  have ho := A.crossingBound A.rows h.distinct h.pairs
  rw [h.total] at hd ho
  have hdx := Int.mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*w-M by omega)
  have heq :
      2 * (2*w-M) * (w-1) + 2 * A.gap M =
        (2*w-M) * (2 * (w - A.rows.length)) +
          2 * (((A.rows.length : Int) - 1) * (2 * w - A.rows.length)) := by
    unfold gap
    grind
  rw [heq]
  unfold diagUsed crossUsed
  omega

end Word

def gaps (M : Int) (C : List Word) : Int :=
  (C.map (fun A => A.gap M)).sum

theorem gapsNonneg {C : List Word} {M w : Int}
    (h : ∀ A ∈ C, A.Regular M w) : 0 ≤ gaps M C := by
  induction C with
  | nil => simp [gaps]
  | cons A C ih =>
    have ha := A.gapNonneg (h A (by simp))
    have hb := ih (fun B hB => h B (by simp [hB]))
    simp only [gaps, List.map_cons, List.sum_cons] at hb ⊢
    omega


def intermediate (M : Int) (A : Word) : Bool :=
  decide (1 < (A.rows.length : Int) ∧ (A.rows.length : Int) < M)

theorem intermediateBound {C : List Word} {M w : Int}
    (h : ∀ A ∈ C, A.Regular M w) :
    (C.countP (intermediate M) : Int) ≤ gaps M C := by
  induction C with
  | nil => simp [gaps]
  | cons A C ih =>
    have ha := A.gapNonneg (h A (by simp))
    have hb := ih (fun B hB => h B (by simp [hB]))
    simp only [gaps, List.map_cons, List.sum_cons, List.countP_cons] at hb ⊢
    by_cases ht : intermediate M A = true
    · have ht' := ht
      simp only [intermediate, decide_eq_true_eq] at ht'
      have hg : 1 ≤ A.gap M := by
        have hu := Int.mul_le_mul_of_nonneg_left
          (show 1 ≤ M - (A.rows.length : Int) by omega)
          (show 0 ≤ (A.rows.length : Int) - 1 by omega)
        rw [Int.mul_one] at hu
        unfold Word.gap
        omega
      rw [ite_eq_left ht]
      omega
    · rw [ite_eq_right ht]
      omega

theorem totalCost (C : List Word) {M w : Int} (hw : M ≤ w)
    (h : ∀ A ∈ C, A.Regular M w) :
    2 * (2*w-M) * (w-1) * (C.length : Int) + 2 * gaps M C ≤
    (2*w-M) * ((C.flatMap Word.diagUsed).length : Int) +
      4 * ((C.flatMap Word.crossUsed).length : Int) := by
  induction C with
  | nil => simp [gaps]
  | cons A C ih =>
    have ha := A.localCost hw (h A (by simp))
    have hb := ih (fun B hB => h B (by simp [hB]))
    simp only [gaps, List.map_cons, List.sum_cons, List.flatMap_cons,
      List.length_cons, List.length_append, Int.natCast_add, Int.natCast_one,
      Int.mul_add, Int.mul_one] at hb ⊢
    omega

/-- A code split into a regular sublist and discarded exceptional words.
Each discarded word supplies a different small-order tag. The 'pool'
lists are ambient resources, not counts assumed for the used lists. -/
structure Certificate (M L w E : Int) where
  regular : List Word
  discarded : List Word
  charge : Word → Nat
  diagPool : List Nat
  crossPool : List Nat
  smallPool : List Nat
  localHyp : ∀ A ∈ regular, A.Regular M w
  diagDisjoint : (regular.flatMap Word.diagUsed).Nodup
  crossDisjoint : (regular.flatMap Word.crossUsed).Nodup
  chargeDistinct : (discarded.map charge).Nodup
  diagSub : regular.flatMap Word.diagUsed ⊆ diagPool
  crossSub : regular.flatMap Word.crossUsed ⊆ crossPool
  chargeSub : discarded.map charge ⊆ smallPool
  diagCap : (diagPool.length : Int) ≤ M * (L-1)
  crossCap : 2 * (crossPool.length : Int) ≤ M * (M-1) * L
  smallCap : (smallPool.length : Int) ≤ M * E

namespace Certificate

def count {M L w E : Int} (c : Certificate M L w E) : Int :=
  (c.regular.length : Int) + c.discarded.length

/-- The finite upper bound with its nonnegative row-count slack.
For the paper take E = sum_{a=2}^{2w} φ(a). -/
theorem withSlack {M L w E : Int} (c : Certificate M L w E)
    (hm : 2 ≤ M) (hw : M ≤ w) :
    2 * (2*w-M) * (w-1) * (c.count - M*E) + 2 * gaps M c.regular ≤
      (2*w-M)*M*(L-1) + 2*M*(M-1)*L := by
  have hD : 0 ≤ 2*w-M := by omega
  have hfactor : 0 ≤ 2 * (2*w-M) * (w-1) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) hD) (by omega)
  have hd := Int.ofNat_le.mpr (labelBound _ _ c.diagDisjoint c.diagSub)
  have ho := Int.ofNat_le.mpr (labelBound _ _ c.crossDisjoint c.crossSub)
  have he := Int.ofNat_le.mpr (labelBound _ _ c.chargeDistinct c.chargeSub)
  rw [List.length_map] at he
  have hd' := Int.mul_le_mul_of_nonneg_left (Int.le_trans hd c.diagCap) hD
  have ho' := c.crossCap
  have he' := c.smallCap
  have hreg := totalCost c.regular hw c.localHyp
  have hc : c.count - M*E ≤ (c.regular.length : Int) := by
    unfold count
    omega
  have ha := Int.mul_le_mul_of_nonneg_left hc hfactor
  have id : (2*w-M)*M*(L-1) + 2*M*(M-1)*L =
      (2*w-M)*(M*(L-1)) + 2*(M*(M-1)*L) := by grind
  rw [id]
  omega

/-- The displayed capacity bound, with denominators cleared. -/
theorem finiteUpper {M L w E : Int} (c : Certificate M L w E)
    (hm : 2 ≤ M) (hw : M ≤ w) :
    2 * (2*w-M) * (w-1) * (c.count - M*E) ≤
      (2*w-M)*M*(L-1) + 2*M*(M-1)*L := by
  have h := c.withSlack hm hw
  have hgap := gapsNonneg c.localHyp
  omega


/-- Quantitative stability: every word using strictly between one and M
rows incurs an additional two units in the cleared-denominator bound. -/
theorem withIntermediate {M L w E : Int} (c : Certificate M L w E)
    (hm : 2 ≤ M) (hw : M ≤ w) :
    2 * (2*w-M) * (w-1) * (c.count - M*E) +
      2 * (c.regular.countP (intermediate M) : Int) ≤
      (2*w-M)*M*(L-1) + 2*M*(M-1)*L := by
  have h := c.withSlack hm hw
  have hi := intermediateBound c.localHyp
  omega

end Certificate
end MultichannelCapacity

#print axioms MultichannelCapacity.Certificate.withSlack
#print axioms MultichannelCapacity.Certificate.finiteUpper

#print axioms MultichannelCapacity.Certificate.withIntermediate


import Std

/-!
# A modulus-48 certificate for two channels of weight five

For a period L = 48t, reduce the directed diagonal differences of a
regular word modulo 48, retaining multiplicities across both rows.
The off-diagonal term counts just one orientation (1,2).  The local
alternatives below are the finite input from the paper's sumset and
progression arguments after short-order exceptions are removed.

The certificate proves 174 K₀ ≤ 2609 t, strictly below the value
K₀ = 15 t corresponding to the general coefficient 5/16.
-/

namespace MultichannelCapacity.Mod48

abbrev R := Fin 48

/-- Twice the sign-pair charge is obtained by charging each direction. -/
def price (d : R) : Int := 174 + match Nat.gcd d.val 48 with
  | 1 => -17
  | 2 => 28
  | 3 => -3
  | 4 => -8
  | 6 => 0
  | 8 => 10
  | 12 => 6
  | 16 => -2
  | 24 => -6
  | _ => 6

def cost (r : List R) : Int := (r.map price).sum

theorem cost_append (r s : List R) : cost (r ++ s) = cost r + cost s := by
  simp [cost, List.sum_append]

theorem cost_perm {r s : List R} (h : r.Perm s) : cost r = cost s := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    simp only [cost, List.map_cons, List.sum_cons] at ih ⊢
    omega
  | swap x y l =>
    simp only [cost, List.map_cons, List.sum_cons]
    omega
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem price_min : ∀ d : R, 157 ≤ price d := by decide

theorem cost_min (r : List R) : 157 * (r.length : Int) ≤ cost r := by
  induction r with
  | nil => simp [cost]
  | cons d ds ih =>
    have hp := price_min d
    simp only [cost, List.map_cons, List.sum_cons, List.length_cons,
      Int.natCast_add, Int.natCast_one] at ih ⊢
    omega

def pure (d : R) : List R := [d,-d,2*d,-(2*d),3*d,-(3*d),4*d,-(4*d)]
def unbalanced (d : R) : List R := [d,-d,2*d,-(2*d),3*d,-(3*d)]
def split (d : R) : List R := [d,-d,2*d,-(2*d),d,-d]

theorem pure_bound : ∀ d : R, 1392 ≤ cost (pure d) := by decide
theorem unbalanced_bound : ∀ d : R, 1392 ≤ cost (unbalanced d) + 90*4 := by decide
theorem split_bound : ∀ d : R, 1392 ≤ cost (split d) + 90*4 := by decide

structure Word where
  diag : List R
  cross : Nat

/-- The first two alternatives describe the equality cases.  The last
three handle a pure row with excess, mixed diagonal excess, or mixed
off-diagonal excess. -/
def Regular (A : Word) : Prop :=
  (∃ d, A.diag.Perm (pure d)) ∨
  (4 ≤ A.cross ∧ ∃ d, A.diag.Perm (unbalanced d) ∨ A.diag.Perm (split d)) ∨
  10 ≤ A.diag.length ∨
  (8 ≤ A.diag.length ∧ 4 ≤ A.cross) ∨
  (6 ≤ A.diag.length ∧ 5 ≤ A.cross)

theorem local_bound (A : Word) (h : Regular A) :
    1392 ≤ cost A.diag + 90 * (A.cross : Int) := by
  have hd := cost_min A.diag
  rcases h with ⟨d,hp⟩ | ⟨hc,d,hu | hs⟩ | he | ⟨he,hc⟩ | ⟨he,hc⟩
  · rw [cost_perm hp]
    have := pure_bound d
    omega
  · rw [cost_perm hu]
    have := unbalanced_bound d
    omega
  · rw [cost_perm hs]
    have := split_bound d
    omega
  all_goals omega

theorem total_bound (C : List Word) (h : ∀ A ∈ C, Regular A) :
    1392 * (C.length : Int) ≤ cost (C.flatMap Word.diag) +
      90 * ((C.map Word.cross).sum : Int) := by
  induction C with
  | nil => simp [cost]
  | cons A C ih =>
    have ha := local_bound A (h A (by simp))
    have hb := ih (fun B hB => h B (by simp [hB]))
    simp only [List.flatMap_cons, cost_append, List.map_cons, List.sum_cons,
      List.length_cons, Int.natCast_add, Int.natCast_one]
    omega

/-- Two rows of labels for each block of 48 consecutive residues. -/
def pool : Nat → List R
  | 0 => []
  | n+1 => List.finRange 48 ++ List.finRange 48 ++ pool n

theorem block_cost : cost (List.finRange 48) = 8276 := by decide

theorem pool_cost (t : Nat) : cost (pool t) = 16552 * (t : Int) := by
  induction t with
  | zero => simp [pool, cost]
  | succ t ih =>
    rw [pool, cost_append, cost_append, block_cost, ih]
    omega

/-- A resource packing leaves all missing residues (including diagonal
zeros) in 'unused'. No score assumptions appear in these hypotheses. -/
theorem finite_gap (t : Nat) (C : List Word) (unused : List R)
    (h : ∀ A ∈ C, Regular A)
    (hd : (C.flatMap Word.diag ++ unused).Perm (pool t))
    (hc : (C.map Word.cross).sum ≤ 48 * t) :
    174 * C.length ≤ 2609 * t := by
  have h₁ := total_bound C h
  have h₂ := cost_perm hd
  rw [cost_append, pool_cost] at h₂
  have h₃ := cost_min unused
  omega

end MultichannelCapacity.Mod48

#print axioms MultichannelCapacity.Mod48.finite_gap


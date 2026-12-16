import Amplify
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Card

/-!
# A real lower bound on the nonlogarithmic Sperner capacity

We use the transitive-clique definition: the capacity is the supremum
of those nonnegative bases c for which some positive block length d
admits an ordered code containing at least c^d words.
-/

namespace DirectedNine

private def words : Nat → List Word
  | 0 => [[]]
  | n+1 => prod ((List.range 9).map (fun a => [a])) (words n)

private theorem words_length (n : Nat) : (words n).length = 9 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [words, prod_length, List.length_map, List.length_range, ih,
      Nat.pow_succ, Nat.mul_comm]

private theorem words_cover (n : Nat) (x : Word) (hx : Valid n x) : x ∈ words n := by
  induction n generalizing x with
  | zero =>
    have e : x = [] := List.eq_nil_of_length_eq_zero hx.1
    simp [words, e]
  | succ n ih =>
    cases x with
    | nil => simp [Valid] at hx
    | cons a as =>
      have ha : a < 9 := hx.2 a (by simp)
      have h : Valid n as := by
        refine ⟨by simpa using hx.1, ?_⟩
        exact fun u hu => hx.2 u (by simp [hu])
      rw [words, prod, List.mem_flatMap]
      exact ⟨[a], List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩,
        List.mem_map.mpr ⟨as, ih as h, rfl⟩⟩

private theorem no_loop (w : Word) : hit w w = false := by
  induction w with
  | nil => rfl
  | cons a as ih =>
    have h : edge a a = false := by simp [edge]; omega
    simp [hit, ih, h]

theorem alphabet_bound {d : Nat} {L : List Word} (h : Code d L) :
    L.length ≤ 9 ^ d := by
  have hd : L.Nodup := h.2.imp (by
    intro x y hxy e
    subst y
    simp [Hits, no_loop] at hxy)
  have hs : L ⊆ words d := fun x hx => words_cover d x (h.1 x hx)
  rw [← words_length]
  exact (hd.subperm hs).length_le

def bases : Set ℝ :=
  {c | 0 ≤ c ∧ ∃ d : Nat, 0 < d ∧ ∃ L : List Word, Code d L ∧ c ^ d ≤ L.length}

noncomputable def capacity : ℝ := sSup bases

theorem bases_bounded : BddAbove bases := by
  refine ⟨9, ?_⟩
  rintro c ⟨hc, d, hd, L, hL, hl⟩
  have h : (L.length : ℝ) ≤ (9 : ℝ) ^ d := by exact_mod_cast alphabet_bound hL
  exact le_of_not_gt fun he => (not_lt_of_ge (hl.trans h)) (pow_lt_pow_left₀ he (by norm_num) hd.ne')

theorem capacity_lower : (2000008719060959 : ℝ) / 1000000000000000 ≤ capacity := by
  unfold capacity
  apply le_csSup bases_bounded
  obtain ⟨L, h, hl⟩ := witness14
  exact ⟨by norm_num, 14, by decide, L, h, by rw [hl]; norm_num⟩

theorem capacity_gt_two : 2 < capacity :=
  lt_of_lt_of_le (by norm_num) capacity_lower

#print axioms alphabet_bound
#print axioms capacity_lower
#print axioms capacity_gt_two

end DirectedNine

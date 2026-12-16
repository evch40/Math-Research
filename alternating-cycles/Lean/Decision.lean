import Digraph
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-!
# A threshold test for the real-valued capacity

For any finite loopless digraph, the supremum of the d-th roots
of ordered code sizes exceeds two exactly when a component of
the common-source graph contains the endpoints of an arc.
-/

namespace DirectedThreshold

variable {V : Type*} {R : V → V → Prop}

private noncomputable def words (V : Type*) [Fintype V] : ℕ → List (List V)
  | 0 => [[]]
  | n+1 => (Finset.univ : Finset V).toList.flatMap fun a => (words V n).map (a :: ·)

private theorem words_length (V : Type*) [Fintype V] (n : ℕ) :
    (words V n).length = (Fintype.card V)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [words, List.length_flatMap]
    simp [ih, List.map_const', List.sum_replicate, Nat.pow_succ, Nat.mul_comm]

private theorem words_cover [Fintype V] (w : List V) : w ∈ words V w.length := by
  induction w with
  | nil => simp [words]
  | cons a w ih =>
    rw [List.length_cons, words, List.mem_flatMap]
    exact ⟨a, by simp, List.mem_map.mpr ⟨w, ih, rfl⟩⟩

private theorem no_loop (hl : ∀ u, ¬ R u u) (w : List V) : ¬ Hit R w w := by
  induction w with
  | nil => simp [Hit]
  | cons a w ih => simp [Hit, hl, ih]

theorem alphabet_bound [Fintype V] (hl : ∀ u, ¬ R u u) {d : ℕ}
    {P : List (List V)} (h : Ordered R d P) : P.length ≤ (Fintype.card V)^d := by
  have hd : P.Nodup := h.2.imp fun {x y} hxy e => by
    subst y
    exact no_loop hl _ hxy
  have hs : P ⊆ words V d := by
    intro w hw
    rw [← h.1 w hw]
    exact words_cover w
  rw [← words_length]
  exact (hd.subperm hs).length_le

def rates (R : V → V → Prop) : Set ℝ :=
  {x | ∃ (d : ℕ) (_ : 0 < d) (P : List (List V)), Ordered R d P ∧
    x = (P.length : ℝ) ^ (d : ℝ)⁻¹}

noncomputable def capacity (R : V → V → Prop) : ℝ := sSup (rates R)

private theorem root_le {n d k : ℕ} (hd : 0 < d) (h : n ≤ k^d) :
    (n : ℝ) ^ (d : ℝ)⁻¹ ≤ (k : ℝ) := by
  have h' : (n : ℝ) ≤ (k : ℝ)^d := by exact_mod_cast h
  by_contra! hc
  have hh := pow_lt_pow_left₀ hc (by positivity) hd.ne'
  rw [Real.rpow_inv_natCast_pow (by positivity) hd.ne'] at hh
  exact h'.not_gt hh

theorem rates_bounded [Fintype V] (hl : ∀ u, ¬ R u u) : BddAbove (rates R) := by
  refine ⟨Fintype.card V, ?_⟩
  rintro x ⟨d,hd,P,hP,rfl⟩
  exact root_le hd (alphabet_bound hl hP)

theorem capacity_gt_two_iff_beats [Fintype V] (hl : ∀ u, ¬ R u u) :
    2 < capacity R ↔ BeatsBinary R := by
  constructor
  · intro h
    by_contra hn
    apply h.not_ge
    have h0 : (rates R).Nonempty :=
      ⟨_, 1, by decide, [], ⟨by simp, by simp⟩, rfl⟩
    apply csSup_le h0
    rintro x ⟨d,hd,P,hP,rfl⟩
    have hL : P.length ≤ 2^d := le_of_not_gt fun ht => hn ⟨d, hd, P, hP, ht⟩
    simpa using root_le hd hL
  · rintro ⟨d,hd,P,hP,hL⟩
    have hr : (P.length : ℝ) ^ (d : ℝ)⁻¹ ∈ rates R := ⟨d,hd,P,hP,rfl⟩
    refine lt_of_lt_of_le ?_ (le_csSup (rates_bounded hl) hr)
    apply lt_of_pow_lt_pow_left₀ d (by positivity)
    rw [Real.rpow_inv_natCast_pow (by positivity) hd.ne']
    exact_mod_cast hL

theorem capacity_gt_two_iff_obstruction [Fintype V] (hl : ∀ u, ¬ R u u) :
    2 < capacity R ↔ Obstruction R :=
  (capacity_gt_two_iff_beats hl).trans (beats_iff_obstruction hl)

theorem capacity_gt_two_iff_receives [Fintype V] (hl : ∀ u, ¬ R u u) :
    2 < capacity R ↔ Receives R :=
  (capacity_gt_two_iff_beats hl).trans (beats_iff_receives hl)

#print axioms capacity_gt_two_iff_beats
#print axioms capacity_gt_two_iff_obstruction
#print axioms capacity_gt_two_iff_receives

end DirectedThreshold


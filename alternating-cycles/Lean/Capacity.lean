import Substitute
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Positivity

/-!
# Real-valued Sperner capacity of the alternating odd cycles

The transitive-clique definition is the supremum over positive lengths d
and ordered codes P of the d-th root of the cardinality of P.
-/

namespace OddCycle

open Substitution

private def alphabet (m : Nat) : Nat → Rows
  | 0 => [[]]
  | n+1 => cart ((List.range (2*m+1)).map (fun a => [a])) (alphabet m n)

private theorem alphabet_length (m n : Nat) :
    (alphabet m n).length = (2*m+1) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [alphabet, ← mass_one, mass_cart, mass_one, mass_one, List.length_map,
      List.length_range, ih, Nat.pow_succ, Nat.mul_comm]

private theorem alphabet_cover (m n : Nat) (x : Word) (hx : x.length = n)
    (h : ∀ a ∈ x, a ≤ 2*m) : x ∈ alphabet m n := by
  induction n generalizing x with
  | zero =>
    have e : x = [] := List.eq_nil_of_length_eq_zero hx
    simp [alphabet, e]
  | succ n ih =>
    cases x with
    | nil => simp at hx
    | cons a v =>
      obtain ⟨ha, hv⟩ := List.forall_mem_cons.mp h
      rw [alphabet, cart, List.mem_flatMap]
      exact ⟨[a], List.mem_map.mpr ⟨a, List.mem_range.mpr (by omega), rfl⟩,
        List.mem_map.mpr ⟨v, ih v (by simpa using hx) hv, rfl⟩⟩

private theorem no_loop {m : Nat} (hm : 0 < m) (w : Word) : ¬ Hits m w w := by
  induction w with
  | nil => simp [Hits]
  | cons a w ih =>
    have h : ¬ Arc m a a := by unfold Arc; omega
    simp [Hits, h, ih]

theorem alphabet_bound {m d : Nat} (hm : 0 < m) {P : Rows} (h : Ordered m d P) :
    P.length ≤ (2*m+1)^d := by
  have hd : P.Nodup := h.2.imp (by
    intro x y hxy e
    subst y
    exact no_loop hm _ hxy)
  have hs : P ⊆ alphabet m d :=
    fun x hx => alphabet_cover m d x (h.1 _ hx).1 (h.1 _ hx).2
  rw [← alphabet_length]
  exact (hd.subperm hs).length_le

def rates (m : Nat) : Set ℝ :=
  {x | ∃ (d : Nat) (_ : 0 < d) (P : Rows), Ordered m d P ∧
    x = (P.length : ℝ) ^ (d : ℝ)⁻¹}

noncomputable def capacity (m : Nat) : ℝ := sSup (rates m)

theorem rates_bounded {m : Nat} (hm : 0 < m) : BddAbove (rates m) := by
  refine ⟨(2*m+1 : Nat), ?_⟩
  rintro x ⟨d,hd,P,hP,rfl⟩
  have h : (P.length : ℝ) ≤ ((2*m+1 : Nat) : ℝ)^d := by
    exact_mod_cast alphabet_bound hm hP
  by_contra! hc
  have hh := pow_lt_pow_left₀ hc (by positivity) hd.ne'
  rw [Real.rpow_inv_natCast_pow (by positivity) hd.ne'] at hh
  exact (not_lt_of_ge h) hh

theorem capacity_lower {m : Nat} (hm : 0 < m) :
    ((2:ℝ) ^ dim m + 1) ^ (dim m : ℝ)⁻¹ ≤ capacity m := by
  obtain ⟨P,hP,hL⟩ := all_odd m hm
  apply le_csSup (rates_bounded hm)
  exact ⟨dim m, dim_pos m, P, hP, by rw [hL]; push_cast; rfl⟩

theorem capacity_gt_two {m : Nat} (hm : 0 < m) : 2 < capacity m := by
  refine lt_of_lt_of_le ?_ (capacity_lower hm)
  apply lt_of_pow_lt_pow_left₀ (dim m) (by positivity)
  rw [Real.rpow_inv_natCast_pow (by positivity) (dim_pos m).ne']
  exact lt_add_one _

#print axioms alphabet_bound
#print axioms capacity_lower
#print axioms capacity_gt_two

end OddCycle


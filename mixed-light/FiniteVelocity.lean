import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Algebra of the finite velocity rule in "Finite-energy homodyne
ambiguities at every mixed rank". Complex phases z, w stand for
exp(πi/(2q)), exp(πi/q). The assumptions below are algebraic. -/

noncomputable section
open Finset
namespace FiniteVelocity


def node (L z w : ℂ) (i : ℕ) : ℂ :=
  (L/2) * ((z * w^i) + (z * w^i)⁻¹)

/-- A root of unity kills a geometric sum, without any primality hypothesis. -/
theorem cancel_sum {r : ℂ} {n : ℕ} (hr : r^n = 1) (hn : r ≠ 1) :
    ∑ i ∈ range n, r^i = 0 := by
  have hh : r * (∑ i ∈ range n, r^i) = ∑ i ∈ range n, r^i := by
    rw [Finset.mul_sum]
    trans ∑ i ∈ range n, r^(i+1)
    · apply sum_congr rfl
      intro i _
      rw [pow_succ, mul_comm]
    · have h := Finset.sum_range_succ (fun i : ℕ => r^i) n
      rw [Finset.sum_range_succ', hr, pow_zero] at h
      exact add_right_cancel h
  have hz : (r-1) * (∑ i ∈ range n, r^i) = 0 := by rw [sub_mul, hh, one_mul, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)

def Primitive (w : ℂ) (n : ℕ) : Prop :=
  w^n = 1 ∧ ∀ i j : ℕ, i < n → j < n → w^i = w^j → i = j

theorem root_ne {n : ℕ} {w : ℂ} (hn : 0 < n) (hw : Primitive w n) : w ≠ 0 := by
  intro he
  have h := hw.1
  rw [he, zero_pow hn.ne'] at h
  exact zero_ne_one h

theorem mixed_powers {n a b : ℕ} {z w : ℂ}
    (hz : z ≠ 0) (hw : Primitive w n) (ha : a < n) (hb : b < n) :
    ∑ i ∈ range n, (z*w^i)^a * ((z*w^i)⁻¹)^b =
      if a = b then (n : ℂ) else 0 := by
  have hw0 := root_ne (Nat.zero_le a |>.trans_lt ha) hw
  by_cases e : a = b
  · rw [ite_eq_left e, e]
    have hh : ∀ i : ℕ, (z*w^i)^b * ((z*w^i)⁻¹)^b = 1 := by
      intro i
      rw [← mul_pow, mul_inv_cancel₀ (mul_ne_zero hz (pow_ne_zero i hw0)), one_pow]
    simp_rw [hh]
    simp
  rw [ite_eq_right e]
  let r := w^a * (w^b)⁻¹
  have hr : r^n = 1 := by
    dsimp [r]
    rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm a, Nat.mul_comm b,
      pow_mul, pow_mul, hw.1, one_pow, one_pow, inv_one, mul_one]
  have hne : r ≠ 1 := by
    intro h
    have g : w^a = w^b := (mul_inv_eq_one₀ (pow_ne_zero b hw0)).mp h
    exact e (hw.2 a b ha hb g)
  have split : ∀ i : ℕ, (z*w^i)^a * ((z*w^i)⁻¹)^b =
      (z^a * (z^b)⁻¹) * r^i := by
    intro i
    dsimp [r]
    rw [inv_pow, mul_pow, mul_pow, mul_pow, inv_pow, mul_inv_rev,
      ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm i a, Nat.mul_comm i b]
    ring
  simp_rw [split]
  rw [← Finset.mul_sum, cancel_sum hr hne, mul_zero]

/-- The second half of the orbit repeats the first in reverse order. -/
theorem double_nodes {q : ℕ} {z w : ℂ}
    (hw : Primitive w (2*q)) (hz : z^2 = w) (L : ℂ) (k : ℕ) :
    (∑ i ∈ range (2*q), (node L z w i)^k) =
      2 * (∑ i ∈ range q, (node L z w i)^k) := by
  have he : (∑ i ∈ range q, (node L z w (q+i))^k) =
      ∑ i ∈ range q, (node L z w i)^k := by
    trans ∑ i ∈ range q, (node L z w (q-1-i))^k
    · apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      have m : (z*w^(q+i)) * (z*w^(q-1-i)) = 1 := by
        calc
          _ = z^2 * (w^(q+i) * w^(q-1-i)) := by ring
          _ = 1 := by
            rw [hz, ← pow_add, ← pow_succ', show q+i+(q-1-i)+1 = 2*q by omega, hw.1]
      have im := inv_eq_of_mul_eq_one_left m
      unfold node
      rw [← im, inv_inv, add_comm (z*w^(q-1-i))⁻¹]
    · exact sum_range_reflect (fun i => (node L z w i)^k) q
  rw [two_mul q, sum_range_add, he, two_mul]


/-- Exact node moments through degree 2q-1, including vanishing of every
odd moment. The even expression is the constant Laurent coefficient. -/
theorem quadrature {q k : ℕ} {z w : ℂ} (L : ℂ)
    (hw : Primitive w (2*q)) (hz : z^2 = w) (hk : k < 2*q) :
    (∑ i ∈ range q, (node L z w i)^k) =
      (q : ℂ) * (L/2)^k * (if 2*(k/2) = k then (k.choose (k/2) : ℂ) else 0) := by
  have hw' := root_ne (Nat.zero_le k |>.trans_lt hk) hw
  have hz' : z ≠ 0 := by
    intro h
    apply hw'
    rw [← hz, h]
    norm_num
  have h0 : (∑ i ∈ range (2*q), (node L z w i)^k) =
      (L/2)^k * (∑ a ∈ range (k+1),
        (if a = k-a then ((2*q : ℕ) : ℂ) else 0) * (k.choose a : ℂ)) := by
    unfold node
    simp_rw [mul_pow (L/2), add_pow]
    rw [← Finset.mul_sum, sum_comm]
    congr 1
    apply sum_congr rfl
    intro a ha
    rw [mem_range] at ha
    rw [← Finset.sum_mul, mixed_powers hz' hw (by omega) (by omega)]
  rw [double_nodes hw hz, Finset.sum_eq_single (s := range (k+1)) (k/2)] at h0
  · push_cast at h0
    have eqv : k/2 = k-k/2 ↔ 2*(k/2) = k := by omega
    rw [if_congr eqv rfl rfl] at h0
    apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
    rw [h0]
    split <;> ring
  · intro b hb hne
    rw [ite_eq_right (show b ≠ k-b by omega), zero_mul]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

#print axioms cancel_sum
#print axioms mixed_powers
#print axioms double_nodes
#print axioms quadrature

end FiniteVelocity

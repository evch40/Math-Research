import CFBase
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Sphere sizes, excesses and the elementary bound from one centre. -/
open Finset
open scoped Classical
namespace CycleFill

def baseline (n : ℕ) := ∑ r ∈ Finset.range (n/2+1), (span n r + 1)

private theorem head_sum (n a : ℕ) (ha : a ≤ n/4+1) :
    (∑ r ∈ range a, (span n r + 1)) = a*a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, ih (by omega),show span n a=2*a by unfold span; omega]
    ring

private theorem last_sum (n a : ℕ) (ha : a ≤ n/2-n/4) :
    (∑ i ∈ range a, (span n (n/4+1+i) + 1)) =
       a*a + a*(n-2*(n/4+a)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, ih (by omega)]
    have e₁ : span n (n/4+1+a) = n-2*(n/4+a.succ) := by unfold span; omega
    have e₂ : n-2*(n/4+a) = n-2*(n/4+a.succ) + 2 := by omega
    rw [e₁,e₂]
    ring

theorem baseline_formula (n : ℕ) :
    baseline n = (n/4+1)*(n/4+1)+(n/2-n/4)*(n/2-n/4)+(n/2-n/4)*(n%2) := by
  unfold baseline
  rw [show n/2+1 = n/4+1 + (n/2-n/4) by omega, sum_range_add,
    head_sum n _ le_rfl, last_sum n _ le_rfl, show n-2*(n/4+(n/2-n/4)) = n%2 by omega,
    add_assoc]

theorem baseline_lb (n : ℕ) : n*n+4*n ≤ 8*baseline n := by
  rw [baseline_formula]
  set a := n/4
  rcases (show n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 by omega) with h|h|h|h
  · rw [show n/2-a=a by omega,show n%2=0 by omega,show n=4*a by omega]
    nlinarith
  · rw [show n/2-a=a by omega,show n%2=1 by omega,show n=4*a+1 by omega]
    nlinarith
  · rw [show n/2-a=a+1 by omega,show n%2=0 by omega,show n=4*a+2 by omega]
    nlinarith
  · rw [show n/2-a=a+1 by omega,show n%2=1 by omega,show n=4*a+3 by omega]
    nlinarith

variable {n : ℕ} [NeZero n] {V : Type*} [Fintype V] {G : Metric n V}

namespace Metric
noncomputable def sphere (G : Metric n V) (t : ZMod n) (r : ℕ) :=
  univ.filter fun x => G.d (G.c t) x = r

@[simp] theorem mem_sphere {t : ZMod n} {r : ℕ} {x : V} :
    x ∈ G.sphere t r ↔ G.d (G.c t) x = r := by simp [sphere]

noncomputable def far (G : Metric n V) (t : ZMod n) :=
  univ.filter fun x => n/2 < G.d (G.c t) x

theorem total (t : ZMod n) :
    (∑ r ∈ range (n/2+1), #(G.sphere t r)) + #(G.far t) = Fintype.card V := by
  simp only [sphere, far, card_filter]
  rw [sum_comm, ← sum_add_distrib]
  have k : ∀ x : V, (∑ r ∈ range (n/2+1), if G.d (G.c t) x = r then 1 else 0) +
      (if n/2 < G.d (G.c t) x then 1 else 0) = 1 := by
    intro x
    simp only [sum_ite_eq, mem_range]
    split_ifs <;> omega
  simp_rw [k]
  simp
namespace System
variable (P : G.System)
def extra (t : ZMod n) (r : ℕ) := P.p t r - span n r
noncomputable def off (t : ZMod n) (r : ℕ) := #(G.sphere t r) - (P.p t r + 1)

theorem size (t : ZMod n) {r : ℕ} (hr : r≤n/2) :
    P.p t r + 1 ≤ #(G.sphere t r) := by
  have h := P.valid t r hr
  rw [← card_range (P.p t r+1)]
  apply card_le_card_of_injOn (P.f t r)
  · intro i hi
    exact mem_sphere.mpr (h.radial _ (by simpa [Nat.lt_succ_iff] using hi))
  · intro i hi j hj e
    exact h.inj _ _ (by simpa [Nat.lt_succ_iff] using hi)
      (by simpa [Nat.lt_succ_iff] using hj) e

theorem split_card (t : ZMod n) {r : ℕ} (hr : r≤n/2) :
    span n r + 1 + (P.extra t r + P.off t r) = #(G.sphere t r) := by
  have := (P.valid t r hr).len hr
  have := P.size t hr
  unfold extra off
  omega

theorem budget (t : ZMod n) :
    baseline n + (∑ r ∈ range (n/2+1), (P.extra t r + P.off t r)) +
      #(G.far t) = Fintype.card V := by
  unfold baseline
  rw [← sum_add_distrib]
  rw [sum_congr rfl (fun r (h : r∈range (n/2+1)) =>
     P.split_card t (r:=r) (by have := mem_range.mp h; omega))]
  exact total _
end System
end Metric
#print axioms baseline_lb
end CycleFill

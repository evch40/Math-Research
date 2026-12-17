import BFStretch

/-!
# A uniform upper bound on the order of a non-mappable graph

We use the largest odd r at most ℓ, and the first positive h with
(2h+1)r ≥ 2k+1. The resulting graph has exactly
(2r-1)h(2h+1)+1 vertices.
-/

namespace BFN

open Subdivision

variable {k ℓ r h : ℕ}

theorem tune (hl : 1 ≤ ℓ) (hlk : ℓ ≤ k) :
    ∃ h r : ℕ, 1 ≤ h ∧ 1 ≤ r ∧ r%2=1 ∧ r≤ℓ ∧ ℓ≤r+1 ∧
      2*k+1 ≤ (2*h+1)*r ∧ 2*(h*r)+1 ≤ 2*k+r := by
  let r := if ℓ%2=0 then ℓ-1 else ℓ
  have u : 1 ≤ r ∧ r%2=1 ∧ r≤ℓ ∧ ℓ≤r+1 := by
    unfold r; split <;> omega
  let h := (2*k+r)/(2*r)
  have ht := Nat.div_mul_le_self (2*k+r) (2*r)
  have hb := Nat.lt_div_mul_add (a:=2*k+r) (show 0<2*r by omega)
  change h*(2*r) ≤ _ at ht
  change _ < h*(2*r)+_ at hb
  rw [show h*(2*r) = 2*(h*r) by ring] at ht hb
  have hh : 1 ≤ h := by
    by_contra! hh'
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hh'),zero_mul] at hb
    omega
  refine ⟨h,r,hh,u.1,u.2.1,u.2.2.1,u.2.2.2,?_,by omega⟩
  rw [Nat.add_mul,one_mul,Nat.mul_assoc]
  omega

private theorem size_poly (u v : ℕ) :
    4*((2+u)*(2*(2+u)+1)+1+2*(2+u)*(2*(2+u)+1)*v)*(1+v+1)
      ≤ 9*((2*(2+u)-1)*(1+v)+1)^2 := by
  rw [show 2*(2+u)-1=3+2*u by omega]
  let extra := 20*u^2*v^2 + 32*u^2*v + 20*u^2 + 36*u*v^2 +
    72*u*v + 72*u + v^2 + 12*v + 56
  apply le_trans (Nat.le_add_right _ extra)
  unfold extra
  exact le_of_eq (by ring)

theorem size_estimate (hlk : ℓ ≤ k) (hh : 1 ≤ h) (hr : 1 ≤ r)
    (hrl : r ≤ ℓ) (hlr : ℓ ≤ r+1) (ht : 2*(h*r)+1 ≤ 2*k+r) :
    Fintype.card (SV h r)*ℓ ≤ 9*k^2 := by
  rw [cards]
  by_cases hz : h=1
  · subst h
    have hc : 1*(2*1+1)+1+2*1*(2*1+1)*(r-1) ≤ 9*k := by omega
    exact (Nat.mul_le_mul hc hlk).trans (le_of_eq (by ring))
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤h by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show 1+v-1=v by omega]
  have ht' : (2*(2+u)-1)*(1+v)+1 ≤ 2*k := by
    rw [Nat.sub_mul,one_mul,Nat.mul_assoc]
    omega
  have a := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left ht' 2)
  have b := size_poly u v
  have m := b.trans a
  rw [show 9*(2*k)^2 = 4*(9*k^2) by ring, Nat.mul_assoc] at m
  exact (Nat.mul_le_mul_left _ hlr).trans (Nat.le_of_mul_le_mul_left m (by decide))

theorem witness (hl : 1 ≤ ℓ) (hlk : ℓ ≤ k) :
    ∃ h r, 1≤h ∧ 1≤r ∧ r%2=1 ∧ r≤ℓ ∧ ℓ≤r+1 ∧
      OddGirth (SE h r) k ∧ ¬ Chart (SE h r) ℓ ∧
        Fintype.card (SV h r)*ℓ ≤ 9*k^2 := by
  obtain ⟨h,r,hh,hr,odd,hrl,hlr,hg,ht⟩ := tune hl hlk
  exact ⟨h,r,hh,hr,odd,hrl,hlr,stretched_girth hg,not_chart hh odd hrl,
    size_estimate hlk hh hr hrl hlr ht⟩

theorem upper (hl : 1 ≤ ℓ) (hlk : ℓ ≤ k) :
    ∃ (V : Type) (inst : Fintype V) (E : V → V → Prop),
      (∀ ⦃x y⦄, E x y → E y x) ∧ (∀ x, ¬ E x x) ∧
      OddGirth E k ∧ ¬ Chart E ℓ ∧ @Fintype.card V inst * ℓ ≤ 9*k^2 := by
  obtain ⟨h,r,_,hr,_,_,_,hg,hc,hs⟩ := witness hl hlk
  exact ⟨SV h r,inferInstance,SE h r,sym,irrev hr,hg,hc,hs⟩

#print axioms upper
end BFN


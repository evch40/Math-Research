import MasterScore
import SmallG
import FiveThreshold

/-!
# Schrijver thresholds from the weighted identity

At all odd girths the reduction below needs only cancellation on the
projected tiles. At girths five, seven and nine it is unconditional.
-/

namespace Shortest.Tel.Master

theorem nonzero {h d : ℕ} (hh : 3 ≤ h) (hd : 3 ≤ d) :
    (2 : ZMod (gir h)) * (↑(gir h*d-4 : ℕ)) ≠ 0 := by
  intro e
  have hl : 4 ≤ gir h*d := by
    have := Nat.le_mul_of_pos_right (gir h) (show 0<d by omega)
    unfold gir at *
    omega
  rw [Nat.cast_sub hl,Nat.cast_mul,ZMod.natCast_self,zero_mul] at e
  have z : ((8 : ℕ) : ZMod (gir h)) = 0 := by
    rw [Nat.cast_ofNat]
    rw [Nat.cast_ofNat] at e
    rw [show (8 : ZMod (gir h)) = -(2*(0-4)) by ring,e,neg_zero]
  have dv := (ZMod.natCast_eq_zero_iff _ _).mp z
  have b := Nat.le_of_dvd (by decide : 0<(8:ℕ)) dv
  have eq : gir h = 7 := by unfold gir at *; omega
  rw [eq] at dv
  exact (by decide : ¬ (7:ℕ) ∣ 8) dv

theorem obstruction {h d : ℕ} (hh : 3 ≤ h) (hd : 3 ≤ d) (hc : Cancels h) :
    ¬ SGGood (2*(h*d-2)+d) (h*d-2) := by
  have he : 2 ≤ h*d := by
    have := Nat.le_mul_of_pos_right h (show 0<d by omega); omega
  have hn : gir h*d-4 = 2*(h*d-2)+d := by
    unfold gir; rw [add_mul,one_mul,mul_assoc]; omega
  rw [← hn]
  intro good
  obtain ⟨f,hf,_⟩ := sg_odd_girth hn (by omega : 1 ≤ h) (by omega)
    (by omega) (by omega)
  obtain ⟨D,H,hw⟩ := bridge good ⟨f,hf⟩
  apply nonzero hh hd
  apply score_zero (N:=d-3) hh hc H
  unfold Legal.Fits
  rw [show d-3+1+2=d by omega]
  exact hw

theorem arithmetic {h d k : ℕ}
    (hk : k ≤ h*d) (ht : h*d < k+d) :
    h*d ≤ k+1 ↔ d ∣ k ∨ d ∣ k+1 := by
  constructor
  · intro e
    by_cases p : h*d = k
    · exact Or.inl ⟨h, by rw [Nat.mul_comm]; exact p.symm⟩
    · exact Or.inr ⟨h, by rw [Nat.mul_comm]; omega⟩
  · rintro (⟨a,rfl⟩|⟨a,e⟩)
    · by_contra! hl
      rw [Nat.mul_comm d a] at hl
      have la : a < h := Nat.lt_of_mul_lt_mul_right (by omega : a*d < h*d)
      have hp := Nat.mul_le_mul_right d (show a+1 ≤ h by omega)
      rw [add_mul,one_mul] at hp
      rw [Nat.mul_comm d a] at ht
      omega
    · by_contra! hl
      rw [e,Nat.mul_comm d a] at hl
      have la : a < h := Nat.lt_of_mul_lt_mul_right hl
      have hp := Nat.mul_le_mul_right d (show a+1 ≤ h by omega)
      rw [add_mul,one_mul] at hp
      rw [Nat.mul_comm d a] at e
      omega

theorem fixed {h d k n : ℕ} (hn : n=2*k+d) (hd : 1 ≤ d) (hh : 2 ≤ h)
    (h₁ : k ≤ h*d) (h₂ : h*d < k+d) (hc : 5 ≤ h → Cancels h) :
    SGGood n k ↔ d ∣ k ∨ d ∣ k+1 := by
  refine (sg_threshold hn hd hh h₁ h₂ ?_).trans (arithmetic h₁ h₂)
  intro h3
  by_cases he : h=2
  · subst h; exact five_obstruction h3
  apply obstruction (by omega : 3 ≤ h) h3
  by_cases hb : h=3
  · subst h; intro H N; exact cancel7 H N
  by_cases hb' : h=4
  · subst h; intro H N; exact cancel9 H N
  exact hc (by omega)

theorem ceiling {d k : ℕ} (hd : 1 ≤ d) (hk : d < k) :
    ∃ h, 2 ≤ h ∧ k ≤ h*d ∧ h*d < k+d := by
  let h := (k-1)/d+1
  have a : h*d < k+d := by
    unfold h; rw [add_mul,one_mul]; have := Nat.div_mul_le_self (k-1) d; omega
  have b : k ≤ h*d := by
    unfold h; rw [add_mul,one_mul]; have := Nat.lt_div_mul_add (a:=k-1) hd; omega
  have c : 2 ≤ h := by
    by_contra! ht
    have := Nat.mul_le_mul_right d (show h ≤ 1 by omega)
    rw [one_mul] at this
    omega
  exact ⟨h,c,b,a⟩

/-- Exact classification for odd girth at most nine in the nontriangular regime. -/
theorem through_nine {n k d : ℕ} (hn : n=2*k+d) (hd : 1 ≤ d) (hk : d < k)
    (hb : k ≤ 4*d) : SGGood n k ↔ d ∣ k ∨ d ∣ k+1 := by
  obtain ⟨h,hh,a,b⟩ := ceiling hd hk
  refine fixed hn hd hh a b ?_
  intro ge
  have l := Nat.mul_le_mul_right d ge
  omega

#print axioms through_nine
end Shortest.Tel.Master

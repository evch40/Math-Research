import LocalRule
import MasterThreshold

/-!
# Constant integer totals on shortest odd cycles

Symmetrization multiplies the common value by 4n. At deficit two, the
modulus g is odd and n = gd - 4, so this factor is a unit modulo g.
For larger deficits we pull back the rule through the Schrijver map.
-/

namespace Shortest.Tel.Local
open Master
variable {n k d h : ℕ} {q : ℤ}

theorem score_zero_five {N : ℕ} {D : Wedge → ZMod 5} (H : Inv D) {x : ZMod 5}
    (hx : ∀ W, Valid 5 (5*(N+1)+6) (2*(N+1)+2) W → score D W = x) : x = 0 := by
  have ha : ∀ w u a y b, (w,u,a,y,b) ∈ arms →
      ∀ m t, m+t=N+1 → score D (word u a y b m t) = x := by
    intro w u a y b h m t eq
    apply hx
    rw [← eq]
    exact legal_arms h m t
  have hb : ∀ w u a, (w,u,a) ∈ singles → score D (rep u (N+1) ++ a) = x :=
    fun _ _ _ h => hx _ (legal_singles h (N+1))
  have eq := tally D N arms singles x ha hb
  rw [five_cancellation H,
    show (arms.map Prod.fst).sum=30 by decide +kernel,
    show (singles.map Prod.fst).sum=9 by decide +kernel,
    show ((30 : ℕ) : ZMod 5) = 0 by decide,zero_mul,zero_add,
    show ((9 : ℕ) : ZMod 5) = -1 by decide,neg_one_mul] at eq
  exact neg_eq_zero.mp eq.symm

theorem cancel_q (hh : 2 ≤ h) (hd : 3 ≤ d)
    (rule : Rule (2*(h*d-2)+d) (h*d-2) (gir h) q)
    (hc : 5 ≤ h → Cancels h) : (gir h : ℤ) ∣ q := by
  have he : 2 ≤ h*d := by
    have := Nat.le_mul_of_pos_right h (show 0<d by omega); omega
  have hn : gir h*d-4 = 2*(h*d-2)+d := by
    unfold gir; rw [add_mul,one_mul,mul_assoc]; omega
  rw [← hn] at rule
  obtain ⟨f,_,_⟩ := sg_odd_girth hn (by omega : 1 ≤ h) (by omega)
    (by omega) (by omega)
  obtain ⟨D,H,hw⟩ := bridge_rule rule (show 1<gir h by unfold gir;omega) (f 0)
  have e : (4:ZMod (gir h))*↑(gir h*d-4:ℕ)*q=0 := by
    by_cases hh2 : h=2
    · subst h
      apply score_zero_five (N:=d-3) H
      rw [show 5*(d-3+1)+6=gir 2*d-4 by unfold gir;omega,
        show 2*(d-3+1)+2=2*d-2 by omega]
      exact hw
    · have hc' : Cancels h := by
        by_cases h3 : h=3
        · subst h; intro H N; exact cancel7 H N
        by_cases h4 : h=4
        · subst h; intro H N; exact cancel9 H N
        exact hc (by omega)
      apply score_zero (N:=d-3) (by omega) hc' H
      unfold Legal.Fits
      rw [show d-3+1+2=d by omega]
      exact hw
  have hl : 4 ≤ gir h*d := by
    have := Nat.le_mul_of_pos_right (gir h) (show 0<d by omega)
    unfold gir at *
    omega
  rw [Nat.cast_sub hl,Nat.cast_mul,ZMod.natCast_self,zero_mul,Nat.cast_ofNat] at e
  have u : IsUnit (2:ZMod (gir h)) := by
    rw [← Nat.cast_ofNat]
    exact (ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_two_left.mpr ⟨h,rfl⟩)
  have v : IsUnit ((4:ZMod (gir h))*(0-4)) := by
    rw [show (4:ZMod (gir h))*(0-4) = -(2^4) by ring]
    exact (u.pow 4).neg
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (v.mul_right_eq_zero.mp e)

/-- Orient by the minimum ground element in the triangular regime. -/
theorem triangles (hn : n=2*k+d) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hl : k ≤ d) : SGGood n k := by
  obtain ⟨f,hf,_⟩ := sg_odd_girth hn (r:=1) (by decide) hd (by omega) (by omega)
  have ne (v : SVertex n k) : v.val.val.Nonempty :=
    Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp v.val.property).2]; exact hk)
  let μ (v : SVertex n k) := v.val.val.min' (ne v)
  have hm (v : SVertex n k) : μ v ∈ v.val.val := Finset.min'_mem _ _
  let R (v w : SVertex n k) := sg n k v w ∧ μ v < μ w
  have ori : Orientation (sg n k) R := by
    constructor
    · intro v w
      constructor
      · intro h
        have e : μ v ≠ μ w := fun z => Finset.disjoint_left.mp h (hm v) (z.symm ▸ hm w)
        rcases lt_or_gt_of_ne e with h'|h'
        · exact Or.inl ⟨h,h'⟩
        · exact Or.inr ⟨Disjoint.symm h,h'⟩
      · rintro (h|h)
        · exact h.1
        · exact Disjoint.symm h.1
    · exact fun _ _ e e' => lt_asymm e.2 e'.2
  have nb : ∀ p, ¬ Targets.Bad (sg n k) R 1 p p := by
    rintro p ⟨s,x,y,z,a,b,e,ps,⟨u,us,ux,_⟩,xy,yz,⟨v,vz,vp,_⟩⟩
    rw [show a=0 by omega,mul_zero,us] at ux
    rw [show b=0 by omega,mul_zero,vz] at vp
    rw [← ux] at xy
    rw [vp] at yz
    exact lt_asymm (lt_trans ps.2 xy.2) yz.2
  refine ⟨R,ori,?_⟩
  intro m p hp
  have e : m=2*1+1 := le_antisymm (hp.2.2 _ hf.1 f hf.2.1) (hf.2.2 _ hp.1 p hp.2.1)
  subst m
  exact (Targets.no_bad_iff ori (by decide : 1 ≤ 1)).mp nb p hp.2.1.2 hp.2.1.1

theorem criterion (hn : n=2*k+d) (hd : 1 ≤ d) (hh : 1 ≤ h)
    (h₁ : k ≤ h*d) (h₂ : h*d < k+d) (hc : 5 ≤ h → Cancels h) :
    Rule n k (gir h) q ↔ h=1 ∨ d ∣ k ∨ d ∣ k+1 ∨ (gir h : ℤ) ∣ q := by
  constructor
  · intro rule
    by_cases h1 : h=1
    · exact Or.inl h1
    right
    rw [← or_assoc,← arithmetic h₁ h₂]
    by_cases e : h*d ≤ k+1
    · exact Or.inl e
    subst n
    exact Or.inr (cancel_q (by omega : 2 ≤ h) (by omega : 3 ≤ d)
      (pull hd (by omega : k ≤ h*d-2) rule) hc)
  · intro H
    obtain ⟨f,hf,_⟩ := sg_odd_girth hn hh hd h₁ h₂
    by_cases e : h=1
    · subst h
      exact of_good (triangles hn hd (by omega) (by omega)) ⟨f,hf⟩ q
    have h' := H.resolve_left e
    rw [← or_assoc] at h'
    rcases h' with he|hm
    · exact of_good ((fixed hn hd (by omega : 2 ≤ h) h₁ h₂ hc).mpr he) ⟨f,hf⟩ q
    · obtain ⟨a,rfl⟩ := hm
      exact multiple a

#print axioms criterion
end Shortest.Tel.Local


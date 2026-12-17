import CFDoubleGeo
/-! A request charged at one endpoint can occupy only a short initial or final
part of the receiving path. -/
open Finset
namespace CycleFill
namespace DS
variable {n : ℕ} [NeZero n] {V : Type*} {G : Metric n V}

private theorem positive {t : ZMod n} {v : V} {r : ℕ}
    (hv : G.d (G.c t) v = r)
    (hl : 0 < G.d (G.c (t-r)) v) (hr : 0 < G.d (G.c (t+r)) v)
    (y : ZMod n) : 0 < G.d (G.c y) v := by
  by_contra hp
  have a := G.tri (G.c t) (G.c y) v
  have b := G.tri (G.c t) v (G.c y)
  rw [G.sym v] at b
  let j := (y-t).val
  have hj : j < n := ZMod.val_lt _
  have e : t+j=y := by unfold j; rw [ZMod.natCast_zmod_val,add_sub_cancel]
  have hz := G.iso t j hj.le
  rw [e] at hz
  rcases (show j=r ∨ j+r=n by omega) with l|l
  · rw [l] at e
    rw [e] at hr
    omega
  · have e' : t-r=y := by
      rw [sub_eq_iff_eq_add,← e,add_assoc,← Nat.cast_add,l,ZMod.natCast_self,add_zero]
    rw [e'] at hl
    omega

private theorem window {a b e e' k q : ℕ} (τ : Bool) {W : ℤ}
    (_ha : 1 ≤ a) (hs : a*(4*e+4) + 2*b*e < 2*a*q)
    (hm : 2*(q:ℤ) - 2*e + 2*min 0 W ≤ 2*(k:ℤ)+W)
    (hu : 2*(k:ℤ)+W ≤ 2*(e:ℤ)+2*e')
    (hw : (if τ then (-2:ℤ) else -4) ≤ W) :
    b*k ≤ (a+b)*e' + (if τ then b else 2*(a+b)) := by
  cases τ <;> simp only [Bool.false_eq_true,ite_true,ite_false] at hw ⊢
  · have h₁ : q ≤ 2*e+e'+4 := by omega
    have h₂ : k ≤ e+e'+2 := by omega
    nlinarith [Nat.mul_le_mul_left a h₁, Nat.mul_le_mul_left b h₂]
  · have h₁ : q ≤ 2*e+e'+2 := by omega
    have h₂ : k ≤ e+e'+1 := by omega
    nlinarith [Nat.mul_le_mul_left a h₁, Nat.mul_le_mul_left b h₂]

end DS

open DS

theorem double_rank {a b n : ℕ} [NeZero n] {V : Type*} {G : Metric n V}
    {t : ZMod n} {r p j : ℕ} {f : ℕ→V} {σ : Bool} {u : ℕ} {opp : Bool}
    (hn : 3 ≤ n) (ha : 1 ≤ a) (_hb : 2*a ≤ 3*b) (_hba : b ≤ a)
    (hr : r ≤ n/2) (P : G.Path t r p f) (hj : j ∈ emissions a b n r p)
    (hu : u ≤ 1) {Y : ZMod n} (hy : Y = receiver t r σ u opp)
    {s : ℕ} (hs : s = G.d (G.c Y) (f j)) :
    (opp = true ↔ n < 4*s) ∧
      ∀ {p' i : ℕ} {f' : ℕ→V}, s ≤ n/2 → G.Path Y s p' f' → i ≤ p' → f' i=f j →
      ∃ τ : Bool, 0 < (if τ=opp then p'-i else i) ∧
        b * (if τ=opp then p'-i else i) ≤ (a+b)*(p'-span n s) +
           (if τ then b else 2*(a+b)) := by
  let q := min j (p-j)
  let e := p-span n r
  obtain ⟨hj1,hj2⟩ := mem_filter.mp hj
  have hj' : j ≤ p := by simpa [mem_range,Nat.lt_succ_iff] using hj1
  have hsend : (4*span n r-n)+4*e+4 < 2*q := by
    apply Nat.lt_of_mul_lt_mul_left (a:=a)
    unfold e q
    nlinarith
  have hs' : a*(4*e+4) + 2*b*e < 2*a*q := by
    unfold e q
    nlinarith
  have hlen := P.len hr
  have pe : p = span n r + e := by unfold e; omega
  have hq : 2*q ≤ p := by unfold q; omega
  have hL : 5 ≤ span n r := by omega
  have hleft := P.left j hj'
  have hright := P.right j hj'
  have ht := G.tri (G.c (t-r)) (f j) (G.c (t+r))
  rw [G.across _ hr,G.sym (f j)] at ht
  have hpositive := DS.positive (P.radial j hj') (by unfold q at *; omega)
    (by unfold q at *; omega)
  let y₀ := pt t σ r
  let z := pt t (!σ) r
  let A := G.d (G.c z) (f j)
  let B := G.d (G.c y₀) (f j)
  have ab : span n r ≤ A+B ∧ A+B ≤ span n r+e ∧ q ≤ B+e ∧ q+B ≤ span n r+e := by
    dsimp [A,B,z,y₀,pt,q]
    cases σ <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have hd : -1 ≤ delta n u opp ∧ delta n u opp ≤ 2 := by unfold delta; split <;> omega
  have hdy := DS.centre G hn hu hy
  rw [abs_eq_max_neg] at hdy
  have hc := G.tri (G.c y₀) (f j) (G.c Y)
  have hc' := G.tri (G.c Y) (G.c y₀) (f j)
  rw [G.sym (f j)] at hc
  rw [G.sym (G.c Y) (G.c y₀)] at hc'
  change 2*(G.d (G.c y₀) (G.c Y):ℤ) = _ at hdy
  change _ ≤ B + _ at hc
  change _ ≤ _ + B at hc'
  have hlim : 2*span n r + 2*B + 4 ≤ n := by omega
  have hsmall : opp = true ↔ n < 4*s := by
    by_cases h : opp=true
    · rw [ite_eq_left h] at hdy; exact ⟨fun _ => by omega,fun _ => h⟩
    · rw [ite_eq_right h] at hdy; exact ⟨fun u => (h u).elim, fun _ => by omega⟩
  refine ⟨hsmall,?_⟩
  intro p' i f' hs0 P' hi he
  have hab : (span n s:ℤ) ≤ 2*(B:ℤ)+max (delta n u opp) (-delta n u opp) := by
    by_cases h : opp=true
    · rw [ite_eq_left h] at hdy
      have hds := hsmall.mp h
      unfold span
      rw [min_eq_right (by omega : n-2*s ≤ 2*s),Nat.cast_sub (by omega : 2*s ≤ n)]
      omega
    · rw [ite_eq_right h] at hdy
      have hds := mt hsmall.mpr h
      unfold span
      rw [min_eq_left (by omega : 2*s ≤ n-2*s)]
      omega
  have hb' : span n s ≤ 2*B + 2 := by omega
  have hl : 2*span n r + span n s + 2 ≤ n := by omega
  let τ := direct n r σ
  let k := if τ=opp then p'-i else i
  have hd₀ : G.d (G.c (pt Y (decide (τ=opp)) s)) (f j) ≤ k := by
    have a := P'.left i hi
    have b := P'.right i hi
    rw [he] at a b
    by_cases eq : τ=opp
    · simpa [pt,k,eq] using b
    · simpa [pt,k,eq] using a
  have hd₁ : G.d (G.c (pt Y (!(decide (τ=opp))) s)) (f j) ≤ p'-k := by
    have a := P'.left i hi
    have b := P'.right i hi
    rw [he] at a b
    by_cases eq : τ=opp
    · simpa [pt,k,eq,Nat.sub_sub_self hi] using a
    · simpa [pt,k,eq] using b
  refine ⟨τ,lt_of_lt_of_le (hpositive _) hd₀,?_⟩
  have w₀ := low_rank G hn hu hy hr hs0 (r:=r) (τ:=τ) rfl hsmall hl (P.radial j hj') hd₀
  have w₁ := high_rank G hn hu hy hr hs0 (r:=r) (τ:=τ) rfl hsmall hl (by omega)
  have hz := G.tri (G.c z) (f j) (G.c (pt Y (!(decide (τ=opp))) s))
  rw [G.sym (f j)] at hz
  change _ ≤ A + _ at hz
  change 2*(G.d (G.c z) (G.c (pt Y (!(decide (τ=opp))) s)):ℤ) = _ at w₁
  let W : ℤ := 2*(B:ℤ) - (span n s:ℤ) + signed τ (delta n u opp)
  have wh : (if τ then (-2:ℤ) else -4) ≤ W := by
    unfold W signed; split <;> omega
  have wh' := P'.len hs0
  refine DS.window (k:=k) (W:=W) τ ha hs' ?_ ?_ wh
  · dsimp [W]
    omega
  · dsimp [W]
    have hp : k ≤ p' := by unfold k; split <;> omega
    omega

#print axioms double_rank
end CycleFill

import CFDouble

/-! Two-ended tests for one half-request.
Integer doubled coordinates let either antipode be half-integral. -/
namespace CycleFill
namespace DS
variable {n : ℕ} [NeZero n] {V : Type*} {G : Metric n V}

def signed (σ : Bool) (x : ℤ) : ℤ := if σ then x else -x
def pt (t : ZMod n) (σ : Bool) (r : ℕ) : ZMod n := if σ then t+r else t-r
def delta (n u : ℕ) (opp : Bool) : ℤ :=
  2*(u:ℤ) + (if opp then 2*(↑(n/2):ℤ) - n else 0)

omit [NeZero n] in
theorem to_pt (t : ZMod n) (σ : Bool) (r : ℕ) :
    pt t σ r = t + ((signed σ r : ℤ) : ZMod n) := by
  cases σ <;> simp [pt,signed,sub_eq_add_neg]

/-- Integer lifts with given parity of the half-turn. -/
private theorem halfturn (G : Metric n V) (t : ZMod n) {w x : ℤ} (b : Bool)
    (lo : -(n:ℤ) ≤ x) (hi : x ≤ ↑n)
    (lift : ∃ k : ℤ, 2*w = x + (if b then (n:ℤ) else 0) + 2*(n:ℤ)*k) :
    2*(G.d (G.c t) (G.c (t+(w:ZMod n))) : ℤ) =
      if b then (n:ℤ) - |x| else |x| := by
  obtain ⟨k,hk⟩ := lift
  let a := w-(n:ℤ)*k
  have ha : 2*a = x + (if b then (n:ℤ) else 0) := by
    dsimp [a]
    linarith
  have hw : (w : ZMod n) = (a : ZMod n) := by
    dsimp [a]
    simp
  rw [hw]
  by_cases h : 0 ≤ a
  · have hc : (a : ZMod n) = (a.toNat:ZMod n) := by
      exact_mod_cast congrArg (fun z : ℤ => (z:ZMod n)) (Int.toNat_of_nonneg h).symm
    have le : a.toNat ≤ n := by split at ha <;> omega
    rw [hc,G.iso t a.toNat le]
    have me : ∀ i : ℕ, (↑(min i (n-i)):ℤ) = min (i:ℤ) ((n-i:ℕ):ℤ) := by
      intro i; rcases le_total i (n-i) with h|h
      · rw [min_eq_left h, min_eq_left (by omega : (i:ℤ) ≤ ((n-i:ℕ):ℤ))]
      · rw [min_eq_right h, min_eq_right (by omega : ((n-i:ℕ):ℤ) ≤ (i:ℤ))]
    rw [me,Nat.cast_sub le]
    rw [abs_eq_max_neg]
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at ha ⊢ <;> omega
  · have hc : (a : ZMod n) = -((-a).toNat:ZMod n) := by
      have e := congrArg (fun z : ℤ => (z : ZMod n)) (Int.toNat_of_nonneg (show 0 ≤ -a by omega))
      simpa only [Int.cast_neg,Int.cast_natCast,neg_neg] using congrArg Neg.neg e.symm
    have le : (-a).toNat ≤ n := by split at ha <;> omega
    rw [hc,← sub_eq_add_neg,G.rev t,G.iso t _ le]
    have me : ∀ i : ℕ, (↑(min i (n-i)):ℤ) = min (i:ℤ) ((n-i:ℕ):ℤ) := by
      intro i; rcases le_total i (n-i) with h|h
      · rw [min_eq_left h, min_eq_left (by omega : (i:ℤ) ≤ ((n-i:ℕ):ℤ))]
      · rw [min_eq_right h, min_eq_right (by omega : ((n-i:ℕ):ℤ) ≤ (i:ℤ))]
    rw [me,Nat.cast_sub le]
    rw [abs_eq_max_neg]
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at ha ⊢ <;> omega

theorem centre (G : Metric n V) {t Y : ZMod n} {σ opp : Bool} {r u : ℕ}
    (hn : 3 ≤ n) (hu : u ≤ 1) (hy : Y = receiver t r σ u opp) :
    2*(G.d (G.c (pt t σ r)) (G.c Y):ℤ) =
      if opp then (n:ℤ)-|delta n u opp| else |delta n u opp| := by
  let w : ℤ := (u : ℤ) + (if opp then (↑(n/2):ℤ) else 0)
  have h : Y = pt t σ r + (w : ZMod n) := by
    rw [hy]; unfold receiver pt w; generalize n/2 = h; simp [add_assoc]
  rw [h]
  apply halfturn
  · unfold delta; split <;> omega
  · unfold delta; split <;> omega
  · use 0
    dsimp [w,delta]; split <;> omega

def direct (n r : ℕ) (σ : Bool) : Bool := if 4*r ≤ n then σ else !σ

theorem low_rank (G : Metric n V) {t Y : ZMod n} {σ opp τ : Bool} {r u s : ℕ}
    (_hn : 3 ≤ n) (hu : u ≤ 1) (hy : Y = receiver t r σ u opp)
    (hr : r ≤ n/2) (hs : s ≤ n/2) (ht : τ = direct n r σ)
    (hd : opp = true ↔ n < 4*s)
    (hl : 2*span n r+span n s+2 ≤ n)
    {v : V} {i : ℕ} (hv : G.d (G.c t) v=r)
    (hi : G.d (G.c (pt Y (decide (τ = opp)) s)) v ≤ i) :
    min ((span n s:ℤ)-signed τ (delta n u opp))
       (2*(span n r:ℤ)-(span n s:ℤ)+signed τ (delta n u opp)) ≤ 2*(i:ℤ) := by
  let w : ℤ := signed σ r + u + (if opp then (↑(n/2):ℤ) else 0) +
                      signed (decide (τ=opp)) s
  let x := signed τ ((span n r:ℤ) - span n s) + delta n u opp
  have hp : pt Y (decide (τ = opp)) s = t + (w:ZMod n) := by
    rw [to_pt, hy, receiver]
    change pt t σ r + _ + _ + _ = _
    rw [to_pt]
    unfold w; generalize n/2 = k; simp [add_assoc]
  have hx := G.tri (G.c t) (G.c (pt Y (decide (τ=opp)) s)) v
  have hz := G.tri (G.c t) v (G.c (pt Y (decide (τ=opp)) s))
  rw [G.sym v] at hz
  have lift : ∃ k : ℤ, 2*w = x + (if decide (n < 4*r) then (n:ℤ) else 0) + 2*(n:ℤ)*k := by
    use (if τ ∧ opp then 1 else 0) - (if τ ∧ n < 4*r then 1 else 0)
    subst τ
    have er : ((span n r):ℤ) = (if 4*r ≤ n then 2*(r:ℤ) else (n:ℤ)-2*r) := by
      unfold span; split <;> omega
    have es : ((span n s):ℤ) = (if opp then (n:ℤ)-2*s else 2*(s:ℤ)) := by
      have e : ↑(n-2*s:ℕ) = (n:ℤ)-2*s := by rw [Nat.cast_sub (by omega : 2*s ≤ n)]; push_cast; rfl
      unfold span
      by_cases hh : opp = true
      · have hi' := hd.mp hh
        rw [ite_eq_left hh,min_eq_right (by omega : n-2*s ≤ 2*s),e]
      · have hi' := mt hd.mpr hh
        rw [ite_eq_right hh,min_eq_left (by omega : 2*s ≤ n-2*s)]
        push_cast; rfl
    unfold w x
    rw [er,es]
    cases σ <;> cases opp <;> by_cases hr' : 4*r ≤ n <;>
      simp [hr',show n < 4*r ↔ ¬4*r ≤ n by omega,delta,direct,signed] <;> ring
  have lo : -(n:ℤ) ≤ x := by
    dsimp [x,delta,signed]; split <;> split <;> omega
  have up : x ≤ (n:ℤ) := by
    dsimp [x,delta,signed]; split <;> split <;> omega
  have hq := halfturn G t _ lo up lift
  rw [← hp] at hq
  have habs : ((span n r:ℤ) - |x|) ≤ 2*(i:ℤ) := by
    dsimp [span]
    split at hq <;> simp only [decide_eq_true_eq] at * <;> omega
  clear hx hz lift hq lo up ht
  unfold x at habs
  cases τ <;> simp only [signed,Bool.false_eq_true,ite_true,ite_false,abs_eq_max_neg] at habs ⊢ <;> omega

theorem high_rank (G : Metric n V) {t Y : ZMod n} {σ opp τ : Bool} {r u s : ℕ}
    (_hn : 3 ≤ n) (hu : u ≤ 1) (hy : Y = receiver t r σ u opp)
    (hr : r ≤ n/2) (hs : s ≤ n/2) (ht : τ = direct n r σ)
    (hd : opp = true ↔ n < 4*s)
    (hl : 2*span n r+span n s+2 ≤ n) (hL : 1 ≤ span n r) :
    2*(G.d (G.c (pt t (!σ) r)) (G.c (pt Y (!(decide (τ = opp))) s)):ℤ) =
       2*(span n r:ℤ)+(span n s:ℤ)+signed τ (delta n u opp) := by
  let w : ℤ := 2*signed σ r + u + (if opp then (↑(n/2):ℤ) else 0) +
                      signed (!(decide (τ=opp))) s
  let x := signed τ (2*(span n r:ℤ)+span n s) + delta n u opp
  have hp : pt Y (!(decide (τ = opp))) s = pt t (!σ) r + (w:ZMod n) := by
    rw [to_pt,hy,receiver]
    change pt t σ r + _ + _ + _ = _
    rw [to_pt,to_pt]
    unfold w; generalize n/2 = k; cases σ <;> cases opp <;> simp [signed] <;> ring
  have lift : ∃ k : ℤ, 2*w = x + (if false then (n:ℤ) else 0) + 2*(n:ℤ)*k := by
    use (if (!τ) ∧ opp then 1 else 0) - (if n < 4*r then signed τ 1 else 0)
    subst τ
    have er : ((span n r):ℤ) = (if 4*r ≤ n then 2*(r:ℤ) else (n:ℤ)-2*r) := by
      unfold span; split <;> omega
    have es : ((span n s):ℤ) = (if opp then (n:ℤ)-2*s else 2*(s:ℤ)) := by
      have e : ↑(n-2*s:ℕ) = (n:ℤ)-2*s := by rw [Nat.cast_sub (by omega : 2*s ≤ n)]; push_cast; rfl
      unfold span
      by_cases hh : opp = true
      · have hi' := hd.mp hh
        rw [ite_eq_left hh,min_eq_right (by omega : n-2*s ≤ 2*s),e]
      · have hi' := mt hd.mpr hh
        rw [ite_eq_right hh,min_eq_left (by omega : 2*s ≤ n-2*s)]
        push_cast; rfl
    unfold w x
    rw [er,es]
    cases σ <;> cases opp <;> by_cases hr' : 4*r ≤ n <;>
      simp [hr',show n < 4*r ↔ ¬4*r ≤ n by omega,delta,direct,signed] <;> ring
  have lo : -(n:ℤ) ≤ x := by
    dsimp [x,delta,signed]; split <;> split <;> omega
  have up : x ≤ (n:ℤ) := by
    dsimp [x,delta,signed]; split <;> split <;> omega
  have hq := halfturn G (pt t (!σ) r) false lo up lift
  rw [← hp] at hq
  rw [hq]
  simp only [Bool.false_eq_true, ite_false]
  dsimp [x,signed,delta]; rw [abs_eq_max_neg]
  split <;> split <;> omega

end DS
end CycleFill

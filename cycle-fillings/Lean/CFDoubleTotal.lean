import CFCount

/-! The best rational threshold gives the quadratic irrational by separation.
No square roots or real arithmetic are needed by the checker. -/
namespace CycleFill
set_option maxHeartbeats 800000

private theorem away_small {n b : ℕ} (hi : b+48*n ≤ 2*(n*n))
    (hw : 2*(n*n)^2 < b^2) : 40 ≤ n := by
  by_contra h
  have u : n*n ≤ 40*n := by nlinarith
  have v : 5*b ≤ 4*(n*n) := by omega
  nlinarith [Nat.mul_le_mul v v]

private theorem absorb {a b n : ℕ} (h : 2*a ≤ 3*b) (hn : 40 ≤ n) :
    12*(a*(3*b+2*a)*(n/2+1)) + a*b*(40*n+168)
      ≤ 6*(8*a*b+4*b*b+2*a*a)*n := by
  have h1 := Nat.mul_le_mul_left (6*a*(3*b+2*a))
      (show 2*(n/2+1) ≤ n+2 by omega)
  have h2 := Nat.mul_le_mul_left (12*a) h
  have h3 := Nat.mul_le_mul_left (8*b*n) h
  have h4 := Nat.mul_le_mul_left (6*a*b) hn
  linarith

theorem double_algebra {n m : ℕ} (base : n*n+4*n ≤ 8*m)
    (budget : ∀ a b:ℕ, 1 ≤ a → 2*a ≤ 3*b → b ≤ a →
       a*b*(n*n) ≤ 12*((8*a*b+4*b*b+2*a*a)*(m-baseline n) +
             a*(3*b+2*a)*(n/2+1)) + a*b*(40*n+168))
    (hm : baseline n ≤ m) (hl : n*n+4*n ≤ 8*baseline n) :
    (14*(n*n)-96*m)^2 ≤ 2*(n*n)^2 := by
  by_contra! h
  let a := 2*(n*n)
  let b := 14*(n*n)-96*m
  have hw : 2*(n*n)^2 < b^2 := h
  have h0 : b ≠ 0 := by intro hb; rw [hb] at hw; omega
  have c : b+96*m=14*(n*n) := by unfold b at *; omega
  have hn := away_small (n:=n) (b:=b) (by omega) hw
  have hA : 1 ≤ a := by unfold a; nlinarith
  have hB : 2*a ≤ 3*b := by
    by_contra! hl'
    unfold a at hl'
    nlinarith [Nat.mul_le_mul hl'.le hl'.le]
  have hab : b ≤ a := by unfold a; omega
  let K := 8*a*b+4*b*b+2*a*a
  have h1 := budget a b hA hB hab
  have h2 := absorb hB hn
  have h3 := Nat.mul_le_mul_left (12*K) hl
  have h4 := congrArg (fun i => K*i) (Nat.sub_add_cancel hm)
  have h5 := congrArg (fun i => K*i) c
  have hK : 4*a*a*b+K*b ≤ K*a := by
    change a*b*(n*n) ≤ 12*(K*(m-baseline n)+_) + _ at h1
    change _ ≤ 6*K*n at h2
    dsimp [a] at *
    linarith only [h1,h2,h3,h4,h5]
  have hW : a*a < 2*b*b := by unfold a; nlinarith
  have hf := Nat.mul_lt_mul_of_pos_left hW (show 0 < 2*(a+b) by omega)
  unfold K at hK
  linarith only [hK,hf]

#print axioms double_algebra
end CycleFill

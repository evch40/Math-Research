import CFDouble
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Summing piecewise linear tents at integral arguments without rounding
assumptions on n. -/
open Finset
namespace CycleFill
namespace DS
set_option maxHeartbeats 800000

def tent (n r : ℕ) := min (span n r) (n-3*span n r)
def radii (n : ℕ) := range (n/2+1)
def active (n : ℕ) := (radii n).filter (fun r => 0 < tent n r)

private theorem cardinal (n : ℕ) : 3*(active n).card ≤ n+3 := by
  have ss : active n ⊆ Icc 1 (n/6) ∪ Icc (n/3+1) (n/2) := by
    intro r hr
    obtain ⟨rh,ht⟩ := mem_filter.mp hr
    have hh := mem_range.mp rh
    change 0 < min (span n r) (n-3*span n r) at ht
    unfold span at ht
    simp only [mem_union,mem_Icc]
    omega
  have h := (card_le_card ss).trans (card_union_le _ _)
  rw [Nat.card_Icc,Nat.card_Icc] at h
  omega

private theorem ramp_aux (b q u : ℕ) :
    2*(∑ r ∈ range (q+1), (b*q+u-b*r)) = (q+1)*(b*q+2*u) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ']
    have eq : ∀ r : ℕ, (b*q.succ+u-b*(r+1)) = b*q+u-b*r := by
      intro r; rw [Nat.mul_succ,Nat.mul_succ]; omega
    simp_rw [eq]
    rw [mul_add,ih,mul_zero,Nat.sub_zero]
    ring

private theorem ramp_bound (n a b : ℕ) (hb : 0 < b) (ha : a/b ≤ n/2) :
    a*(a+b) ≤ 2*b*(∑ r ∈ radii n, (a-b*r)) ∧
    2*b*(∑ r ∈ radii n, (a-b*r)) ≤ a*(a+b) + b*b/4 := by
  let q := a/b
  let u := a%b
  have uq : u < b := Nat.mod_lt a hb
  have eu : b*q+u = a := Nat.div_add_mod a b
  have eq : (∑ r ∈ radii n, (a-b*r)) = ∑ r ∈ range (q+1), (a-b*r) := by
    symm
    apply sum_subset
    · exact range_mono (Nat.succ_le_succ ha)
    · intro r _ hr
      have h : q < r := by rw [mem_range] at hr; omega
      have e := Nat.mul_le_mul_left b h
      rw [Nat.mul_succ] at e
      omega
  rw [eq]
  have he := ramp_aux b q u
  rw [eu] at he
  have ex := congrArg (fun m => b*m) he
  have ev : 2*b*(∑ r ∈ range (q+1), (a-b*r)) + u*u = a*(a+b)+b*u := by
    nlinarith only [ex,congrArg (fun i : ℕ => (a+b)*i) eu,
       congrArg (fun i : ℕ => u*i) eu,congrArg (fun i : ℕ => b*i) eu,
       congrArg (fun i : ℕ => b*q*i) eu]
  have em := Nat.mul_le_mul_right u uq.le
  have ee : 4*(b*u) ≤ b*b+4*(u*u) := by nlinarith [sq_nonneg ((b:ℤ) - 2*u)]
  omega

private theorem tents (n : ℕ) : n*n ≤ 24*(∑ r ∈ radii n, tent n r)+48 := by
  have id : ∀ r : ℕ, tent n r + (n-8*r) + (3*n-8*r) =
                    (n-2*r) + (n-6*r) + (2*n-6*r) := by
    intro r
    unfold tent span
    omega
  have h := sum_congr (s₁ := radii n) rfl (fun r _ => id r)
  simp only [sum_add_distrib] at h
  have a := (ramp_bound n n 2 (by omega) (by omega)).1
  have b := (ramp_bound n n 6 (by omega) (by omega)).1
  have c := (ramp_bound n (2*n) 6 (by omega) (by omega)).1
  have d := (ramp_bound n n 8 (by omega) (by omega)).2
  have e := (ramp_bound n (3*n) 8 (by omega) (by omega)).2
  linarith

private theorem one_path {a b n r p : ℕ} (hp : span n r ≤ p) :
    a*tent n r ≤ a*(emissions a b n r p).card + (3*a+2*b)*(p-span n r)
                  + (if 0 < tent n r then 5*a else 0) := by
  by_cases ht : 0 < tent n r
  · rw [ite_eq_left ht]
    by_cases ha : a = 0
    · simp [ha]
    let H := a*((4*span n r-n)+4*(p-span n r)+4)+2*b*(p-span n r)
    let q := H/(2*a)
    have hs : Icc (q+1) (p-q-1) ⊆ emissions a b n r p := by
      intro j hj
      obtain ⟨l,r'⟩ := mem_Icc.mp hj
      apply mem_filter.mpr
      have w : j ≤ p := r'.trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
      refine ⟨mem_range.mpr (by omega),?_⟩
      change H < 2*a*min j (p-j)
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*a)).mp (by change q < _; omega)
    have he := card_le_card hs
    rw [Nat.card_Icc] at he
    have hu : p+1 ≤ (emissions a b n r p).card + 2*(q+1) := by omega
    have hw : 2*a*q ≤ H := Nat.mul_div_le _ _
    have hv : tent n r + (4*span n r-n) = span n r := by unfold tent at *; omega
    unfold H at hw
    linarith only [Nat.mul_le_mul_left a hu,hw,congrArg (fun i => a*i) hv,
      congrArg (fun i => a*i) (Nat.sub_add_cancel hp)]
  · rw [show tent n r = 0 by omega]
    simp

end DS
open DS
theorem double_send {a b n : ℕ} (p : ℕ → ℕ) (hp : ∀ r ≤ n/2, span n r ≤ p r) :
    a*(n*n) ≤ 12*(2*a*(∑ r ∈ range (n/2+1), (emissions a b n r (p r)).card) +
                   (6*a+4*b)*(∑ r ∈ range (n/2+1), (p r-span n r))) + a*(40*n+168) := by
  have h := Finset.sum_le_sum (s := radii n)
    (fun r hr => one_path (a:=a) (b:=b) (hp r (by have := mem_range.mp hr; omega)))
  simp only [sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, sum_const, smul_eq_mul] at h
  have j := Nat.mul_le_mul_left a (cardinal n)
  have x := Nat.mul_le_mul_left a (tents n)
  unfold active at j
  unfold radii at h j x
  linarith

#print axioms double_send
end CycleFill

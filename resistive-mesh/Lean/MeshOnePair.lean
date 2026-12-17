import MeshOneRecovery

/-! Two scalar outputs for one fault. The second weighting is the single
linear combination (weight₂ + weight₃/n)/2; no additional reading needed. -/
namespace Mesh.One
variable {n : ℕ} {e f : Branch n} {A B t₀ d u v : ℝ}

noncomputable def pack (n : ℕ) (p : Triple) : ℝ × ℝ :=
  (p.1, (p.2.1 + p.2.2 / n)/2)

noncomputable def sepPair (x y : ℝ × ℝ) := max |x.1-y.1| |x.2-y.2|

noncomputable def digit (e : Branch n) : ℝ :=
  if e.vert then (-Y e + X e/n)/2 else (X e + Y e/n)/2

theorem digit_bound (e : Branch n) : |digit e| ≤ 1/2 := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt e.hi
  have aux {u v : ℝ} (a : |u| ≤ 1/2) (b : |v| ≤ 1/2) :
      |(u+v/n)/2| ≤ 1/2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2), div_le_iff₀ (by norm_num)]
    have h : |v/n| ≤ |v| := by
      rw [abs_div, abs_of_pos e.pos, div_le_iff₀ e.pos]
      nlinarith [abs_nonneg v]
    linarith [abs_add_le u (v/n)]
  unfold digit
  split
  · exact aux (by rw [abs_neg]; exact Y_bound e) (X_bound e)
  · exact aux (X_bound e) (Y_bound e)

private theorem offset_range {i j : ℕ} (hi : i < n) (hj : j < n) :
    (i:ℝ)-j = 0 ∨ (1 ≤ |(i:ℝ)-j| ∧ |(i:ℝ)-j| ≤ (n:ℝ)-1) := by
  have h1 : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
  have h2 : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
  rcases lt_trichotomy i j with h|rfl|h
  · have ht : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    right
    rw [abs_of_neg (by linarith : (i:ℝ)-j < 0)]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i]
  · left
    simp
  · have ht : (j:ℝ)+1 ≤ i := by exact_mod_cast h
    right
    rw [abs_of_pos (by linarith : 0 < (i:ℝ)-j)]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j]

private theorem mixed_gap (hn : 0 < (n:ℝ))
    (hu : (n:ℝ)*u=0 ∨ (1 ≤ |(n:ℝ)*u| ∧ |(n:ℝ)*u| ≤ (n:ℝ)-1))
    (hv : (n:ℝ)*v=0 ∨ (1 ≤ |(n:ℝ)*v| ∧ |(n:ℝ)*v| ≤ (n:ℝ)-1))
    (hne : 1/(n:ℝ) ≤ |u| ∨ 1/(n:ℝ) ≤ |v|) :
    1/(2*(n:ℝ)^2) ≤ |(u+v/n)/2| := by
  have hk : 1 ≤ |(n:ℝ)*(n*u) + n*v| := by
    rcases hu with hu | hu
    · have hu' := (mul_eq_zero.mp hu).resolve_left hn.ne'
      rw [hu', mul_zero, mul_zero, zero_add, abs_mul, abs_of_pos hn]
      rcases hne with h|h
      · rw [hu',abs_zero] at h
        exact False.elim (not_lt_of_ge h (by positivity))
      · simpa only [mul_comm] using (div_le_iff₀ hn).mp h
    · have h1 := mul_le_mul_of_nonneg_left hu.1 hn.le
      have h2 : |(n:ℝ)*v| ≤ (n:ℝ)-1 := by
        rcases hv with hz|h
        · have h3 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from
              Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hn.ne'))
          rw [hz,abs_zero]
          linarith
        · exact h.2
      have h3 := abs_sub_le ((n:ℝ)*(n*u)+n*v) 0 ((n:ℝ)*v)
      rw [add_sub_cancel_right, abs_mul, abs_of_pos hn, sub_zero, zero_sub, abs_neg] at h3
      linarith
  rw [show (u+v/n)/2 = ((n:ℝ)*(n*u)+n*v)/(2*(n:ℝ)^2) by field_simp,
      abs_div, abs_of_pos (by positivity : 0 < 2*(n:ℝ)^2)]
  exact div_le_div_of_nonneg_right hk (by positivity)

theorem digit_gap (h : e ≠ f) (hv : e.vert = f.vert) :
    1/(2*(n:ℝ)^2) ≤ |digit e - digit f| := by
  obtain ⟨hh,ht⟩ := grid_offsets hv
  push_cast at hh ht
  have hx := offset_range e.hi f.hi
  have hy := offset_range e.hj f.hj
  rw [← hh] at hx
  rw [← ht] at hy
  cases hf : f.vert
  · simp only [digit,hv,hf,Bool.false_eq_true,ite_false]
    rw [show (X e + Y e/n)/2 - (X f + Y f/n)/2 =
         (X e-X f + (Y e-Y f)/n)/2 by ring]
    exact mixed_gap e.pos hx hy (grid_gap h hv)
  · simp only [digit,hv,hf,ite_true]
    rw [show (-Y e + X e/n)/2 - (-Y f + X f/n)/2 =
         (-(Y e-Y f) + (X e-X f)/n)/2 by ring]
    refine mixed_gap e.pos ?_ hx ?_
    · simpa only [mul_neg, neg_eq_zero, abs_neg] using hy
    · rw [abs_neg]
      exact (grid_gap h hv).symm

theorem pack_code (e : Branch n) (A : ℝ) :
    pack n (code e A) = (if e.vert then -A else A, A * digit e) := by
  cases h : e.vert <;> simp [pack, code, h, digit] <;> ring

private theorem pair_gap (hn : 0 < (n:ℝ))
    (ha : t₀/(4*(n:ℝ)^2) ≤ A) (ht : 0 < t₀)
    (hu : 1/(2*(n:ℝ)^2) ≤ |u-v|) (hv : |v| ≤ 1/2)
    (h : |A-B| ≤ d) (k : |A*u-B*v| ≤ d) : t₀/(12*(n:ℝ)^4) ≤ d := by
  have ha' : 0 < A := lt_of_lt_of_le (by positivity) ha
  have hk : |(A-B)*v| ≤ d * (1/2) := by
    rw [abs_mul]
    exact mul_le_mul h hv (abs_nonneg _) ((abs_nonneg _).trans h)
  have h1 := abs_sub_le (A*u-B*v) 0 ((A-B)*v)
  rw [sub_zero, zero_sub, abs_neg, show A*u-B*v-(A-B)*v=A*(u-v) by ring,
      abs_mul, abs_of_pos ha'] at h1
  have le : t₀/(4*(n:ℝ)^2) * (1/(2*(n:ℝ)^2)) ≤ 3*d/2 :=
    (mul_le_mul ha hu (by positivity) ha'.le).trans (by linarith)
  field_simp at le ⊢
  linarith

theorem pair_base (hn : 0 < (n:ℝ)) (ht : 0 < t₀)
    (ha : t₀/(4*(n:ℝ)^2) ≤ A) : t₀/(12*(n:ℝ)^4) ≤ A := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast
    (Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hn.ne'))
  apply le_trans _ ha
  apply div_le_div_of_nonneg_left ht.le (by positivity)
  have h2 : (1:ℝ) ≤ n^2 := by nlinarith
  nlinarith [sq_nonneg ((n:ℝ)^2-1)]

theorem pack_sep (h : e ≠ f) (ht : 0 < t₀)
    (ha : t₀/(4*(n:ℝ)^2) ≤ A) (hb : t₀/(4*(n:ℝ)^2) ≤ B) :
    t₀/(12*(n:ℝ)^4) ≤ sepPair (pack n (code e A)) (pack n (code f B)) := by
  rw [pack_code,pack_code]
  unfold sepPair
  by_cases hv : e.vert=f.vert
  · rw [hv]
    refine pair_gap e.pos ha ht (digit_gap h hv) (digit_bound f) ?_ (le_max_right _ _)
    apply le_trans _ (le_max_left _ _)
    cases f.vert <;> simp
    rw [show -A+B = -(A-B) by ring, abs_neg]
  · have hn := e.pos
    have h1 := pair_base hn ht ha
    have h2 : 0 < B := lt_of_lt_of_le (by positivity) hb
    apply le_trans _ (le_max_left _ _)
    rw [le_abs]
    cases he : e.vert <;> cases hf : f.vert <;>
        simp [he,hf] at hv ⊢ <;> first | left; linarith | right; linarith

theorem packed_states {τ σ : ℝ} {x y : Field}
    (hx : State e τ (grid n p₀) x) (hy : State f σ (grid n p₀) y)
    (hd : e ≠ f) (h₀ : 0 < t₀) (h1 : t₀ ≤ τ) (h2 : τ ≤ 1) (h3 : t₀ ≤ σ) (h4 : σ ≤ 1) :
    t₀/(12*(n:ℝ)^4) ≤ sepPair (pack n (observe n x)) (pack n (observe n y)) := by
  obtain ⟨r,hr⟩ := unit_solution e
  obtain ⟨s,hs⟩ := unit_solution f
  obtain ⟨ra,rb⟩ := resistance hr
  obtain ⟨sa,sb⟩ := resistance hs
  rw [output hx hr h2, output hy hs h4, read_eq, read_eq]
  exact pack_sep hd h₀ (amp_lower e.pos h₀ h1 h2 ra rb) (amp_lower f.pos h₀ h3 h4 sa sb)

theorem packed_healthy {τ : ℝ} {x y : Field}
    (hx : State e τ (grid n p₀) x) (hy : State f 0 (grid n p₀) y)
    (h₀ : 0 < t₀) (h1 : t₀ ≤ τ) (h2 : τ ≤ 1) :
    t₀/(12*(n:ℝ)^4) ≤ sepPair (pack n (observe n x)) (pack n (observe n y)) := by
  obtain ⟨r,hr⟩ := unit_solution e
  obtain ⟨ra,rb⟩ := resistance hr
  rw [output hx hr h2, read_eq, healthy_zero hy, pack_code]
  apply le_trans _ (le_max_left _ _)
  have h := (pair_base e.pos h₀ (amp_lower e.pos h₀ h1 h2 ra rb)).trans (le_abs_self _)
  cases e.vert <;> simpa [pack] using h

#print axioms Mesh.One.digit_gap
#print axioms Mesh.One.packed_states
#print axioms Mesh.One.packed_healthy
end Mesh.One

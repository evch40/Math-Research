import MeshOne

/-! Exact worst-case (coordinatewise) separation and a simple decoder.
The final theorems use different amplitudes independently on both supports. -/
namespace Mesh.One
variable {n : ℕ} {t₀ t ρ a b d u v A B ε : ℝ}

noncomputable def sep (p q : Triple) :=
  max |p.1 - q.1| (max |p.2.1 - q.2.1| |p.2.2 - q.2.2|)

/-- First component only, for healthy-vs-fault and for orientation. -/
theorem sep₀ (p q : Triple) : |p.1 - q.1| ≤ sep p q :=
  le_max_left _ _

theorem sep₁ (p q : Triple) : |p.2.1 - q.2.1| ≤ sep p q :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem sep₂ (p q : Triple) : |p.2.2 - q.2.2| ≤ sep p q :=
  (le_max_right _ _).trans (le_max_right _ _)

private theorem sep_bound (hn : 0 < (n : ℝ)) (hA : t₀/(4*(n:ℝ)^2) ≤ A)
    (h₀ : 0 < t₀) : t₀/(6*(n:ℝ)^3) ≤ A := by
  have h1 : (1 : ℝ) ≤ n := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hn.ne'))
  apply le_trans _ hA
  apply div_le_div_of_nonneg_left h₀.le (by positivity)
  nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr h1)]

private theorem close_prod (vsmall : |v| ≤ 1/2)
    (h : |A-B| ≤ d) (k : |A*u-B*v| ≤ d) :
    |A * (u-v)| ≤ 3*d/2 := by
  have hk : |(A-B)*v| ≤ d * (1/2) := by
    rw [abs_mul]
    exact mul_le_mul h vsmall (abs_nonneg _) ((abs_nonneg _).trans h)
  have ht := abs_sub_le (A*u-B*v) 0 ((A-B)*v)
  rw [sub_zero, zero_sub, abs_neg, show A*u-B*v-(A-B)*v=A*(u-v) by ring] at ht
  linarith

private theorem scalar_gap (hn : 0 < (n : ℝ)) (hA : t₀ / (4*(n:ℝ)^2) ≤ A)
    (h₀ : 0 < t₀) (hu : 1 / (n : ℝ) ≤ |u-v|) (hv : |v| ≤ 1/2)
    (h : |A-B| ≤ d) (k : |A*u-B*v| ≤ d) :
    t₀ / (6*(n:ℝ)^3) ≤ d := by
  have ha : 0 < A := lt_of_lt_of_le (by positivity) hA
  have ht := close_prod hv h k
  rw [abs_mul, abs_of_pos ha] at ht
  have le : t₀/(4*(n:ℝ)^2) * (1/n) ≤ 3*d/2 :=
    (mul_le_mul hA hu (by positivity) ha.le).trans ht
  field_simp at le ⊢
  linarith

theorem healthy (e : Branch n) (h₀ : 0 < t₀) (hA : t₀/(4*(n:ℝ)^2) ≤ A) :
    t₀/(6*(n:ℝ)^3) ≤ sep (code e A) (0,0,0) := by
  apply le_trans _ (sep₀ _ _)
  have h := (sep_bound e.pos hA h₀).trans (le_abs_self _)
  unfold code
  split <;> simpa using h

noncomputable def turn (p : Triple) : Triple := (-p.1, p.2.2, -p.2.1)

theorem turn_sep (p q : Triple) : sep (turn p) (turn q) = sep p q := by
  unfold turn sep
  simp only [neg_sub_neg, abs_sub_comm q.1 p.1, abs_sub_comm q.2.1 p.2.1]
  rw [max_comm |p.2.2 - q.2.2|]

theorem margin (e f : Branch n) (h : e ≠ f) (h₀ : 0 < t₀)
    (hA : t₀/(4*(n:ℝ)^2) ≤ A) (hB : t₀/(4*(n:ℝ)^2) ≤ B) :
    t₀/(6*(n:ℝ)^3) ≤ sep (code e A) (code f B) := by
  have hn := e.pos
  by_cases hv : e.vert = f.vert
  · have hs : sep (A,A*X e,A*Y e) (B,B*X f,B*Y f) = sep (code e A) (code f B) := by
      cases hf : f.vert
      · simp [code, hv, hf]
      · rw [← turn_sep (code e A)]
        simp [code, hv, hf, turn]
    rw [← hs]
    have hd := sep₀ (A,A*X e,A*Y e) (B,B*X f,B*Y f)
    have hx1 := sep₁ (A,A*X e,A*Y e) (B,B*X f,B*Y f)
    have hy1 := sep₂ (A,A*X e,A*Y e) (B,B*X f,B*Y f)
    rcases grid_gap h hv with hx|hy
    · exact scalar_gap hn hA h₀ hx (X_bound f) hd hx1
    · exact scalar_gap hn hA h₀ hy (Y_bound f) hd hy1
  · have h1 := sep_bound hn hA h₀
    have h2 : 0 < B := lt_of_lt_of_le (by positivity) hB
    apply le_trans _ (sep₀ _ _)
    rw [le_abs]
    rcases Bool.eq_false_or_eq_true e.vert with he | he <;>
      rcases Bool.eq_false_or_eq_true f.vert with hf | hf <;>
        simp [code, he, hf] at hv ⊢ <;> first | left; linarith | right; linarith

/-- Independent loss and resistance values at both edges. -/
theorem read_margin (e f : Branch n) (h : e ≠ f) (h₀ : 0 < t₀)
    {s σ : ℝ} (ht : t₀ ≤ t) (hu : t ≤ 1) (hr : 0 ≤ ρ) (hs : ρ ≤ 3/4)
    (ht' : t₀ ≤ s) (hu' : s ≤ 1) (hr' : 0 ≤ σ) (hs' : σ ≤ 3/4) :
    t₀/(6*(n:ℝ)^3) ≤ sep (read e t ρ) (read f s σ) := by
  rw [read_eq, read_eq]
  exact margin e f h h₀ (amp_lower e.pos h₀ ht hu hr hs) (amp_lower f.pos h₀ ht' hu' hr' hs')

#print axioms Mesh.One.read_margin
end Mesh.One

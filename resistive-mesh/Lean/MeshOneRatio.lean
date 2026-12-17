import MeshOneDecode
namespace Mesh.One
variable {n : ℕ} {t₀ t ρ a b d u v A B ε : ℝ}

private theorem ratio_bound (ha : ε < A) (hv : |u| ≤ 1/2)
    (h1 : |a-A| ≤ ε) (h2 : |b-A*u| ≤ ε) :
    |b / a - u| ≤ 3*ε/(2*(A-ε)) := by
  have he : 0 ≤ ε := (abs_nonneg _).trans h1
  have le : A-ε ≤ a := by linarith [(abs_le.mp h1).1]
  have ha' : 0 < a := lt_of_lt_of_le (sub_pos.mpr ha) le
  have he' : |(a-A)*u| ≤ ε * (1/2) := by
    rw [abs_mul]
    exact mul_le_mul h1 hv (abs_nonneg _) he
  have ht := abs_sub_le (b-A*u) 0 ((a-A)*u)
  rw [sub_zero, zero_sub, abs_neg, show b-A*u-(a-A)*u=b-a*u by ring] at ht
  have h : |b-a*u| ≤ 3*ε/2 := by linarith
  rw [div_sub' ha'.ne', abs_div, abs_of_pos ha', ← div_div]
  exact (div_le_div_of_nonneg_right h ha'.le).trans
    (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr ha) le)

/-- Ratios are evaluated only after the healthy test, so the measured
first component cannot vanish. Flip the vertical output back to horizontal. -/
noncomputable def align (p : Triple) : Triple := if p.1 < 0 then turn p else p
noncomputable def xhat (p : Triple) := (align p).2.1 / (align p).1
noncomputable def yhat (p : Triple) := (align p).2.2 / (align p).1

theorem orient (e : Branch n) {p : Triple}
    (ha : 2*ε < A) (h : sep p (code e A) ≤ ε) :
    ε < |p.1| ∧ (p.1 < 0 ↔ e.vert = true) ∧
    sep (align p) (A, A * X e, A * Y e) ≤ ε := by
  have h1 := (sep₀ _ _).trans h
  have he : 0 ≤ ε := (abs_nonneg _).trans h1
  cases hv : e.vert
  · simp [code, hv] at h1 h
    have t : ε < p.1 := by linarith [(abs_le.mp h1).1]
    have tt := he.trans t.le
    simpa [align, abs_of_nonneg tt, not_lt.mpr tt, hv] using And.intro t h
  · have ht := (turn_sep p (code e A)).trans_le h
    simp [code, hv, turn] at ht h1
    have t : p.1 < -ε := by linarith [(abs_le.mp h1).2]
    have tt : p.1 < 0 := by linarith
    simpa [align, tt, abs_of_neg tt, hv, turn] using
       And.intro (show ε < -p.1 by linarith) ht

theorem ratio_error (e : Branch n) {p : Triple}
    (ha : 2*ε < A) (h : sep p (code e A) ≤ ε) :
    |xhat p - X e| ≤ 3*ε/(2*(A-ε)) ∧ |yhat p - Y e| ≤ 3*ε/(2*(A-ε)) := by
  have h' := (orient e ha h).2.2
  have h0 := (sep₀ _ _).trans h'
  have he : 0 ≤ ε := (abs_nonneg _).trans h0
  have le : ε < A := by linarith
  exact ⟨ratio_bound le (X_bound e) h0 ((sep₁ _ _).trans h'),
    ratio_bound le (Y_bound e) h0 ((sep₂ _ _).trans h')⟩

theorem decode (e : Branch n) {p : Triple} (h₀ : 0 < t₀)
    (ht : t₀ ≤ t) (hu : t ≤ 1) (hr : 0 ≤ ρ) (hs : ρ ≤ 3/4)
    (he : ε < t₀/(4*(n:ℝ)^2*(3*n+1))) (h : sep p (read e t ρ) ≤ ε) :
    ε < |p.1| ∧ (p.1 < 0 ↔ e.vert = true) ∧
    |xhat p - X e| < 1/(2*n) ∧ |yhat p - Y e| < 1/(2*n) := by
  rw [read_eq] at h
  have hn := e.pos
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt e.hi
  have hε : 0 ≤ ε := (abs_nonneg _).trans ((sep₀ _ _).trans h)
  have th := amp_lower hn h₀ ht hu hr hs
  have ha : ε * (3*n+1) < amp n t ρ := by
    apply lt_of_lt_of_le _ th
    rw [← div_div] at he
    exact (lt_div_iff₀ (by positivity : 0 < 3*(n:ℝ)+1)).mp he
  have hh : 2*ε < amp n t ρ := by nlinarith
  have tt : 3*ε/(2*(amp n t ρ-ε)) < 1/(2*(n:ℝ)) := by
    rw [div_lt_div_iff₀ (by linarith) (by positivity)]
    linarith
  obtain ⟨a,b,_⟩ := orient e hh h
  obtain ⟨x,y⟩ := ratio_error e hh h
  exact ⟨a,b,x.trans_lt tt,y.trans_lt tt⟩

#print axioms Mesh.One.decode
end Mesh.One

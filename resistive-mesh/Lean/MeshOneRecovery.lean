import MeshOneBudget
import MeshOneStates
/-! Endpoints for the normalized three-output perimeter protocol.
Noise is imposed on the three real readings, not on the constituent voltages. -/
namespace Mesh.One
variable {n : ℕ} {p q r : Triple} {τ₀ ε τ : ℝ} {e f : Branch n} {v : Field}

/-- An exact fit within the deterministic error box. -/
def Fits (τ₀ ε : ℝ) (p : Triple) (e : Branch n) :=
  ∃ τ : ℝ, τ₀ ≤ τ ∧ τ ≤ 1 ∧
    ∃ v, State e τ (grid n p₀) v ∧ sep p (observe n v) ≤ ε

/-- Simple arithmetic decoder: sign, undo the orientation, and round
to the midpoint grid. Does not fit a loss parameter. -/
def Rounded (ε : ℝ) (p : Triple) (e : Branch n) :=
  ε < |p.1| ∧ (p.1 < 0 ↔ e.vert = true) ∧
  |xhat p - X e| < 1/(2*n) ∧ |yhat p - Y e| < 1/(2*n)

private theorem common_box (hp : sep p q ≤ ε) (hp' : sep p r ≤ ε) :
    sep q r ≤ 2 * ε := by
  have f {a b c : ℝ} (ha : |a-b| ≤ ε) (hb : |a-c| ≤ ε) : |b-c| ≤ 2 * ε := by
    linarith [abs_sub_le b a c, abs_sub_comm a b]
  exact max_le (f ((sep₀ _ _).trans hp) ((sep₀ _ _).trans hp'))
    (max_le (f ((sep₁ _ _).trans hp) ((sep₁ _ _).trans hp'))
      (f ((sep₂ _ _).trans hp) ((sep₂ _ _).trans hp')))

private theorem below (hn : 0 < (n:ℝ)) (he : ε < τ₀/(12*(n:ℝ)^3)) :
    2*ε < τ₀/(6*(n:ℝ)^3) := by
  field_simp at he ⊢
  linarith

/-- At half the proved separation, strict inequality suffices: no noisy
point admits two different faulty supports or a faulty and healthy support. -/
theorem fit_unique (h₀ : 0 < τ₀) (he : ε < τ₀/(12*(n:ℝ)^3))
    (hf : Fits τ₀ ε p e) :
    ε < sep p (0,0,0) ∧ ∀ f : Branch n, Fits τ₀ ε p f → f=e := by
  obtain ⟨t,ht,ht',u,hu,du⟩ := hf
  have hd := below e.pos he
  constructor
  · by_contra! hh
    obtain ⟨w,hw⟩ := solvable e (τ:=0) zero_le_one (grid n p₀)
    have g := state_healthy_gap hu hw h₀ ht ht'
    rw [healthy_zero hw] at g
    exact (not_le_of_gt hd) (g.trans (common_box du hh))
  · rintro f ⟨s,hs,hs',w,hw,dw⟩
    by_contra h
    exact (not_le_of_gt hd) ((state_gap hw hu h h₀ hs hs' ht ht').trans
      (common_box dw du))

private theorem same_midpoint {x y z : ℝ} (hn : 0 < (n:ℝ))
    (hx : |z-x| < 1/(2*n)) (hy : |z-y| < 1/(2*n)) :
    |x-y| < 1/(n:ℝ) := by
  have eq : 1/ (n:ℝ) = 1/(2*n) + 1/(2*n) := by field_simp; ring
  rw [eq]
  rw [abs_sub_comm z x] at hx
  exact (abs_sub_le _ z _).trans_lt (add_lt_add hx hy)

theorem rounded_unique (he : Rounded ε p e) (hf : Rounded ε p f) : f=e := by
  have ho : f.vert=e.vert := by
    have h := hf.2.1.symm.trans he.2.1
    cases a : f.vert <;> cases b : e.vert <;> simp_all
  by_contra h
  rcases grid_gap h ho with hx|hy
  · exact (not_lt_of_ge hx) (same_midpoint e.pos hf.2.2.1 he.2.2.1)
  · exact (not_lt_of_ge hy) (same_midpoint e.pos hf.2.2.2 he.2.2.2)

theorem recovery (hv : State e τ (grid n p₀) v)
    (h₀ : 0 < τ₀) (h1 : τ₀ ≤ τ) (h2 : τ ≤ 1)
    (he : ε < τ₀/(4*(n:ℝ)^2*(3*n+1))) (h : sep p (observe n v) ≤ ε) :
    ∀ f : Branch n, Rounded ε p f ↔ f=e := by
  have ha : Rounded ε p e := state_decode hv h₀ h1 h2 he h
  intro f
  exact ⟨rounded_unique ha, fun heq => heq.symm ▸ ha⟩

theorem healthy_test (hv : State e 0 (grid n p₀) v)
    (h : sep p (observe n v) ≤ ε) : |p.1| ≤ ε ∧ ∀ f : Branch n, ¬Rounded ε p f := by
  have h1 := (sep₀ _ _).trans h
  rw [healthy_zero hv] at h1
  have hr : |p.1| ≤ ε := by simpa using h1
  exact ⟨hr,fun _ h' => (not_lt_of_ge hr) h'.1⟩

#print axioms Mesh.One.all_perimeter
#print axioms Mesh.One.solvable
#print axioms Mesh.One.state_gap
#print axioms Mesh.One.fit_unique
#print axioms Mesh.One.recovery
#print axioms Mesh.One.healthy_test
end Mesh.One

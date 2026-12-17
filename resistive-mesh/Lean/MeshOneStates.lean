import MeshOneNull
import MeshOneProject
import MeshOneRatio
/-! End-to-end Kirchhoff identities and deterministic separation for the
one-drive square. Includes existence and independence of voltage gauge. -/
namespace Mesh.One
variable {n : ℕ} {v w : Field} {τ σ τ₀ ε : ℝ} {e f : Branch n}

theorem lap_axpy (x y : Field) (a : ℝ) {i j : ℕ} (hi : i<n) (hj : j<n) :
    lap n (axpy x a y) i j = lap n x i j + a * lap n y i j := by
  have h := form_lin n (point i j) x a y
  unfold form at h
  rw [dot_comm, dot_point _ hi hj, dot_comm, dot_point _ hi hj, dot_comm,
      dot_point _ hi hj] at h
  exact h

theorem safe (hw : Dipole e w) (ht : τ ≤ 1) : 0 < 1 - τ * drop e w := by
  obtain ⟨hl,hu⟩ := resistance hw
  linarith [mul_le_mul_of_nonneg_right ht hl]

/-- A solution at every allowed loss, including total erasure. -/
theorem solvable (e : Branch n) (ht : τ ≤ 1) (u : Field) : ∃ v, State e τ u v := by
  obtain ⟨w,hw⟩ := unit_solution e
  have hd := (safe hw ht).ne'
  let c := (τ * (drop e u / 2)) / (1 - τ * drop e w)
  let v := axpy (axpy u (-1/2) u) c w
  have hc : c = τ * drop e v := by
    have h1 : c * (1 - τ * drop e w) = τ * (drop e u / 2) := div_mul_cancel₀ _ hd
    have h2 : drop e v = drop e u / 2 + c * drop e w := by
      unfold v drop axpy
      ring
    rw [h2]
    linarith
  refine ⟨v, ?_⟩
  intro i j hi hj
  rw [← hc]
  unfold v
  rw [lap_axpy _ _ _ hi hj, lap_axpy _ _ _ hi hj, hw i j hi hj]
  ring

theorem output (hv : State e τ (grid n p₀) v) (hw : Dipole e w) (ht : τ ≤ 1) :
    observe n v = read e τ (drop e w) := by
  rw [physical_read hv hw (safe hw ht).ne', read_eq]

theorem output_unique (hv : State e τ (grid n p₀) v)
    (hw : State e τ (grid n p₀) w) (ht : τ ≤ 1) :
    observe n v = observe n w := by
  obtain ⟨u,hu⟩ := unit_solution e
  rw [output hv hu ht, output hw hu ht]

theorem healthy_zero (hv : State e 0 (grid n p₀) v) : observe n v = (0,0,0) := by
  obtain ⟨u,hu⟩ := unit_solution e
  rw [output hv hu zero_le_one]
  simp [read]

theorem state_gap (hv : State e τ (grid n p₀) v)
    (hw : State f σ (grid n p₀) w) (hd : e ≠ f)
    (h₀ : 0 < τ₀) (h1 : τ₀ ≤ τ) (h2 : τ ≤ 1) (h3 : τ₀ ≤ σ) (h4 : σ ≤ 1) :
    τ₀/(6*(n:ℝ)^3) ≤ sep (observe n v) (observe n w) := by
  obtain ⟨u,hu⟩ := unit_solution e
  obtain ⟨z,hz⟩ := unit_solution f
  obtain ⟨ua,ub⟩ := resistance hu
  obtain ⟨za,zb⟩ := resistance hz
  rw [output hv hu h2, output hw hz h4]
  exact read_margin e f hd h₀ h1 h2 ua ub h3 h4 za zb

theorem state_healthy_gap (hv : State e τ (grid n p₀) v)
    (hw : State f 0 (grid n p₀) w) (h₀ : 0 < τ₀) (h1 : τ₀ ≤ τ) (h2 : τ ≤ 1) :
    τ₀/(6*(n:ℝ)^3) ≤ sep (observe n v) (observe n w) := by
  obtain ⟨u,hu⟩ := unit_solution e
  obtain ⟨ua,ub⟩ := resistance hu
  rw [output hv hu h2, read_eq, healthy_zero hw]
  exact healthy e h₀ (amp_lower e.pos h₀ h1 h2 ua ub)

theorem state_decode (hv : State e τ (grid n p₀) v) {p : Triple}
    (h₀ : 0 < τ₀) (h1 : τ₀ ≤ τ) (h2 : τ ≤ 1)
    (he : ε < τ₀/(4*(n:ℝ)^2*(3*n+1))) (h : sep p (observe n v) ≤ ε) :
    ε < |p.1| ∧ (p.1 < 0 ↔ e.vert = true) ∧
    |xhat p - X e| < 1/(2*n) ∧ |yhat p - Y e| < 1/(2*n) := by
  obtain ⟨u,hu⟩ := unit_solution e
  obtain ⟨ua,ub⟩ := resistance hu
  rw [output hv hu h2] at h
  exact decode e h₀ h1 h2 ua ub he h

#print axioms Mesh.One.solvable
#print axioms Mesh.One.output_unique
#print axioms Mesh.One.state_healthy_gap
#print axioms Mesh.One.state_gap
#print axioms Mesh.One.state_decode
end Mesh.One

import MeshOneEnergy

/-! Finite-dimensional Riesz representation in a possibly degenerate
energy form. The direct orthogonalization avoids choosing a gauge. -/
namespace Mesh.One
open Finset

def axpy (u : Field) (a : ℝ) (v : Field) : Field := fun i j => u i j + a*v i j

def Linear (F : Field → ℝ) := ∀ u a v, F (axpy u a v) = F u + a * F v

private def span {I : Type} (B : I → Field) (S : Finset I) (v : Field) :=
  ∀ F : Field → ℝ, Linear F → (∀ i ∈ S, F (B i) = 0) → F v = 0

private theorem projection {I : Type} (B : I → Field) (S : Finset I)
    (K : Field → Field → ℝ) (sym : ∀ u v, K u v = K v u)
    (lin : ∀ u, Linear (K u)) (zero : ∀ u, K u u = 0 → ∀ v, K u v = 0) :
    ∀ F : Field → ℝ, Linear F → (∀ u, K u u = 0 → F u = 0) →
      ∃ v, span B S v ∧ ∀ i ∈ S, K v (B i) = F (B i) := by
  classical
  induction S using Finset.induction with
  | empty =>
    intro F _ _
    refine ⟨axpy (fun _ _ => 0) (-1) (fun _ _ => 0), ?_, by simp⟩
    intro G hg _
    rw [hg]
    ring
  | @insert i S _ ih =>
    intro F hf hz
    obtain ⟨v,hv,vs⟩ := ih F hf hz
    obtain ⟨z,hz',zs⟩ := ih (K (B i)) (lin _)
      (fun u hu => (sym _ _).trans (zero u hu _))
    let q := axpy (B i) (-1) z
    have qs (j : I) (hj : j ∈ S) : K q (B j) = 0 := by
      rw [sym]
      unfold q
      rw [lin, sym (B j) (B i), sym (B j) z, zs j hj]
      ring
    have qz := hz' (K q) (lin q) qs
    have qv := hv (K q) (lin q) qs
    have qq : K q q = K q (B i) := by
      nth_rw 2 [show q = axpy (B i) (-1) z by rfl]
      rw [lin, qz]
      ring
    have coeff : ∃ a, K v (B i) + a * K q (B i) = F (B i) := by
      by_cases hq : K q (B i) = 0
      · have fq := hz q (qq.trans hq)
        have zv := hz' (fun u => K v u - F u)
          (by intro u a w; dsimp; rw [lin, hf]; ring)
          (by intro j hj; exact sub_eq_zero.mpr (vs j hj))
        have vq := (sym v q).trans qv
        unfold q at fq vq
        rw [hf] at fq
        rw [lin] at vq
        change K v z - F z = 0 at zv
        exact ⟨0, by linarith⟩
      · exact ⟨(F (B i)-K v (B i))/K q (B i), by field_simp; ring⟩
    obtain ⟨a,ha⟩ := coeff
    refine ⟨axpy v a q, ?_, ?_⟩
    · intro G hg hg'
      have ht (j : I) (hj : j ∈ S) := hg' j (mem_insert_of_mem hj)
      unfold q
      rw [hg, hg, hv G hg ht, hz' G hg ht, hg' i (mem_insert_self i S)]
      ring
    · intro j hj
      rw [sym, lin, sym (B j) v, sym (B j) q]
      rcases mem_insert.mp hj with rfl|hj
      · exact ha
      · rw [vs _ hj, qs _ hj]
        ring

noncomputable def form (n : ℕ) (u v : Field) := dot n u (lap n v)

theorem form_sym (n : ℕ) : ∀ u v, form n u v = form n v u := green n

theorem form_lin (n : ℕ) (u : Field) : Linear (form n u) := by
  intro v a w
  unfold form
  rw [green, dot_comm n (axpy v a w)]
  unfold axpy
  rw [dot_add, dot_scale, dot_comm n _ v,
    dot_comm n _ w, green n v, green n w]

theorem form_nonneg (n : ℕ) (u : Field) : 0 ≤ form n u u := by
  have aux (v : Field) : 0 ≤ axisCost n v :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  change 0 ≤ energy n u
  rw [energy_eq]
  exact add_nonneg (aux u) (aux _)

theorem form_zero (n : ℕ) (u : Field) (hu : form n u u = 0) (v : Field) :
    form n u v = 0 := by
  let b := form n u v
  let c := form n v v
  have h := form_nonneg n (axpy v (-((c+1)/(2*b))) u)
  rw [form_lin, form_sym n _ v, form_lin, form_sym n (axpy _ _ _) u, form_lin, hu] at h
  change 0 ≤ c + -((c+1)/(2*b))*form n v u + -((c+1)/(2*b))*(b + -((c+1)/(2*b))*0) at h
  rw [form_sym n v u] at h
  by_contra hb
  have hb' : b ≠ 0 := hb
  have eq : -((c+1)/(2*b)) * b = -(c+1)/2 := by field_simp
  unfold b at eq h
  rw [mul_zero, add_zero, eq] at h
  linarith

/-- An intact unit-current solution exists for every horizontal or vertical
branch on the square. No grounding or matrix-inverse assumptions. -/
theorem unit_solution {n : ℕ} (e : Branch n) : ∃ v, Dipole e v := by
  let I := ℕ × ℕ
  let S : Finset I := (range n) ×ˢ (range n)
  let B : I → Field := fun p => point p.1 p.2
  have hd : Linear (drop e) := by
    intro u a v
    unfold drop axpy
    ring
  have h0 (u : Field) (hu : form n u u = 0) : drop e u = 0 := by
    have h := drop_energy e u
    change energy n u = 0 at hu
    nlinarith
  obtain ⟨v,_,hv⟩ := projection B S (form n) (form_sym _) (form_lin _) (form_zero _) (drop e) hd h0
  refine ⟨v, ?_⟩
  intro i j hi hj
  have h := hv (i,j) (mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr hj⟩)
  change dot n v (lap n (point i j)) = drop e (point i j) at h
  rw [green, dot_comm, dot_point _ hi hj, ← dot_bond, dot_comm, dot_point _ hi hj] at h
  exact h

#print axioms Mesh.One.unit_solution
end Mesh.One

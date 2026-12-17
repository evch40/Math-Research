import MeshOneKirchhoff

/-! An edge and its three-step parallel shunt.  Works directly without
choosing a grounding vertex or assuming that every source is solvable. -/
namespace Mesh.One
open Finset
variable {n : ℕ} {v : Field}

noncomputable def rowCost (n : ℕ) (f : ℕ → ℝ) :=
  ∑ j ∈ range (n-1), (jump n f j)^2
noncomputable def axisCost (n : ℕ) (v : Field) :=
  ∑ i ∈ range n, rowCost n (v i)
noncomputable def energy (n : ℕ) (v : Field) := dot n v (lap n v)

theorem cost_eq (n : ℕ) (v : Field) :
    dot n v (fun i => line n (v i)) = axisCost n v := by
  unfold dot total axisCost
  refine sum_congr rfl fun i _ => ?_
  cases n with
  | zero => simp [rowCost]
  | succ m =>
    rw [parts, show jump (m+1) (v i) m = 0 by simp [jump]]
    simp [rowCost, sq]

theorem energy_eq (n : ℕ) (v : Field) :
    energy n v = axisCost n v + axisCost n (tr v) := by
  unfold energy lap
  rw [dot_add, cost_eq]
  congr 1
  exact (dot_tr n (tr v) (fun i => line n (tr v i))).trans (cost_eq _ _)

theorem energy_tr (n : ℕ) (v : Field) : energy n (tr v) = energy n v := by
  rw [energy_eq, energy_eq, add_comm]
  rfl

private theorem axis_pair (n : ℕ) (v : Field) (i k : ℕ)
    (hi : i<n) (hk : k<n) (hne : i ≠ k) :
    rowCost n (v i) + rowCost n (v k) ≤ axisCost n v := by
  have hz (j : ℕ) : 0 ≤ rowCost n (v j) := sum_nonneg fun _ _ => sq_nonneg _
  have hki : k ∈ (range n).erase i := mem_erase.mpr ⟨hne.symm, mem_range.mpr hk⟩
  unfold axisCost
  rw [← add_sum_erase _ _ (mem_range.mpr hi)]
  exact add_le_add le_rfl (single_le_sum (f := fun j => rowCost n (v j)) (fun j _ => hz j) hki)

private theorem line_one (f : ℕ → ℝ) {j : ℕ} (hj : j+1 < n) :
    (f (j+1) - f j)^2 ≤ rowCost n f := by
  have h : j ∈ range (n-1) := mem_range.mpr (by omega)
  have h1 := single_le_sum (f := fun j => (jump n f j)^2) (fun _ _ => sq_nonneg _) h
  simpa [rowCost, jump, hj] using h1

private theorem line_either (f : ℕ → ℝ) {i k : ℕ}
    (hi : i<n) (hk : k<n) (h : i+1=k ∨ k+1=i) :
    (f k - f i)^2 ≤ rowCost n f := by
  rcases h with rfl|rfl
  · exact line_one f hk
  · rw [← neg_sub (f (k+1)), neg_sq]
    exact line_one f hi

private theorem shunt (v : Field) {i j : ℕ} (hi : i<n) (hj : j+1<n) :
    4 * (v i (j+1) - v i j)^2 ≤ 3 * energy n v := by
  obtain ⟨k,hk,hn⟩ : ∃ k:ℕ, k<n ∧ (i+1=k ∨ k+1=i) := by
    by_cases h : i=0
    · exact ⟨1, by omega, Or.inl (by omega)⟩
    · exact ⟨i-1, by omega, Or.inr (by omega)⟩
  have hc := (add_le_add (line_one (v i) hj) (line_one (v k) hj)).trans
    (axis_pair n v i k hi hk (by omega))
  have hd := (add_le_add (line_either (tr v j) hi hk hn)
    (line_either (tr v (j+1)) hi hk hn)).trans
    (axis_pair n (tr v) j (j+1) (by omega) hj (by omega))
  unfold tr at hd
  rw [energy_eq]
  unfold tr
  linarith [sq_nonneg ((v k j - v i j) - (v k (j+1) - v k j)),
            sq_nonneg ((v k (j+1) - v k j) - (v i (j+1) - v k (j+1))),
            sq_nonneg ((v k j - v i j) - (v i (j+1) - v k (j+1)))]

theorem drop_energy (e : Branch n) (v : Field) :
    4 * (drop e v)^2 ≤ 3 * energy n v := by
  have hup := e.up
  cases hv : e.vert
  · rw [← energy_tr n v]
    simpa [drop, headX, headY, hv, tr] using
      (shunt (tr v) e.hj (j := e.i) (by simpa [hv] using hup))
  · simpa [drop, headX, headY, hv] using
      (shunt v e.hi (j := e.j) (by simpa [hv] using hup))

theorem resistance {e : Branch n} (h : Dipole e v) :
    0 ≤ drop e v ∧ drop e v ≤ 3/4 := by
  have ht := drop_energy e v
  rw [energy, dot_congr v h, dot_bond] at ht
  constructor
  · nlinarith [sq_nonneg (drop e v)]
  · by_contra! hh
    nlinarith

#print axioms Mesh.One.drop_energy
#print axioms Mesh.One.resistance
end Mesh.One

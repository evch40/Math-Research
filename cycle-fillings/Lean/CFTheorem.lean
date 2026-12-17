import CFPath
import CFRoute
import CFDoubleRank
import CFDoubleCount
import CFDoubleTotal

/-! Two-sided charging over all sphere paths gives the coefficient
(14 − √2)/96, stated without irrational arithmetic. -/
open Finset
open scoped Classical
namespace CycleFill
variable {n : ℕ} [NeZero n] {V : Type*} [Fintype V] {G : Metric n V}

namespace Metric.System
variable (P : G.System)

theorem routed {a b : ℕ} (hn : 3 ≤ n) (ha : 1 ≤ a)
    (hb : 2*a ≤ 3*b) (hba : b ≤ a) : P.Routing a b := by
  intro t r j σ u opp hr hj hu
  let y := receiver t r σ u opp
  let s := G.d (G.c y) (P.f t r j)
  have k := double_rank hn ha hb hba hr (P.valid t r hr) hj
    (G.slot t _ hu) (σ:=σ) (opp:=opp) (Y:=y) rfl (s:=s) rfl
  refine ⟨k.1, ?_⟩
  change P.f t r j ∈ P.permit a b y
  apply mem_union.mpr
  by_cases hs : s ≤ n/2
  · right
    refine mem_biUnion.mpr ⟨s,mem_range.mpr (Nat.lt_succ_of_le hs),?_⟩
    apply mem_union.mpr
    by_cases hv : P.f t r j ∈ P.inside y s
    · left
      obtain ⟨i,hi,he⟩ := mem_image.mp hv
      obtain ⟨τ,positive,bound⟩ := k.2 hs (P.valid y s hs)
        (Nat.le_of_lt_succ (mem_range.mp hi)) he
      refine mem_image.mpr ⟨i, ?_, he⟩
      have eo : decide (n < 4*s) = opp := by
        have hh := k.1
        cases opp <;> simp at hh ⊢ <;> exact hh
      unfold ranks
      rw [eo]
      apply mem_union.mpr
      cases τ
      · right
        apply mem_filter.mpr
        refine ⟨hi,?_⟩
        cases opp <;> simp [extra] at positive bound ⊢ <;> exact ⟨positive,bound⟩
      · left
        apply mem_filter.mpr
        refine ⟨hi,?_⟩
        cases opp <;> simp [extra] at positive bound ⊢ <;> exact ⟨positive,bound⟩
    · exact Or.inr (mem_sdiff.mpr ⟨mem_sphere.mpr rfl,hv⟩)
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _,Nat.lt_of_not_ge hs⟩)

theorem send_sum (a b : ℕ) (t : ZMod n) :
    a*(n*n) ≤ 12*(2*a*(∑ r ∈ range (n/2+1), #(emissions a b n r (P.p t r))) +
      (6*a+4*b)*(Fintype.card V-baseline n)) + a*(40*n+168) := by
  refine (double_send (a:=a) (b:=b) (P.p t) (fun r h => (P.valid t r h).len h)).trans ?_
  have z : (∑ r ∈ range (n/2+1), (P.p t r-span n r)) ≤ Fintype.card V-baseline n := by
    have := P.budget t
    rw [sum_add_distrib] at this
    unfold extra at this
    omega
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ z) _)) _

set_option maxHeartbeats 500000 in
theorem combined (P : G.System) (hn : 3 ≤ n) (a b : ℕ) (ha : 1 ≤ a)
    (hb : 2*a ≤ 3*b) (hba : b ≤ a) :
    a*b*(n*n) ≤ 12*((8*a*b+4*b*b+2*a*a)*(Fintype.card V-baseline n) +
      a*(3*b+2*a)*(n/2+1)) + a*b*(40*n+168) := by
  have R := route_budget hn (P.routed hn ha hb hba) (by omega)
  have S := sum_le_sum (s:=(univ : Finset (ZMod n))) (fun t _ => P.send_sum a b t)
  simp only [sum_add_distrib,← Finset.mul_sum,sum_const,smul_eq_mul,
    Finset.card_univ,ZMod.card] at S
  apply le_of_mul_le_mul_left _ (show 0 < n by omega)
  let A := ∑ t, ∑ r ∈ range (n/2+1), #(emissions a b n r (P.p t r))
  let E := Fintype.card V-baseline n
  calc
    n*(a*b*(n*n)) = b*(a*(n*(n*n))) := by ring
    _ ≤ b*(12*(2*a*A + (6*a+4*b)*(n*E))+a*(40*(n*n)+n*168)) := Nat.mul_le_mul_left b S
    _ = 12*a*(b*(2*A)) + (12*b*(6*a+4*b)*n*E + b*n*a*(40*n+168)) := by
      dsimp [A,E]
      ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left (12*a) R) _
    _ = _ := by dsimp [E]; ring

theorem vertex_bound (hn : 3 ≤ n) (P : G.System) :
    (14*(n*n)-96*Fintype.card V)^2 ≤ 2*(n*n)^2 := by
  have hm : baseline n ≤ Fintype.card V := by
    have := P.budget 0
    omega
  have hl := baseline_lb n
  exact double_algebra (by omega) (P.combined hn) hm hl

end Metric.System

/-- An isometric cycle with an abstract mod-two filling needs at least
(14 − √2)n²/96 vertices. Subtraction in ℕ takes the positive part. -/
theorem isometric_vertices (hn : 3 ≤ n) (G : Metric n V) (K : Faces G) :
    (14*(n*n)-96*Fintype.card V)^2 ≤ 2*(n*n)^2 := by
  obtain ⟨P⟩ := Metric.system_exists K
  exact Metric.System.vertex_bound hn P

#print axioms Metric.System.vertex_bound
#print axioms isometric_vertices
end CycleFill

import CFCount
import CFBins

/-! A counting estimate at each receiving centre.
The permitted end ranks depend only on its own sphere, not the sender. -/
open Finset
open scoped Classical
namespace CycleFill
def endRanks (p k b : ℕ) (rev : Bool) : Finset ℕ :=
  (range (p+1)).filter (fun i =>
      0 < (if rev then p-i else i) ∧ b*(if rev then p-i else i) ≤ k)

theorem endRanks_count (p k : ℕ) {b : ℕ} (hb : 0<b) (rev : Bool) :
    b*#(endRanks p k b rev) ≤ k := by
  rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le hb]
  conv_rhs => rw [← card_range (k/b)]
  apply card_le_card_of_injOn (fun i => (if rev then p-i else i)-1)
  · intro i hi
    obtain ⟨_,hu,he⟩ := mem_filter.mp hi
    have h : (if rev then p-i else i) ≤ k/b := (Nat.le_div_iff_mul_le hb).mpr (by rw [Nat.mul_comm]; exact he)
    exact mem_range.mpr (by dsimp; omega)
  · intro i hi j hj e
    have h := mem_filter.mp hi
    have h' := mem_filter.mp hj
    simp only [mem_range] at h h'
    dsimp at e
    cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at h h' e <;> omega

variable {n : ℕ} [NeZero n] {V : Type*} [Fintype V] {G : Metric n V}
namespace Metric.System
variable (P : G.System)
def ranks (a b : ℕ) (t : ZMod n) (r : ℕ) :=
  endRanks (P.p t r) ((a+b)*P.extra t r+b) b (decide (n<4*r)) ∪
  endRanks (P.p t r) ((a+b)*P.extra t r+2*(a+b)) b (!(decide (n<4*r)))

omit [Fintype V] in
theorem ranks_count (a : ℕ) {b : ℕ} (hb : 0<b) (t : ZMod n) (r : ℕ) :
    b*#(P.ranks a b t r) ≤ 2*(a+b)*P.extra t r + (3*b+2*a) := by
  unfold ranks
  refine (Nat.mul_le_mul_left _ (card_union_le _ _)).trans ?_
  rw [Nat.mul_add]
  have u := endRanks_count (P.p t r) ((a+b)*P.extra t r+b) hb (decide (n<4*r))
  have w := endRanks_count (P.p t r) ((a+b)*P.extra t r+2*(a+b)) hb (!(decide (n<4*r)))
  exact (Nat.add_le_add u w).trans (by apply le_of_eq; ring)

noncomputable def inside (t : ZMod n) (r : ℕ) :=
    (range (P.p t r + 1)).image (P.f t r)

omit [Fintype V] in
theorem inside_size (t : ZMod n) {r : ℕ} (h : r≤n/2) :
    #(P.inside t r) = P.p t r + 1 := by
  unfold inside
  rw [card_image_of_injOn,card_range]
  intro i hi j hj e
  exact (P.valid _ _ h).inj i j (Nat.le_of_lt_succ (mem_range.mp hi))
    (Nat.le_of_lt_succ (mem_range.mp hj)) e

theorem inside_sub (t : ZMod n) {r : ℕ} (h : r≤n/2) :
    P.inside t r ⊆ G.sphere t r := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  exact mem_sphere.mpr ((P.valid _ _ h).radial i (Nat.le_of_lt_succ (mem_range.mp hi)))

noncomputable def allowed (a b : ℕ) (t : ZMod n) (r : ℕ) : Finset V :=
  (P.ranks a b t r).image (P.f t r) ∪ (G.sphere t r \ P.inside t r)

theorem allowed_count (a : ℕ) {b : ℕ} (hb : 0<b) (t : ZMod n) {r : ℕ} (h : r≤n/2) :
    b*#(P.allowed a b t r) ≤ 2*(a+b)*(P.extra t r+P.off t r) + (3*b+2*a) := by
  unfold allowed
  refine (Nat.mul_le_mul_left _ (card_union_le _ _)).trans ?_
  rw [Nat.mul_add,card_sdiff_of_subset (P.inside_sub t h),P.inside_size t h]
  have h1 := (Nat.mul_le_mul_left b (card_image_le (s:=P.ranks a b t r) (f:=P.f t r))).trans
    (P.ranks_count a hb t r)
  have h2 := Nat.mul_le_mul_right (P.off t r) (show b≤2*(a+b) by omega)
  apply (Nat.add_le_add h1 h2).trans
  apply le_of_eq
  ring

noncomputable def permit (a b : ℕ) (t : ZMod n) : Finset V :=
    G.far t ∪ (range (n/2+1)).biUnion (P.allowed a b t)

theorem permit_count (a : ℕ) {b : ℕ} (hb : 0<b) (t : ZMod n) :
    b*#(P.permit a b t) ≤
     2*(a+b)*(Fintype.card V-baseline n) + (3*b+2*a)*(n/2+1) := by
  have h0 : Fintype.card V-baseline n =
      (∑ r ∈ range (n/2+1), (P.extra t r + P.off t r)) + #(G.far t) := by
    have := P.budget t
    omega
  have hs := sum_le_sum (s:=range (n/2+1))
    (fun r hr => P.allowed_count a hb t (r:=r) (Nat.le_of_lt_succ (mem_range.mp hr)))
  simp only [sum_add_distrib,← Finset.mul_sum,sum_const,smul_eq_mul,card_range] at hs
  unfold permit
  refine (Nat.mul_le_mul_left _ (card_union_le _ _)).trans ?_
  rw [Nat.mul_add,h0,sum_add_distrib]
  have h1 := (Nat.mul_le_mul_left b (card_biUnion_le (s:=range (n/2+1))
    (t:=P.allowed a b t))).trans hs
  refine (Nat.add_le_add (Nat.mul_le_mul_right _ (show b ≤ 2*(a+b) by omega)) h1).trans ?_
  apply le_of_eq
  ring

#print axioms permit_count
end Metric.System
end CycleFill

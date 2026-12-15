import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The third deletion coefficient for cubic cores

An auxiliary formalization for "Uniform reliability at corank seven and the first loss of optimality".
Evyavan Choudhary, Georgia Institute of Technology.
ChatGPT 6.3 Astra was used in the development of this research.

We prove a discrete extremal inequality for weighted cubic stars, and apply
it to the third squarefree deletion polynomial on eighteen edges. The
hypotheses are explicit incidence and forbidden-set conditions; this
file does not formalize the other coefficients or the finite search.
-/

namespace CorankSeven

/-- Twelve times the penalty attached to a star. -/
def penalty (m a b c : ℤ) : ℤ :=
  3 * m * (a ^ 2 + b ^ 2 + c ^ 2) - 2 * (a ^ 3 + b ^ 3 + c ^ 3) + 12 * a * b * c

/-- Penalty of an integer-balanced triple with prescribed sum. -/
def low (m s : ℤ) : ℤ :=
  let h := s / 3
  if s % 3 = 0 then penalty m h h h
  else if s % 3 = 1 then penalty m (h+1) h h
  else penalty m (h+1) (h+1) h

private theorem low0 (m h : ℤ) : low m (3*h) = penalty m h h h := by
  unfold low
  simp only [show 3*h / 3 = h by omega, show 3*h % 3 = 0 by omega, ite_true]

private theorem low1 (m h : ℤ) : low m (3*h+1) = penalty m (h+1) h h := by
  unfold low
  simp [show (3*h+1) / 3 = h by omega, show (3*h+1) % 3 = 1 by omega]

private theorem low2 (m h : ℤ) : low m (3*h+2) = penalty m (h+1) (h+1) h := by
  unfold low
  simp [show (3*h+2) / 3 = h by omega, show (3*h+2) % 3 = 2 by omega]

theorem balanced_eq {m h a b c : ℤ}
    (ha : h ≤ a ∧ a ≤ h+1) (hb : h ≤ b ∧ b ≤ h+1) (hc : h ≤ c ∧ c ≤ h+1) :
    penalty m a b c = low m (a+b+c) := by
  rcases show a=h ∨ a=h+1 by omega with ah | ah <;>
    rcases show b=h ∨ b=h+1 by omega with bh | bh <;>
    rcases show c=h ∨ c=h+1 by omega with ch | ch <;>
    rw [ah,bh,ch]
  · rw [show h+h+h = 3*h by ring, low0]
  · rw [show h+h+(h+1) = 3*h+1 by ring, low1]
    unfold penalty
    ring
  · rw [show h+(h+1)+h = 3*h+1 by ring, low1]
    unfold penalty
    ring
  · rw [show h+(h+1)+(h+1) = 3*h+2 by ring, low2]
    unfold penalty
    ring
  · rw [show (h+1)+h+h = 3*h+1 by ring, low1]
  · rw [show (h+1)+h+(h+1) = 3*h+2 by ring, low2]
    unfold penalty
    ring
  · rw [show (h+1)+(h+1)+h = 3*h+2 by ring, low2]
  · rw [show (h+1)+(h+1)+(h+1) = 3*(h+1) by ring, low0]

theorem transfer {m a b c : ℤ} (hs : 2*(a+b+c) ≤ m)
    (ha : a ≥ c+2) (hc : 0 ≤ c) :
    penalty m (a-1) b (c+1) ≤ penalty m a b c := by
  have h : 0 ≤ (a-c-1)*(m-(a+b+c)-b) := mul_nonneg (by omega) (by omega)
  unfold penalty
  linarith only [h]

private theorem sorted_min {m a b c : ℤ}
    (ab : a ≥ b) (bc : b ≥ c) (hc : 0 ≤ c) (hs : 2*(a+b+c) ≤ m) :
    low m (a+b+c) ≤ penalty m a b c := by
  by_cases gap : a ≥ c+2
  · refine le_trans ?_ (transfer hs gap hc)
    by_cases top : a=b
    · rw [show a+b+c=b+(a-1)+(c+1) by ring,
        show penalty m (a-1) b (c+1) = penalty m b (a-1) (c+1) by unfold penalty; ring]
      exact sorted_min (by omega) (by omega) (by omega) (by omega)
    by_cases bot : b=c
    · rw [show a+b+c=(a-1)+(c+1)+b by ring,
        show penalty m (a-1) b (c+1) = penalty m (a-1) (c+1) b by unfold penalty; ring]
      exact sorted_min (by omega) (by omega) (by omega) (by omega)
    rw [show a+b+c=(a-1)+b+(c+1) by ring]
    exact sorted_min (by omega) (by omega) (by omega) (by omega)
  · exact (balanced_eq (h:=c) (by omega) (by omega) (by omega)).symm.le
termination_by (a-c).toNat
decreasing_by all_goals omega

/-- At fixed total at most half the budget, balancing a star is optimal. -/
theorem star_min {m a b c : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 2*(a+b+c) ≤ m) :
    low m (a+b+c) ≤ penalty m a b c := by
  rcases show (a ≥ b ∧ b ≥ c) ∨ (a ≥ c ∧ c ≥ b) ∨ (b ≥ a ∧ a ≥ c) ∨
      (b ≥ c ∧ c ≥ a) ∨ (c ≥ a ∧ a ≥ b) ∨ (c ≥ b ∧ b ≥ a) by omega with
    h | h | h | h | h | h
  · exact sorted_min h.1 h.2 hc hs
  · rw [show a+b+c=a+c+b by ring,
        show penalty m a b c = penalty m a c b by unfold penalty; ring]
    exact sorted_min h.1 h.2 hb (by omega)
  · rw [show a+b+c=b+a+c by ring,
        show penalty m a b c = penalty m b a c by unfold penalty; ring]
    exact sorted_min h.1 h.2 hc (by omega)
  · rw [show a+b+c=b+c+a by ring,
        show penalty m a b c = penalty m b c a by unfold penalty; ring]
    exact sorted_min h.1 h.2 ha (by omega)
  · rw [show a+b+c=c+a+b by ring,
        show penalty m a b c = penalty m c a b by unfold penalty; ring]
    exact sorted_min h.1 h.2 hb (by omega)
  · rw [show a+b+c=c+b+a by ring,
        show penalty m a b c = penalty m c b a by unfold penalty; ring]
    exact sorted_min h.1 h.2 ha (by omega)

def delta (m s : ℤ) : ℤ := low m (s+1) - low m s

theorem delta_step {m s : ℤ} (hs : 0 ≤ s) (hs' : 2*(s+2) ≤ m) :
    delta m s ≤ delta m (s+1) := by
  let h := s / 3
  have hh : 0 ≤ h := by omega
  unfold delta
  rcases show s=3*h ∨ s=3*h+1 ∨ s=3*h+2 by omega with he | he | he
  · rw [he, show 3*h+1+1=3*h+2 by ring, low0, low1, low2]
    unfold penalty
    linarith only [hh]
  · rw [he, show 3*h+1+1=3*h+2 by ring, show 3*h+2+1=3*(h+1) by ring,
        low1,low2,low0]
    unfold penalty
    linarith only [hh]
  · rw [he, show 3*h+2+1=3*(h+1) by ring, low2,low0,low1]
    have hm : 2*h+2 ≤ m := by omega
    unfold penalty
    linarith only [hm]

theorem delta_mono {m a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 2*(b+1) ≤ m) :
    delta m a ≤ delta m b := by
  by_cases eq : a=b
  · rw [eq]
  · refine le_trans (delta_step ha (by omega)) ?_
    exact delta_mono (by omega) (by omega) hb
termination_by (b-a).toNat
decreasing_by omega

/-- Lower supporting line through the two adjacent totals z and z+1. -/
theorem low_support {m z s : ℤ} (hz : 0 ≤ z) (hz' : 2*(z+1) ≤ m)
    (hs : 0 ≤ s) (hs' : 2*s ≤ m) :
    low m z + (s-z) * delta m z ≤ low m s := by
  rcases lt_trichotomy s z with h | h | h
  · have hd := delta_mono hs (show s ≤ z by omega) hz'
    have ih := low_support (s:=s+1) hz hz' (by omega) (by omega)
    unfold delta at hd ih ⊢
    linarith only [hd,ih]
  · rw [h]
    simp
  · have hd := delta_mono hz (show z ≤ s-1 by omega) (show 2*((s-1)+1) ≤ m by omega)
    have ih := low_support (s:=s-1) hz hz' (by omega) (by omega)
    unfold delta at hd ih ⊢
    rw [show s-1+1=s by ring] at hd
    linarith only [hd,ih]
termination_by (s-z).toNat + (z-s).toNat
decreasing_by all_goals omega

theorem low_exact {m z s : ℤ} (h : z ≤ s ∧ s ≤ z+1) :
    low m z + (s-z) * delta m z = low m s := by
  rcases show s=z ∨ s=z+1 by omega with h0|h1
  · rw [h0]; simp
  · rw [h1]; unfold delta; ring

abbrev Vertex := Fin 12
abbrev Edge := Fin 18

/-- Incidence data: three edges per vertex, distinct stars, two ends
per edge (expressed as the resulting sum identity for arbitrary f). -/
structure Core where
  u : Vertex → Edge
  v : Vertex → Edge
  w : Vertex → Edge
  distinct : ∀ i, u i ≠ v i ∧ u i ≠ w i ∧ v i ≠ w i
  separate : Function.Injective (fun i => ({u i, v i, w i} : Finset Edge))
  twice : ∀ f : Edge → ℤ, ∑ i, (f (u i) + f (v i) + f (w i)) = 2 * ∑ e, f e

open Finset

namespace Core

def total (G : Core) (x : Edge → ℤ) (i : Vertex) : ℤ :=
  x (G.u i) + x (G.v i) + x (G.w i)

def energy (G : Core) (m : ℤ) (x : Edge → ℤ) : ℤ :=
  ∑ i, penalty m (x (G.u i)) (x (G.v i)) (x (G.w i))

end Core

/-- A candidate has two adjacent integral edge lengths and two adjacent
star sums. The lower endpoints can always be taken as ⌊m/18⌋ and ⌊m/6⌋. -/
structure Balanced (G : Core) (m : ℤ) (x : Edge → ℤ) : Prop where
  mass : ∑ e, x e = m
  entries : ∀ e, m/18 ≤ x e ∧ x e ≤ m/18+1
  stars : ∀ i, m/6 ≤ G.total x i ∧ G.total x i ≤ m/6+1

private theorem affine_sum (G : Core) {m : ℤ} {x : Edge → ℤ} (hx : ∑ e, x e = m)
    (z : ℤ) : (∑ i, (low m z + (G.total x i-z)*delta m z)) =
    12*low m z + (2*m-12*z)*delta m z := by
  have ht : ∑ i, G.total x i = 2*m := by rw [← hx]; exact G.twice x
  rw [sum_add_distrib,← sum_mul,sum_sub_distrib,ht]
  simp [Vertex]

theorem light_min (G P : Core) {m : ℤ} (hm : 18 ≤ m)
    {x y : Edge → ℤ} (hx : ∑ e, x e = m) (h0 : ∀ e, 0 ≤ x e)
    (hLight : ∀ i, 2 * G.total x i ≤ m) (hy : Balanced P m y) :
    P.energy m y ≤ G.energy m x := by
  let z := m/6
  unfold Core.energy
  calc
    _ = ∑ i, (low m z + (P.total y i-z)*delta m z) := by
      apply sum_congr rfl
      intro i _
      rw [balanced_eq (hy.entries _) (hy.entries _) (hy.entries _)]
      exact (low_exact (hy.stars i)).symm
    _ = ∑ i, (low m z + (G.total x i-z)*delta m z) := by
      rw [affine_sum P hy.mass,affine_sum G hx]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      have hn : 0 ≤ G.total x i :=
        add_nonneg (add_nonneg (h0 _) (h0 _)) (h0 _)
      refine le_trans (low_support (z:=z) (by omega) (by omega) hn (hLight i)) ?_
      exact star_min (h0 _) (h0 _) (h0 _) (hLight i)

private def g (m t : ℤ) : ℤ := 3*m*t^2 - 2*t^3

private theorem heavy_tangent {m t : ℤ} (ht : 0 ≤ t) (ht' : t ≤ m) :
    2880*m^2*t - 224*m^3 ≤ 3456*g m t := by
  have h := mul_nonneg (sq_nonneg (6*t-m)) (show 0 ≤ 7*m-6*t by omega)
  unfold g
  linarith only [h]

private theorem light_tangent {m t : ℤ} (ht : 0 ≤ t) (ht' : t ≤ m) :
    828*m^2*t - 17*m^3 ≤ 3456*g m t := by
  have h := mul_nonneg (sq_nonneg (24*t-m)) (show 0 ≤ 17*m-12*t by omega)
  unfold g
  linarith only [h]

/-- A heavy triple forces a strictly larger penalty than a balanced candidate. -/
theorem heavy_bound (G : Core) {m : ℤ} {x : Edge → ℤ}
    (hx : ∑ e, x e = m) (h0 : ∀ e, 0 ≤ x e)
    {i : Vertex} (hHeavy : m ≤ 2*G.total x i) :
    103*m^3 ≤ 192*G.energy m x := by
  let S : Finset Edge := {G.u i,G.v i,G.w i}
  have hS : ∑ e ∈ S, (2052*m^2*x e - 207*m^3) =
      2052*m^2*G.total x i - 621*m^3 := by
    obtain ⟨huv,huw,hvw⟩ := G.distinct i
    simp [S,huv,huw,hvw,Core.total]
    ring
  have hsum : ∑ e, (828*m^2*x e - 17*m^3 +
        if e ∈ S then 2052*m^2*x e - 207*m^3 else 0) ≤
      ∑ e, 3456*g m (x e) := by
    apply sum_le_sum
    intro e he
    have he' : x e ≤ m := by
      rw [← hx]
      exact single_le_sum (f:=x) (fun t _ => h0 t) he
    split
    · linarith only [heavy_tangent (h0 e) he']
    · rw [add_zero]; exact light_tangent (h0 e) he'
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum,hx, ← sum_filter,
      show univ.filter (fun e => e ∈ S) = S by ext e; simp, hS, ← mul_sum] at hsum
  simp [Edge] at hsum
  rw [← mul_sum] at hsum
  have hprod : 2 * (∑ e, g m (x e)) ≤ G.energy m x := by
    rw [← G.twice (fun e => g m (x e))]
    apply sum_le_sum
    intro j _
    have h := mul_nonneg (mul_nonneg (h0 (G.u j)) (h0 (G.v j))) (h0 (G.w j))
    unfold g penalty
    linarith only [h]
  have hs := mul_le_mul_of_nonneg_left hHeavy (sq_nonneg m)
  linarith only [hs,hsum,hprod]

private theorem weighted_cubes {m t : ℤ} (ht : 18*t ≤ 2*m) :
    36*t^3 ≤ 4*m*t^2 := by
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg t)]

private theorem star_bound {m a b c : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha' : 18*a ≤ 2*m) (hb' : 18*b ≤ 2*m) (hc' : 18*c ≤ 2*m) :
    18*penalty m a b c ≤ 58*m*(a^2+b^2+c^2) := by
  have h := mul_nonneg (add_nonneg (add_nonneg ha hb) hc)
    (add_nonneg (add_nonneg (sq_nonneg (a-b)) (sq_nonneg (b-c))) (sq_nonneg (c-a)))
  unfold penalty
  linarith only [h, weighted_cubes ha', weighted_cubes hb', weighted_cubes hc']

private theorem square_bound {m : ℤ} (hm : 18 ≤ m) {y : Edge → ℤ}
    (hy : ∑ e, y e = m) (hentry : ∀ e, m/18 ≤ y e ∧ y e ≤ m/18+1) :
    14*(∑ e, y e ^ 2) ≤ m^2 := by
  let q := m/18
  have hsq : ∑ e, y e ^ 2 = ∑ e, ((2*q+1)*y e - q*(q+1)) := by
    apply sum_congr rfl
    intro e _
    have h := hentry e
    rcases show y e=q ∨ y e=q+1 by omega with h1|h1 <;> rw [h1] <;> ring
  rw [hsq, sum_sub_distrib, ← mul_sum, hy]
  have hconst : (∑ _ : Edge, q*(q+1)) = 18*(q*(q+1)) := by simp [Edge]
  rw [hconst]
  have hq : 1 ≤ q := by omega
  linarith only [sq_nonneg (m-14*q-7), sq_nonneg q, hq]

theorem balanced_bound (P : Core) {m : ℤ} (hm : 18 ≤ m) {y : Edge → ℤ}
    (hy : Balanced P m y) : 126*P.energy m y ≤ 58*m^3 := by
  have h0 (e : Edge) : 0 ≤ y e := by have h := hy.entries e; omega
  have h1 (e : Edge) : 18*y e ≤ 2*m := by have h := hy.entries e; omega
  have h : 18*P.energy m y ≤ 58*m*(2*∑ e, y e ^ 2) := by
    unfold Core.energy
    rw [← P.twice (fun e => y e ^ 2),mul_sum,mul_sum]
    apply sum_le_sum
    intro i _
    exact star_bound (h0 _) (h0 _) (h0 _) (h1 _) (h1 _) (h1 _)
  have hs := mul_le_mul_of_nonneg_left (square_bound hm hy.mass hy.entries)
    (show 0 ≤ m by omega)
  linarith only [hs,h]

theorem energy_min (G P : Core) {m : ℤ} (hm : 18 ≤ m)
    {x y : Edge → ℤ} (hx : ∑ e, x e = m) (h0 : ∀ e, 0 ≤ x e)
    (hy : Balanced P m y) : P.energy m y ≤ G.energy m x := by
  by_cases h : ∀ i, 2*G.total x i ≤ m
  · exact light_min G P hm hx h0 h hy
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have h1 := heavy_bound G hx h0 (i:=i) (by omega)
    have h2 := balanced_bound P hm hy
    have h3 : 0 ≤ m^3 := pow_nonneg (by omega) _
    linarith only [h1,h2,h3]

/-- Weighted sum over a family of edge sets. -/
def score (x : Edge → ℤ) (D : Finset (Finset Edge)) : ℤ :=
  ∑ T ∈ D, ∏ e ∈ T, x e

def elem (x : Edge → ℤ) (S : Finset Edge) (k : ℕ) : ℤ :=
  score x (S.powersetCard k)

theorem elem_insert (x : Edge → ℤ) {a : Edge} {S : Finset Edge} (ha : a ∉ S)
    (k : ℕ) :
    elem x (insert a S) (k+1) = elem x S (k+1) + x a * elem x S k := by
  have notin (T : Finset Edge) {n : ℕ} (h : T ∈ S.powersetCard n) : a ∉ T :=
    notMem_subset (mem_powersetCard.mp h).1 ha
  have hd : Disjoint (S.powersetCard (k+1)) ((S.powersetCard k).image (insert a)) := by
    rw [disjoint_left]
    intro T ht hi
    obtain ⟨U,_,hu⟩ := mem_image.mp hi
    exact notin T ht (hu ▸ mem_insert_self a U)
  have hi : Set.InjOn (insert a) (↑(S.powersetCard k) : Set (Finset Edge)) := by
    intro T ht U hu he
    have h := congrArg (fun t : Finset Edge => t.erase a) he
    simpa [erase_insert (notin T ht),erase_insert (notin U hu)] using h
  unfold elem score
  rw [powersetCard_succ_insert ha k,sum_union hd,sum_image hi,mul_sum]
  congr 1
  apply sum_congr rfl
  intro T ht
  exact prod_insert (notin T ht)

private theorem elem_empty (x : Edge → ℤ) {k : ℕ} (hk : 0 < k) :
    elem x ∅ k = 0 := by
  unfold elem score
  rw [powersetCard_eq_empty.mpr (by simpa using hk),sum_empty]

private theorem elem_one (x : Edge → ℤ) (S : Finset Edge) :
    elem x S 1 = ∑ e ∈ S, x e := by
  induction S using Finset.induction_on with
  | empty => simp [elem_empty x (show 0<1 by omega)]
  | @insert a S h ih =>
    rw [elem_insert x h 0,ih,sum_insert h]
    simp [elem,score,add_comm]

theorem newton (x : Edge → ℤ) (S : Finset Edge) :
    2*elem x S 2 = (∑ e ∈ S,x e)^2 - ∑ e ∈ S,x e^2 ∧
    6*elem x S 3 = (∑ e ∈ S,x e)^3 -
      3*(∑ e ∈ S,x e)*(∑ e ∈ S,x e^2) + 2*(∑ e ∈ S,x e^3) := by
  induction S using Finset.induction_on with
  | empty => simp [elem_empty x (show 0<2 by omega),elem_empty x (show 0<3 by omega)]
  | @insert a S ha ih =>
    rw [elem_insert x ha 2,elem_insert x ha 1,elem_one]
    simp only [sum_insert ha]
    constructor
    · linarith only [ih.1]
    · have h := congrArg (fun t => x a * t) ih.1
      linarith only [h,ih.2]

namespace Core

/-- The twelve forbidden triples consisting of all edges at a vertex. -/
def stars (G : Core) : Finset (Finset Edge) :=
  univ.image (fun i => ({G.u i,G.v i,G.w i} : Finset Edge))

def nonstars (G : Core) : Finset (Finset Edge) :=
  univ.powersetCard 3 \ G.stars

theorem stars_subset (G : Core) : G.stars ⊆ univ.powersetCard 3 := by
  intro T ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  obtain ⟨huv,huw,hvw⟩ := G.distinct i
  exact mem_powersetCard.mpr ⟨subset_univ _, by simp [huv,huw,hvw]⟩

theorem stars_score (G : Core) (x : Edge → ℤ) :
    score x G.stars = ∑ i, x (G.u i) * x (G.v i) * x (G.w i) := by
  unfold score stars
  rw [sum_image G.separate.injOn]
  apply sum_congr rfl
  intro i _
  obtain ⟨huv,huw,hvw⟩ := G.distinct i
  simp [huv,huw,hvw,mul_assoc]

private theorem energy_eq (G : Core) (m : ℤ) (x : Edge → ℤ) :
    G.energy m x = 2*(∑ e, g m (x e)) + 12*score x G.stars := by
  rw [← G.twice (fun e => g m (x e)),stars_score,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold g penalty
  ring

theorem nonstar_eq (G : Core) {m : ℤ} {x : Edge → ℤ} (hx : ∑ e, x e = m) :
    12 * score x G.nonstars = 2*m^3 - G.energy m x := by
  have hs : score x G.nonstars + score x G.stars = elem x univ 3 :=
    sum_sdiff (f:= fun T => ∏ e ∈ T, x e) G.stars_subset
  have hn := (newton x univ).2
  rw [hx] at hn
  rw [energy_eq]
  unfold g
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  linarith only [hs,hn]

end Core

/-- Third-coefficient comparison. The family D of connected deletions
of the competitor may be any subfamily of the triples that are not stars.
For a candidate with no other forbidden triples and with both edge and
star totals balanced, its weighted deletion count is at least as large. -/
theorem third_coefficient (G P : Core) {m : ℤ} (hm : 18 ≤ m)
    {x y : Edge → ℤ} (hx : ∑ e, x e = m) (h0 : ∀ e, 0 ≤ x e)
    (hy : Balanced P m y) {D : Finset (Finset Edge)} (hD : D ⊆ G.nonstars) :
    score x D ≤ score y P.nonstars := by
  have hsub : score x D ≤ score x G.nonstars := by
    apply sum_le_sum_of_subset_of_nonneg hD
    intro T ht hd
    clear hD ht hd
    induction T using Finset.induction_on with
    | empty => simp
    | @insert e T h ih =>
      rw [prod_insert h]
      exact mul_nonneg (h0 e) ih
  have h := energy_min G P hm hx h0 hy
  linarith only [hsub,h,G.nonstar_eq hx,P.nonstar_eq hy.mass]


/-! ## Concrete incidence data for the two cores in the theorem -/

private def y₁ : Vertex → Edge := ![0,0,1,2,3,4,5,6,7,8,13,14]
private def y₂ : Vertex → Edge := ![1,3,5,7,9,11,11,9,12,10,16,15]
private def y₃ : Vertex → Edge := ![2,4,6,8,10,12,13,14,15,16,17,17]

def coreY : Core where
  u := y₁
  v := y₂
  w := y₃
  distinct := by decide
  separate := by
    have h : ∀ i j : Vertex,
        ({y₁ i,y₂ i,y₃ i} : Finset Edge) = {y₁ j,y₂ j,y₃ j} → i=j := by
      decide
    exact fun {i j} => h i j
  twice := by
    intro f
    simp [Vertex,Edge,Fin.sum_univ_succ,y₁,y₂,y₃]
    ring

private def a₁ : Vertex → Edge := ![0,0,1,2,3,4,5,6,7,8,12,14]
private def a₂ : Vertex → Edge := ![1,3,5,7,9,11,13,9,11,10,15,16]
private def a₃ : Vertex → Edge := ![2,4,6,8,10,12,14,15,13,16,17,17]

def coreA : Core where
  u := a₁
  v := a₂
  w := a₃
  distinct := by decide
  separate := by
    have h : ∀ i j : Vertex,
        ({a₁ i,a₂ i,a₃ i} : Finset Edge) = {a₁ j,a₂ j,a₃ j} → i=j := by
      decide
    exact fun {i j} => h i j
  twice := by
    intro f
    simp [Vertex,Edge,Fin.sum_univ_succ,a₁,a₂,a₃]
    ring

def masks : Fin 18 → ℕ :=
  ![0,1,131073,168,8833,131745,134337,134049,140241,142289,144361,145393,161715,163755,191997,192509,196591,196607]

def mark (r : Fin 18) (e : Edge) : ℤ := ((masks r >>> e.val) % 2 : ℕ)

private theorem mark_sum : ∀ r : Fin 18, ∑ e, mark r e = (r.val : ℤ) := by
  decide

private theorem mark_fair : ∀ (r : Fin 18) (i : Vertex),
    (r.val : ℤ)/6 ≤ coreY.total (mark r) i ∧
      coreY.total (mark r) i ≤ (r.val : ℤ)/6+1 := by
  decide

def residue (m : ℤ) : Fin 18 := ⟨(m%18).toNat, by omega⟩
def normalLengths (m : ℤ) (e : Edge) : ℤ := m/18 + mark (residue m) e

theorem normalLengths_balanced (m : ℤ) : Balanced coreY m (normalLengths m) := by
  have hr : ((residue m).val : ℤ) = m%18 := by unfold residue; simp; omega
  constructor
  · unfold normalLengths
    rw [sum_add_distrib,mark_sum,hr, sum_const,card_univ]
    simp [Edge]
    omega
  · intro e
    unfold normalLengths mark
    omega
  · intro i
    have h := mark_fair (residue m) i
    rw [hr] at h
    unfold Core.total at h ⊢
    unfold normalLengths
    omega

/-- At m = 21 the maximizing core and mask differ from the other sizes. -/
def exceptionalLengths (e : Edge) : ℤ := 1 + (((16900 : ℕ) >>> e.val) % 2 : ℕ)

theorem exceptional_balanced : Balanced coreA 21 exceptionalLengths := by
  constructor <;> decide

def chosenCore (m : ℤ) : Core := if m = 21 then coreA else coreY

def chosenLengths (m : ℤ) : Edge → ℤ :=
  if m = 21 then exceptionalLengths else normalLengths m

theorem chosen_balanced (m : ℤ) : Balanced (chosenCore m) m (chosenLengths m) := by
  by_cases h : m = 21
  · subst m
    exact exceptional_balanced
  · simpa [chosenCore,chosenLengths,h] using normalLengths_balanced m

/-- The explicit masks in the theorem dominate every admissible family
in degree three, under the stated incidence and forbidden-star hypotheses. -/
theorem corank_seven_third (G : Core) {m : ℤ} (hm : 18 ≤ m)
    {x : Edge → ℤ} (hx : ∑ e, x e = m) (h0 : ∀ e, 0 ≤ x e)
    {D : Finset (Finset Edge)} (hD : D ⊆ G.nonstars) :
    score x D ≤ score (chosenLengths m) (chosenCore m).nonstars :=
  third_coefficient G (chosenCore m) hm hx h0 (chosen_balanced m) hD

#print axioms corank_seven_third

end CorankSeven


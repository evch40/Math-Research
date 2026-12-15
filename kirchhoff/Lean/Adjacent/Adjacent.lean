import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The excluded-pair bound

For the all-missing-edge Kirchhoff augmentation problem, the squared
distance between two columns of the Laplacian pseudoinverse is bounded
by M times (2 + effective resistance), even on pairs that are already
edges. See Section "An estimate on the excluded pairs" of Part IV.

A graph is given by finite neighbor sets satisfying simplicity and
symmetry. We assume a symmetric Green matrix with the column equations
L P = I - J/n. The conclusions apply to the usual pseudoinverse, but
do not require uniqueness of a choice of gauge.
-/

open Finset
namespace KirchhoffAdjacent
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite simple undirected graph with a symmetric Green matrix. -/
structure Green (V : Type*) [Fintype V] [DecidableEq V] where
  N : V → Finset V
  loopless : ∀ i, i ∉ N i
  symm : ∀ {i j}, j ∈ N i → i ∈ N j
  P : V → V → ℝ
  symmetric : ∀ i j, P i j = P j i
  response : ∀ i w, ∑ u ∈ N i, (P i w - P u w) =
    (if i = w then 1 else 0) - 1 / (Fintype.card V : ℝ)

namespace Green
variable (G : Green V)

def d (i : V) : ℝ := (G.N i).card
def y (i j a : V) : ℝ := G.P i a - G.P j a
def R (i j : V) : ℝ := G.y i j i - G.y i j j
def g (i j : V) : ℝ := ∑ a, (G.y i j a)^2
def X (i j : V) := G.N i \ insert j (G.N j)
def δ (i j : V) : ℝ := 2 + ((G.N i ∩ G.N j).card : ℝ)
def q (i j : V) : ℝ := (G.X i j).card + ((G.X j i).card : ℝ)
def t (i j a : V) : ℝ := G.y i a i - G.y i a j
def dotY (i j a : V) : ℝ := ∑ w, G.y i j w * G.y i a w

variable {G} {i j a : V}

lemma ne_of_edge (h : j ∈ G.N i) : i ≠ j := by
  rintro rfl
  exact G.loopless i h
lemma y_rev (G : Green V) (i j w : V) : G.y j i w = -G.y i j w := by
  unfold y; ring
lemma R_symm (G : Green V) (i j : V) : G.R j i = G.R i j := by
  unfold R y; ring
lemma g_symm (G : Green V) (i j : V) : G.g j i = G.g i j := by
  simp only [g, y_rev G i j, neg_sq]
lemma q_symm (G : Green V) (i j : V) : G.q j i = G.q i j := by
  unfold q; ring
lemma δ_symm (G : Green V) (i j : V) : G.δ j i = G.δ i j := by
  unfold δ; rw [inter_comm]

lemma dipole (G : Green V) (i j a : V) :
    ∑ u ∈ G.N a, (G.y i j a - G.y i j u) =
      (if a = i then 1 else 0) - (if a = j then 1 else 0) := by
  have h (u : V) : G.y i j a - G.y i j u =
      (G.P a i - G.P u i) - (G.P a j - G.P u j) := by
    rw [y, y, G.symmetric i a, G.symmetric j a, G.symmetric i u, G.symmetric j u]
    ring
  simp only [h, sum_sub_distrib, G.response]
  ring

lemma two_terms (f : V → ℝ) (i j : V) (hne : i ≠ j) :
    (f i)^2 + (f j)^2 ≤ ∑ a, (f a)^2 := by
  have h := sum_le_sum_of_subset_of_nonneg
    (show ({i,j} : Finset V) ⊆ univ by exact subset_univ _)
    (f := fun a => (f a)^2) (fun a _ _ => sq_nonneg _)
  simpa [hne] using h

lemma rg (G : Green V) (i j : V) (hne : i ≠ j) :
    (G.R i j)^2 ≤ 2 * G.g i j := by
  have h := two_terms (G.y i j) i j hne
  unfold R g
  nlinarith [sq_nonneg (G.y i j i + G.y i j j)]


/- The discrete Dirichlet identity, with each edge counted twice. -/
lemma sum_reverse (G : Green V) (h : V → V → ℝ) :
    (∑ a, ∑ u ∈ G.N a, h a u) = ∑ u, ∑ a ∈ G.N u, h a u := by
  have h₁ (a : V) : (∑ u ∈ G.N a, h a u) =
      ∑ u, if u ∈ G.N a then h a u else 0 := by rw [sum_ite_mem, univ_inter]
  have h₂ (u : V) : (∑ a ∈ G.N u, h a u) =
      ∑ a, if a ∈ G.N u then h a u else 0 := by rw [sum_ite_mem, univ_inter]
  have hs (a u : V) : u ∈ G.N a ↔ a ∈ G.N u := ⟨G.symm, G.symm⟩
  simp only [h₁, h₂]
  rw [sum_comm]
  exact sum_congr rfl (fun u _ => sum_congr rfl (fun a _ => by simp only [hs a u]))

lemma energy (G : Green V) (i j : V) :
    (∑ a, ∑ u ∈ G.N a, (G.y i j a - G.y i j u)^2) = 2 * G.R i j := by
  let f := G.y i j
  have e : (∑ a, ∑ u ∈ G.N a, f a * (f a - f u)) = G.R i j := by
    simp only [← mul_sum, f, G.dipole]
    simp [mul_sub, mul_ite, sum_sub_distrib, R]
  have r := G.sum_reverse (fun a u => f u * (f u - f a))
  have aux (a u : V) : (f a - f u)^2 =
      f a * (f a - f u) + f u * (f u - f a) := by ring
  change (∑ a, ∑ u ∈ G.N a, (f a - f u)^2) = _
  simp only [aux, sum_add_distrib]
  rw [r, e, two_mul]

lemma R_nonneg (G : Green V) (i j : V) : 0 ≤ G.R i j := by
  have h : 0 ≤ 2 * G.R i j := by
    rw [← energy]
    exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
  linarith

lemma R_edge (hij : j ∈ G.N i) : G.R i j ≤ 1 := by
  let h := fun a u : V => (G.y i j a - G.y i j u)^2
  have h0 (a u : V) : 0 ≤ h a u := sq_nonneg _
  have hi := single_le_sum (s := G.N i) (f := h i) (fun u _ => h0 i u) hij
  have hj := single_le_sum (s := G.N j) (f := h j) (fun u _ => h0 j u) (G.symm hij)
  have h2 : h i j + h j i ≤ 2 * G.R i j := by
    rw [← energy]
    refine (add_le_add hi hj).trans ?_
    have sum := sum_le_sum_of_subset_of_nonneg
      (show ({i,j} : Finset V) ⊆ univ by exact subset_univ _)
      (f := fun a => ∑ u ∈ G.N a, h a u)
      (fun a _ _ => sum_nonneg (fun u _ => h0 a u))
    simpa [ne_of_edge hij, h] using sum
  have h3 : h i j + h j i = 2 * (G.R i j)^2 := by unfold h R; ring
  nlinarith [sq_nonneg (G.R i j - 1)]

lemma degree_of_R_lt (hij : j ∈ G.N i) (hr : G.R i j < 1) : 2 ≤ G.d i := by
  have s : ({j} : Finset V) ⊆ G.N i := singleton_subset_iff.mpr hij
  have hn : ({j} : Finset V) ≠ G.N i := by
    intro he
    have res := G.dipole i j i
    simp [← he, ne_of_edge hij] at res
    exact hr.ne res
  have h := card_lt_card (ssubset_of_subset_of_ne s hn)
  rw [card_singleton] at h
  unfold d
  exact_mod_cast (show (2 : ℕ) ≤ (G.N i).card by omega)

/- Decomposition into the opposite endpoint, common neighbors, and
exclusive neighbors. -/
lemma X_mem (ha : a ∈ G.X i j) :
    a ∈ G.N i ∧ a ≠ j ∧ a ∉ G.N j := by
  simpa [X, not_or] using ha

lemma X_inter (G : Green V) (i j : V) :
    Disjoint (G.N i ∩ G.N j) (G.X i j) := by
  exact disjoint_left.mpr (fun _ h h' => (X_mem h').2.2 (mem_inter.mp h).2)

lemma N_split (hij : j ∈ G.N i) :
    G.N i = insert j ((G.N i ∩ G.N j) ∪ G.X i j) := by
  ext a
  by_cases ha : a = j
  · subst a; simp [hij]
  by_cases h : a ∈ G.N j
  · simp [X, ha, h]
  · simp [X, ha, h]

lemma N_disjoint (G : Green V) (i j : V) :
    j ∉ (G.N i ∩ G.N j) ∪ G.X i j := by
  simp [X, G.loopless j]

lemma d_split (hij : j ∈ G.N i) :
    G.d i = G.δ i j - 1 + ((G.X i j).card : ℝ) := by
  unfold d
  rw [N_split hij, card_insert_of_notMem (G.N_disjoint i j),
    card_union_of_disjoint (G.X_inter i j)]
  simp only [δ, Nat.cast_add, Nat.cast_one]
  ring

lemma d_upper (hij : j ∈ G.N i) : G.d i ≤ G.q i j + G.δ i j - 1 := by
  rw [d_split hij]
  unfold q
  linarith [show (0:ℝ) ≤ ((G.X j i).card : ℝ) by positivity]

lemma δ_lower (G : Green V) (i j : V) : 2 ≤ G.δ i j := by
  unfold δ
  exact le_add_of_nonneg_right (by positivity)

lemma X_side (hij : j ∈ G.N i) (w : V) :
    (∑ a ∈ G.X i j, G.y i a w) =
      (if i = w then 1 else 0) - 1 / (Fintype.card V : ℝ) -
        G.y i j w - ∑ a ∈ G.N i ∩ G.N j, G.y i a w := by
  have h := G.response i w
  rw [N_split hij, sum_insert (G.N_disjoint i j), sum_union (G.X_inter i j)] at h
  unfold y; linarith

lemma X_identity (hij : j ∈ G.N i) (w : V) :
    (∑ a ∈ G.X i j, G.y i a w) - (∑ a ∈ G.X j i, G.y j a w) =
      (if i = w then 1 else 0) - (if j = w then 1 else 0) -
      G.δ i j * G.y i j w := by
  have h (a : V) : G.y i a w - G.y j a w = G.y i j w := by unfold y; ring
  have h' : (∑ a ∈ G.N i ∩ G.N j, G.y i a w) -
      (∑ a ∈ G.N i ∩ G.N j, G.y j a w) =
      ((G.N i ∩ G.N j).card : ℝ) * G.y i j w := by
    simp only [← sum_sub_distrib, h, sum_const, nsmul_eq_mul]
  rw [X_side hij, X_side (G.symm hij), inter_comm (G.N j), y_rev G i j w]
  unfold δ; linarith

lemma X_t (hij : j ∈ G.N i) :
    (∑ a ∈ G.X i j, G.t i j a) + (∑ a ∈ G.X j i, G.t j i a) =
      2 - G.δ i j * G.R i j := by
  have h := X_identity hij i
  have h' := X_identity hij j
  simp [ne_of_edge hij, (ne_of_edge hij).symm] at h h'
  simp only [t, sum_sub_distrib, R]
  linarith

lemma X_dot (hij : j ∈ G.N i) :
    (∑ a ∈ G.X i j, G.dotY i j a) + (∑ a ∈ G.X j i, G.dotY j i a) =
      G.R i j - G.δ i j * G.g i j := by
  unfold dotY
  rw [sum_comm, sum_comm (s := G.X j i), ← sum_add_distrib]
  have he (w : V) :
      (∑ a ∈ G.X i j, G.y i j w * G.y i a w) +
      (∑ a ∈ G.X j i, G.y j i w * G.y j a w) =
      (if i = w then G.y i j w else 0) - (if j = w then G.y i j w else 0)
        - G.δ i j * (G.y i j w)^2 := by
    rw [← mul_sum, ← mul_sum, y_rev G i j w, neg_mul, ← sub_eq_add_neg,
      ← mul_sub, X_identity hij]
    simp only [mul_sub, mul_ite, mul_one, mul_zero]
    ring
  simp only [he]
  simp [sum_sub_distrib, ← mul_sum, g, R]

/- A missing pair with endpoint of degree d bounds M from below by
1 / ((d+1)(d+2)). -/
lemma degree_test (G : Green V) (i a : V) (hne : i ≠ a) :
    1 ≤ (G.d i)*(G.d i+1) * G.g i a := by
  let f := fun u : V => (if i = u then G.d i else 0) -
    (if u ∈ G.N i then 1 else 0)
  have hd := G.dipole i a i
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ite_eq_right hne,
    sub_zero] at hd
  have hf : ∑ u, f u * G.y i a u = 1 := by
    simp only [f, sub_mul, ite_mul, zero_mul, one_mul, sum_sub_distrib]
    rw [sum_ite_eq, ite_eq_left (mem_univ _), sum_ite_mem, univ_inter]
    exact hd
  have hf2 (u : V) : f u ^ 2 =
      (if i = u then G.d i ^ 2 else 0) + (if u ∈ G.N i then 1 else 0) := by
    by_cases h : i = u
    · subst u; simp [f, G.loopless i]
    by_cases h' : u ∈ G.N i <;> simp [f, h, h']
  have hf3 : (∑ u, f u ^ 2) = G.d i * (G.d i + 1) := by
    simp only [hf2, sum_add_distrib]
    rw [sum_ite_eq, ite_eq_left (mem_univ _), sum_ite_mem, univ_inter]
    simp [d]; ring
  have cs := sum_mul_sq_le_sq_mul_sq univ f (G.y i a)
  rwa [hf, hf3, one_pow] at cs

lemma missing_lower {M r d h : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hh : h ≤ M * (1+r))
    (hh1 : 1 ≤ d*(d+1)*h) (hh2 : r^2 ≤ 2*h) :
    1 ≤ M * ((d+1)*(d+2)) := by
  have h1 : 1 + r ≤ ((d+1)*(d+2))*h := by
    by_cases l : d*r ≤ 2
    · have haux : d*(d+1)*h*r ≤ 2*(d+1)*h := by
        nlinarith only [mul_le_mul_of_nonneg_right l
          (show 0 ≤ (d+1)*h by
            have : 0 ≤ h := by nlinarith only [hh2, sq_nonneg r]
            positivity)]
      nlinarith only [haux, hh1, mul_le_mul_of_nonneg_right hh1 hr]
    · have hh3 : 2 < d*r := lt_of_not_ge l
      have hk : (d*r)^2 + 3*(d*r)*r + 2*r^2 ≥ 2*(1+r) := by
        nlinarith only [hh3, mul_le_mul_of_nonneg_right hh3.le hr, sq_nonneg r,
          sq_nonneg (d*r - 2)]
      nlinarith only [hk, mul_le_mul_of_nonneg_left hh2
        (show 0 ≤ (d+1)*(d+2) by positivity)]
  have h2 : 1 + r ≤ M * ((d+1)*(d+2)) * (1+r) := by
    nlinarith only [h1, mul_le_mul_of_nonneg_left hh
      (show 0 ≤ (d+1)*(d+2) by positivity)]
  exact le_of_mul_le_mul_right (by rwa [one_mul]) (show 0 < 1+r by positivity)

/-- A global hypothesis on all admissible one-edge scores. -/
def bounds (G : Green V) (M : ℝ) : Prop :=
  ∀ i j, i ≠ j → j ∉ G.N i → G.g i j ≤ M * (1 + G.R i j)

lemma some_missing (i : V) (hn : ∃ a b, a ≠ b ∧ b ∉ G.N a) :
    ∃ a b, a ≠ b ∧ b ∉ G.N a ∧ G.d a ≤ G.d i := by
  by_cases h : ∃ b, i ≠ b ∧ b ∉ G.N i
  · obtain ⟨b, hb, hb'⟩ := h
    exact ⟨i, b, hb, hb', le_rfl⟩
  obtain ⟨a,b,hab,hm⟩ := hn
  refine ⟨a,b,hab,hm,?_⟩
  have hi : G.N i = univ.erase i := by
    ext u
    simp only [mem_erase, mem_univ, and_true]
    exact ⟨fun hu => (ne_of_edge hu).symm, fun hu => by
      by_contra h'
      exact h ⟨u, hu.symm, h'⟩⟩
  have ha : G.N a ⊆ univ.erase a := by
    intro u hu
    exact mem_erase.mpr ⟨(ne_of_edge hu).symm, mem_univ _⟩
  have hc : (G.N a).card ≤ (G.N i).card := by
    rw [hi, card_erase_of_mem (mem_univ i), ← card_erase_of_mem (mem_univ a)]
    exact card_le_card ha
  unfold d; exact_mod_cast hc

lemma degree_M {M : ℝ} (hm : 0 ≤ M) (hb : G.bounds M)
    (hn : ∃ a b, a ≠ b ∧ b ∉ G.N a) (i : V) :
    1 ≤ M * ((G.d i + 1)*(G.d i + 2)) := by
  obtain ⟨a,b,hab,hna,hda⟩ := some_missing i hn
  have ha : 0 ≤ G.d a := by unfold d; positivity
  refine (missing_lower ha (G.R_nonneg a b)
    (hb a b hab hna) (G.degree_test a b hab) (G.rg a b hab)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)) hm

lemma twins {M : ℝ} (hm : 0 ≤ M) (hb : G.bounds M)
    (hn : ∃ a b, a ≠ b ∧ b ∉ G.N a)
    (hij : j ∈ G.N i) (hq : G.q i j ≤ 0) :
    G.g i j ≤ M * (2 + G.R i j) := by
  have hem : G.X i j = ∅ ∧ G.X j i = ∅ := by
    unfold q at hq
    have h : (G.X i j).card + (G.X j i).card ≤ 0 := by exact_mod_cast hq
    simp only [← card_eq_zero]; omega
  have hr := X_t hij
  have hg := X_dot hij
  have hd := d_split hij
  simp [hem.1, hem.2] at hr hg hd
  have hm' := degree_M hm hb hn i
  have he : ((G.d i + 1)*(G.d i + 2))*G.g i j = 2 + G.R i j := by
    rw [hd]
    nlinarith only [hr, hg, congrArg (fun v => G.δ i j * v) hg]
  rw [← he, ← mul_assoc]
  exact le_mul_of_one_le_left (sum_nonneg (fun _ _ => sq_nonneg _)) hm'

/- On either side, subtracting the measured dipole y from x gives
an admissible missing-pair dipole. -/
lemma missing_compare {M μ : ℝ} (hb : G.bounds M)
    (hM : M < μ) (hμ : G.g i j = μ * (2 + G.R i j))
    (ha : a ∈ G.X i j) :
    G.g i a + μ * (1 - G.R i a + 2 * G.t i j a) < 2 * G.dotY i j a := by
  obtain ⟨_, hne, hna⟩ := X_mem ha
  have hmiss : G.g j a < μ * (1 + G.R j a) :=
    (hb j a hne.symm hna).trans_lt
      (mul_lt_mul_of_pos_right hM (by linarith [G.R_nonneg j a]))
  have hr : G.R j a = G.R i j + G.R i a - 2 * G.t i j a := by
    unfold R t y
    rw [G.symmetric j i, G.symmetric a j, G.symmetric a i]
    ring
  have hg : G.g j a = G.g i j + G.g i a - 2 * G.dotY i j a := by
    unfold g dotY
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl (fun w _ => by unfold y; ring)
  rw [hg, hr] at hmiss
  linarith

lemma affine_sum {A B : ℝ} (hij : j ∈ G.N i) (hq : 0 < G.q i j)
    (hi : ∀ a ∈ G.X i j, A + B * G.t i j a < 2 * G.dotY i j a)
    (hj : ∀ a ∈ G.X j i, A + B * G.t j i a < 2 * G.dotY j i a) :
    G.q i j * A + B * (2 - G.δ i j * G.R i j) <
      2 * (G.R i j - G.δ i j * G.g i j) := by
  have hs :
      (∑ a ∈ G.X i j, (A + B * G.t i j a)) +
      (∑ a ∈ G.X j i, (A + B * G.t j i a)) <
      (∑ a ∈ G.X i j, 2 * G.dotY i j a) +
      (∑ a ∈ G.X j i, 2 * G.dotY j i a) := by
    by_cases h : (G.X i j).Nonempty
    · exact add_lt_add_of_lt_of_le (sum_lt_sum_of_nonempty h hi)
        (sum_le_sum (fun a ha => (hj a ha).le))
    · have h' : (G.X j i).Nonempty := by
        by_contra hn
        simp [q, not_nonempty_iff_eq_empty.mp h, not_nonempty_iff_eq_empty.mp hn] at hq
      exact add_lt_add_of_le_of_lt (sum_le_sum (fun a ha => (hi a ha).le))
        (sum_lt_sum_of_nonempty h' hj)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hs
  rw [← X_t hij, ← X_dot hij]
  unfold q; linarith only [hs]

lemma affine_first {M μ : ℝ} (hm : 0 ≤ M) (hb : G.bounds M)
    (hM : M < μ) (hμ : G.g i j = μ * (2 + G.R i j)) (a : V)
    (ha : a ∈ G.X i j) :
    0 + 2 * μ * G.t i j a < 2 * G.dotY i j a := by
  have hc := missing_compare hb hM hμ ha
  have hr := R_edge (X_mem ha).1
  have hg : 0 ≤ G.g i a := sum_nonneg (fun _ _ => sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hr (hm.trans hM.le)]

/- The local harmonicity estimate.  The neighbor a is absent from N(j),
so no squares are reused. -/
lemma harm_CS (hij : j ∈ G.N i) (ha : a ∈ G.X i j) :
    (G.d j * G.y i a j - G.y i a i)^2 ≤
      (G.d j - 1) * (G.g i a - (G.y i a i)^2 - (G.y i a j)^2 - (G.y i a a)^2) := by
  let s := (G.N j).erase i
  let f := G.y i a
  have hji := G.symm hij
  obtain ⟨hai, haj, ha'⟩ := X_mem ha
  have hs : (s.card : ℝ) + 1 = G.d j := by
    unfold s d; exact_mod_cast card_erase_add_one hji
  have hs' : 0 ≤ G.d j - 1 := by
    rw [← hs]; simp
  have h₁ : (∑ u ∈ s, f u) = G.d j * f j - f i := by
    have h := G.dipole i a j
    simp [sum_sub_distrib, (ne_of_edge hij).symm, haj.symm] at h
    have he : f i + (∑ u ∈ s, f u) = ∑ u ∈ G.N j, f u :=
      add_sum_erase _ f hji
    unfold f d at *
    linarith
  have h₂ : (∑ u ∈ s, (f u)^2) ≤ G.g i a - (f i)^2 - (f j)^2 - (f a)^2 := by
    have h := sum_le_sum_of_subset_of_nonneg
      (show insert a (insert j (insert i s)) ⊆ univ by exact subset_univ _)
      (f := fun u => (f u)^2) (fun _ _ _ => sq_nonneg _)
    have hi : i ∉ s := notMem_erase _ _
    have hj : j ∉ insert i s := by simp [s, (ne_of_edge hij).symm, G.loopless j]
    have hx : a ∉ insert j (insert i s) := by
      simp [s, haj, (ne_of_edge hai).symm, ha']
    rw [sum_insert hx, sum_insert hj, sum_insert hi] at h
    change _ ≤ (∑ u, (f u)^2) - _ - _ - _
    linarith
  have hc := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, h₁] at hc
  rw [show (s.card : ℝ) = G.d j - 1 by linarith] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left h₂ hs')

lemma harm_bound {b c e d f l : ℝ}
    (hd : 2 ≤ d) (hl : l * (d-1) ≤ 1)
    (hc : (d*c-b)^2 ≤ (d-1)*(f-b^2-c^2-e^2)) :
    (1+l)*(b-c)^2 + 3*c^2 + e^2 ≤ f := by
  apply le_of_mul_le_mul_left _ (show 0 < d-1 by linarith)
  have h₁ := mul_le_mul_of_nonneg_right hl (sq_nonneg (b-c))
  have h₂ := mul_nonneg (show 0 ≤ d-2 by linarith) (sq_nonneg c)
  have h₃ := mul_nonneg (show 0 ≤ d-1 by linarith) h₂
  nlinarith only [hc, h₁, h₃]

lemma harm_quadratic (hij : j ∈ G.N i) (hd : 2 ≤ G.d j)
    (ha : a ∈ G.X i j) (μ : ℝ) :
    (1+1/(G.q i j + G.δ i j - 2))*(G.t i j a)^2 +
      μ * G.t i j a - μ^2/3 ≤ G.g i a - μ * G.R i a + 2 * μ * G.t i j a := by
  have dh := d_upper (G.symm hij)
  rw [G.q_symm i j, G.δ_symm i j] at dh
  have hl : 1/(G.q i j + G.δ i j - 2) * (G.d j - 1) ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul]
    exact (div_le_one (by linarith)).mpr (by linarith)
  have b := harm_bound hd hl (harm_CS hij ha)
  unfold R t
  nlinarith only [b, sq_nonneg (G.y i a j - μ/6),
    sq_nonneg (G.y i a a + μ/2)]

/- Scalar endgame. It is enough to support the quadratic at its
tangent points, using the inequality at z=0 to control q first. -/
lemma scalar_range {δ R μ : ℝ} (hd : 2 ≤ δ) (hm : 0 < μ)
    (hg : R^2 ≤ 2*(μ*(2+R))) (hu : 2*(δ+1)*μ < R) :
    0 < R ∧ R < 1 ∧ 0 < 2 - δ*R ∧ 6*μ ≤ R := by
  have h6 : 6*μ ≤ R := by nlinarith only [hu, mul_le_mul_of_nonneg_right hd hm.le]
  have hr : 0 < R := by linarith
  have ht : 0 < 2 - δ*R := by
    apply pos_of_mul_pos_right _ hr.le
    have h1 := mul_lt_mul_of_pos_right hu (show 0 < 2+R by linarith)
    have h2 := mul_le_mul_of_nonneg_left hg (show 0 ≤ δ+1 by linarith)
    nlinarith only [h1, h2]
  exact ⟨hr, by nlinarith only [ht, mul_le_mul_of_nonneg_right hd hr.le], ht, h6⟩

lemma cap {δ R μ q : ℝ} (hd : 2 ≤ δ) (hr : 0 < R) (hr' : R < 1)
    (hm : 0 < μ) (h6 : 6*μ ≤ R) (hq : 0 < q)
    (hg : R^2 ≤ 2*(μ*(2+R))) (ht : 0 < 2 - δ*R)
    (hs : q * (μ * (1 - μ/3)) + μ * (2 - δ*R) < R*(2-δ*R)) :
    R/9 ≤ 1/(q+δ-2) := by
  have h90 : (9/10)*μ ≤ μ*(1-μ/3) := by
    nlinarith only [mul_le_mul_of_nonneg_left (show μ ≤ 1/6 by linarith) hm.le]
  have hq' : q*(9/10)*μ < R*(2-δ*R) := by
    linarith only [hs, mul_le_mul_of_nonneg_left h90 hq.le, mul_pos hm ht]
  have hqr : q*R < (10/9)*(4+2*R)*(2-δ*R) := by
    apply lt_of_mul_lt_mul_left _ hr.le
    have h1 := mul_lt_mul_of_pos_left hq' (show 0 < (10/9)*(4+2*R) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hg hq.le
    nlinarith only [h1, h2]
  have hδ := mul_nonneg (show 0 ≤ δ-2 by linarith) hr.le
  have hδ' := mul_nonneg (show 0 ≤ (10/9)*(4+2*R)-1 by linarith) hδ
  have hcap : R*(q+δ-2) < 9 := by
    nlinarith only [hqr, hδ', hr, sq_nonneg R]
  rw [le_div_iff₀ (show 0 < q+δ-2 by linarith)]
  linarith

lemma endgame {δ R μ q l : ℝ} (hr : 0 < R) (hr' : R < 1)
    (hm : 0 < μ) (h6 : 6*μ ≤ R) (hq : 0 < q)
    (hg : R^2 ≤ 2*(μ*(2+R))) (hl : R/9 ≤ l)
    (hs : ∀ z : ℝ, q*(μ*(1-μ/3) - (1+l)*z^2) +
      (μ+2*(1+l)*z)*(2-δ*R) < R*(2-δ*R)) : False := by
  have hμ : μ ≤ 1/6 := by linarith
  have h1 : 1 + μ/4 ≤ (1+l)*(1-μ/3) := by
    have h' := mul_le_mul_of_nonneg_right hl (show 0 ≤ 1-μ/3 by linarith)
    have h'' := mul_le_mul_of_nonneg_right h6 hr.le
    nlinarith only [h', h'', h6, hr, mul_le_mul_of_nonneg_left hr'.le hr.le]
  have h2 : (R-μ)^2 ≤ 4*(1+l)*(μ*(1-μ/3)) := by
    nlinarith only [hg, mul_le_mul_of_nonneg_left h1 hm.le]
  let z := (R-μ)/(2*(1+l))
  have hl' : 0 < 1+l := by linarith
  have hz : 2*(1+l)*z = R-μ := by
    exact mul_div_cancel₀ _ (by positivity)
  have hz' : μ+2*(1+l)*z = R := by linarith
  have h3 : 0 ≤ μ*(1-μ/3) - (1+l)*z^2 := by
    rw [← hz] at h2
    apply nonneg_of_mul_nonneg_right _ hl'
    nlinarith only [h2]
  have h4 := hs z
  rw [hz'] at h4
  linarith only [h4, mul_nonneg hq.le h3]

lemma affine_final {M μ : ℝ} (hb : G.bounds M) (hM : M < μ)
    (hμ : G.g i j = μ * (2 + G.R i j)) (hij : j ∈ G.N i)
    (hd : 2 ≤ G.d j) (z : ℝ) (a : V) (ha : a ∈ G.X i j) :
    μ*(1-μ/3) - (1+1/(G.q i j + G.δ i j - 2))*z^2 +
    (μ+2*(1+1/(G.q i j + G.δ i j - 2))*z)*G.t i j a < 2 * G.dotY i j a := by
  have b := missing_compare hb hM hμ ha
  have b' := harm_quadratic hij hd ha μ
  have h : 0 ≤ 1+1/(G.q i j + G.δ i j - 2) := by
    have dh := d_upper (G.symm hij)
    rw [G.q_symm i j, G.δ_symm i j] at dh
    have : 0 < G.q i j + G.δ i j - 2 := by linarith
    positivity
  nlinarith only [b, b', mul_nonneg h (sq_nonneg (G.t i j a-z))]

/-- For any finite symmetric Green matrix, the normalized squared
distance on a present edge is bounded by the best missing-pair score.
The term 2 rather than 1 compensates for exclusion of the edge. -/
theorem adjacent (M : ℝ) (hm : 0 ≤ M)
    (hn : ∃ a b, a ≠ b ∧ b ∉ G.N a)
    (hb : G.bounds M) (hij : j ∈ G.N i) :
    G.g i j ≤ M * (2 + G.R i j) := by
  by_cases hq : 0 < G.q i j
  · by_contra! no
    have hr0 := G.R_nonneg i j
    have hp : 0 < 2 + G.R i j := by linarith
    let μ := G.g i j / (2 + G.R i j)
    have hM : M < μ := (lt_div_iff₀ hp).mpr no
    have hμ : G.g i j = μ * (2 + G.R i j) := (div_mul_cancel₀ _ hp.ne').symm
    have hμ' : G.g j i = μ * (2 + G.R j i) := by
      rw [G.g_symm i j, G.R_symm i j]; exact hμ
    have hμ0 := hm.trans_lt hM
    have hd := G.δ_lower i j
    have hh := G.rg i j (ne_of_edge hij)
    have hgr : (G.R i j)^2 ≤ 2*(μ*(2+G.R i j)) := by rwa [← hμ]
    have hu : 2*(G.δ i j+1)*μ < G.R i j := by
      have hs := affine_sum hij hq (affine_first hm hb hM hμ) (affine_first hm hb hM hμ')
      rw [hμ] at hs
      linarith only [hs]
    obtain ⟨hr,hr',ht,h6⟩ := scalar_range hd hμ0 hgr hu
    have hdj := degree_of_R_lt (G.symm hij) (by rwa [G.R_symm i j])
    have hdi := degree_of_R_lt hij hr'
    let l := 1/(G.q i j + G.δ i j - 2)
    have hs (z : ℝ) : G.q i j*(μ*(1-μ/3) - (1+l)*z^2) +
        (μ+2*(1+l)*z)*(2-G.δ i j*G.R i j) < G.R i j*(2-G.δ i j*G.R i j) := by
      have hj := affine_final hb hM hμ' (G.symm hij) hdi z
      rw [G.q_symm i j, G.δ_symm i j] at hj
      refine (affine_sum hij hq (affine_final hb hM hμ hij hdj z) hj).trans_le ?_
      nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ G.δ i j by linarith)]
    have hl : G.R i j / 9 ≤ l :=
      cap hd hr hr' hμ0 h6 hq hgr ht (by simpa using hs 0)
    exact endgame hr hr' hμ0 h6 hq hgr hl hs
  · exact twins hm hb hn hij (le_of_not_gt hq)

#print axioms KirchhoffAdjacent.Green.adjacent

end Green
end
end KirchhoffAdjacent

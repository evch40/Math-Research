import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
open Finset Complex
open scoped ComplexConjugate
noncomputable section
namespace NormalParts

/-!
For m=3,4 the complex system in §3 has only the trivial solution.
K includes the positive coupling. The geometric hypotheses are expressed
by injectivity of the centres and independence of all columns but one
in the specified moment matrix.
-/
variable {α : Type} [Fintype α]

def act (K : α → α → ℂ) (x : α → ℂ) (i : α) := ∑ j, K i j * x j

def Sol (K : α → α → ℂ) (d u v : α → ℂ) :=
  (∀ i, d i * u i = act K v i) ∧ (∀ i, conj (d i) * v i = -act K u i)

def Nonzero (u v : α → ℂ) := ∃ i, u i ≠ 0 ∨ v i ≠ 0

structure Model (K : α → α → ℂ) (d : α → ℂ) (c : ℂ) : Prop where
  real : ∀ i j, conj (K i j) = K i j
  skew : ∀ i j, K i j = -K j i
  full : ∀ {i j}, i ≠ j → K i j ≠ 0
  sep : Function.Injective d
  size : Fintype.card α = 3 ∨
    (Fintype.card α = 4 ∧ ∀ x i, act K (act K x) i = -c * x i)

variable {K : α → α → ℂ} {d u v : α → ℂ} {c : ℂ}

lemma mix (sol : Sol K d u v) (a : ℂ) :
    Sol K d (fun i => a * u i) (fun i => a * v i) := by
  have aux (x : α → ℂ) (i : α) :
      act K (fun j => a * x j) i = a * act K x i := by
    unfold act
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  constructor
  · intro i
    rw [aux, ← sol.1 i]
    ring
  · intro i
    rw [aux, ← neg_eq_iff_eq_neg.mpr (sol.2 i)]
    ring

lemma plus {u' v' : α → ℂ} (s : Sol K d u v) (t : Sol K d u' v') :
    Sol K d (fun i => u i + u' i) (fun i => v i + v' i) := by
  have aux (x y : α → ℂ) (i : α) :
      act K (fun j => x j + y j) i = act K x i + act K y i := by
    simp only [act, mul_add, Finset.sum_add_distrib]
  constructor
  · intro i
    rw [mul_add, s.1 i, t.1 i, aux]
  · intro i
    rw [mul_add, s.2 i, t.2 i, aux]
    ring

lemma turn (h : Model K d c) (s : Sol K d u v) :
    Sol K d (fun i => -conj (v i)) (fun i => conj (u i)) := by
  constructor
  · intro i
    have e := congrArg (starRingEnd ℂ) (s.2 i)
    simp only [act, map_sum, map_neg, map_mul, h.real, starRingEnd_apply,
      star_star] at e
    simp only [act, mul_neg]
    rw [neg_eq_iff_eq_neg]
    exact e
  · intro i
    have e := congrArg (starRingEnd ℂ) (s.1 i)
    simp only [act, map_sum, map_mul, h.real] at e
    simp only [act, mul_neg, Finset.sum_neg_distrib, neg_neg]
    exact e

lemma pivot (h : Model K d c) (s : Sol K d u v) (hn : Nonzero u v)
    (p : α) : ∃ U V, Sol K d U V ∧ Nonzero U V ∧ U p = 0 := by
  by_cases hp : u p = 0
  · exact ⟨u, v, s, hn, hp⟩
  let t := plus (mix s (conj (v p))) (mix (turn h s) (u p))
  refine ⟨_, _, t, ⟨p, Or.inr ?_⟩, ?_⟩
  · intro e
    have k := congrArg Complex.re e
    have r := Complex.normSq_pos.mpr hp
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.zero_re, Complex.normSq_apply] at k r
    nlinarith [sq_nonneg (v p).re, sq_nonneg (v p).im]
  · ring


lemma skew_pair (h : Model K d c) (x y : α → ℂ) :
    (∑ i, x i * act K y i) = -(∑ i, y i * act K x i) := by
  simp only [act, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.skew i j]
  ring

def Sep (d : α → ℂ) (c : ℂ) (p : α) :=
  ∀ w : α → ℂ, w p = 0 →
    (∑ i, d i * w i) = 0 →
    (∑ i, conj (d i) * w i) = 0 →
    (Fintype.card α = 3 ∨ (∑ i, (d i * conj (d i) + c) * w i) = 0) →
    ∀ i, w i = 0

lemma products (h : Model K d c) (s : Sol K d u v)
    (p : α) (sp : Sep d c p) (hp : u p = 0) : ∀ i, u i * v i = 0 := by
  apply sp (fun i => u i * v i) (by rw [hp, zero_mul])
  · have e := skew_pair h v v
    have t : (∑ i, v i * act K v i) = 0 := by
      apply (mul_eq_zero.mp (show (2 : ℂ) * (∑ i, v i * act K v i) = 0 by
        rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp e)).resolve_left
      norm_num
    refine Eq.trans (Finset.sum_congr rfl ?_) t
    intro i _
    rw [← s.1 i]
    ring
  · have e := skew_pair h u u
    have t : (∑ i, u i * act K u i) = 0 := by
      apply (mul_eq_zero.mp (show (2 : ℂ) * (∑ i, u i * act K u i) = 0 by
        rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp e)).resolve_left
      norm_num
    refine Eq.trans (Finset.sum_congr rfl ?_) (show (∑ i, -(u i * act K u i)) = 0 by rw [Finset.sum_neg_distrib,t,neg_zero])
    intro i _
    rw [← mul_assoc, mul_comm (conj (d i)), mul_assoc, s.2 i, mul_neg]
  · rcases h.size with h3 | ⟨_, ho⟩
    · exact Or.inl h3
    right
    have e := skew_pair h (act K v) u
    have t : (∑ i, (-(act K v i * act K u i) + c * (u i * v i))) = 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, e, neg_neg, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by rw [ho]; ring
    refine Eq.trans (Finset.sum_congr rfl ?_) t
    intro i _
    rw [← s.1 i, ← neg_eq_iff_eq_neg.mpr (s.2 i)]
    ring


open scoped Classical

def nz (x : α → ℂ) := Finset.univ.filter fun i => x i ≠ 0

@[simp]
lemma mem_nz {x : α → ℂ} {i : α} : i ∈ nz x ↔ x i ≠ 0 := by simp [nz]

lemma singleton_act {p : α} (hx : nz u = {p}) (i : α) :
    act K u i = K i p * u p := by
  apply Finset.sum_eq_single_of_mem p (Finset.mem_univ _)
  intro j _ hj
  have h : u j = 0 := by
    by_contra hh
    have he := mem_nz.mpr hh
    rw [hx, Finset.mem_singleton] at he
    exact hj he
  rw [h,mul_zero]

lemma nonempty_left (h : Model K d c) (s : Sol K d u v)
    (hn : Nonzero u v) : (nz u).Nonempty := by
  by_contra no
  have hu (i) : u i = 0 := by
    by_contra e
    exact no ⟨i, mem_nz.mpr e⟩
  obtain ⟨i, hi⟩ := hn
  have hv : v i ≠ 0 := hi.resolve_left (not_not.mpr (hu i))
  have dz (k : α) (hk : v k ≠ 0) : d k = 0 := by
    have e := s.2 k
    simp [act, hu] at e
    exact e.resolve_right hk
  have he : nz v = {i} := by
    ext j
    rw [mem_nz, Finset.mem_singleton]
    exact ⟨fun hj => h.sep ((dz j hj).trans (dz i hv).symm), fun ej => ej.symm ▸ hv⟩
  have hc : 1 < Fintype.card α := by
    rcases h.size with c3 | ⟨c4,_⟩ <;> omega
  obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card hc i
  have e := s.1 j
  rw [hu j, mul_zero, singleton_act he] at e
  exact mul_ne_zero (h.full hj) hv e.symm

lemma no_pair (h : Model K d c) (s : Sol K d u v)
    (w : ∀ i, u i * v i = 0) : (nz u).card ≠ 2 := by
  intro e
  obtain ⟨i,j,hij,hp⟩ := Finset.card_eq_two.mp e
  have hi : u i ≠ 0 := mem_nz.mp (by rw [hp]; simp)
  have hj : u j ≠ 0 := mem_nz.mp (by rw [hp]; simp)
  have vi := (mul_eq_zero.mp (w i)).resolve_left hi
  have ki : K i i = 0 := by
    have hr := h.skew i i
    exact (mul_eq_zero.mp (show (2 : ℂ) * K i i = 0 by
      rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hr)).resolve_left (by norm_num)
  have ke : act K u i = K i j * u j := by
    apply Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    intro k _ nk
    by_cases uk : u k = 0
    · rw [uk,mul_zero]
    · have hk := mem_nz.mpr uk
      rw [hp,Finset.mem_insert, Finset.mem_singleton] at hk
      rw [hk.resolve_right nk,ki,zero_mul]
  have e' := s.2 i
  rw [vi,mul_zero,ke] at e'
  exact mul_ne_zero (h.full hij) hj (neg_eq_zero.mp e'.symm)


lemma turned (h : Model K d c) (s : Sol K d u v)
    (hn : Nonzero u v) (w : ∀ i, u i * v i = 0) :
    ∃ U V, Sol K d U V ∧ Nonzero U V ∧ (∀ i, U i * V i = 0) ∧ nz U = nz v := by
  refine ⟨_,_,turn h s, ?_, ?_, ?_⟩
  · obtain ⟨i,hi⟩ := hn
    exact ⟨i, by simpa using hi.symm⟩
  · intro i
    rw [neg_mul, mul_comm, ← map_mul, w, map_zero, neg_zero]
  · ext i
    simp

lemma separated {x y : α → ℂ} (w : ∀ i, x i * y i = 0) :
    (nz x).card + (nz y).card ≤ Fintype.card α := by
  have h : Disjoint (nz x) (nz y) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact mul_ne_zero (mem_nz.mp hi) (mem_nz.mp hj) (w i)
  rw [← Finset.card_union_of_disjoint h]
  apply Finset.card_le_univ

lemma no_singleton (h : Model K d c) (hc : c ≠ 0) (s : Sol K d u v)
    (hn : Nonzero u v) (w : ∀ i, u i * v i = 0) : (nz u).card ≠ 1 := by
  intro e
  obtain ⟨i, he⟩ := Finset.card_eq_one.mp e
  have ui : u i ≠ 0 := mem_nz.mp (by rw [he]; simp)
  have kv (j) (hj : j ≠ i) : act K u j ≠ 0 := by
    rw [singleton_act he]
    exact mul_ne_zero (h.full hj) ui
  rcases h.size with h3 | ⟨h4,ho⟩
  · have ss : (Finset.univ.erase i) ⊆ nz v := by
      intro j hj
      apply mem_nz.mpr
      intro z
      have hj' := s.2 j
      rw [z, mul_zero] at hj'
      exact kv j (Finset.mem_erase.mp hj).1 (neg_eq_zero.mp hj'.symm)
    have t := Finset.card_le_card ss
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at t
    have t' := separated w
    obtain ⟨U,V,hs,_,hw,heq⟩ := turned h s hn w
    have bad := no_pair h hs hw
    rw [heq] at bad
    omega
  · have prop (j) (hj : j ≠ i) : conj (d j) * d i = c := by
      have a : d i * act K u j = -c * v j := by
        rw [← ho v j]
        unfold act
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        change d i * (K j k * u k) = K j k * act K v k
        rw [← s.1 k]
        by_cases eq : k = i
        · rw [eq]; ring
        have uk : u k = 0 := by
          by_contra z
          have z' := mem_nz.mpr z
          rw [he,Finset.mem_singleton] at z'
          exact eq z'
        rw [uk]; ring
      apply mul_right_cancel₀ (kv j hj)
      rw [mul_assoc,a]
      have ej := s.2 j
      rw [← neg_eq_iff_eq_neg.mpr ej]
      ring
    let S := Finset.univ.erase i
    have ns : S.card = 3 := by
      unfold S
      rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,h4]
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show S.card > 0 by omega)
    have nk : 0 < (S.erase j).card := by
      rw [Finset.card_erase_of_mem hj, ns]
      decide
    obtain ⟨k,hk⟩ := Finset.card_pos.mp nk
    have ej := prop j (Finset.mem_erase.mp hj).1
    have ek := prop k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have di : d i ≠ 0 := fun e0 => hc (by rw [← ej,e0,mul_zero])
    have eq := mul_right_cancel₀ di (ek.trans ej.symm)
    have eq' : d k = d j := by simpa using congrArg (starRingEnd ℂ) eq
    exact (Finset.mem_erase.mp hk).1 (h.sep eq')

theorem no_solution (h : Model K d c) (hc : c ≠ 0)
    (p : α) (sp : Sep d c p) (s : Sol K d u v) : ¬ Nonzero u v := by
  intro hn
  obtain ⟨U,V,sol,nz',up⟩ := pivot h s hn p
  have w := products h sol p sp up
  obtain ⟨U',V',sol',ne',w',eq⟩ := turned h sol nz' w
  have a := Finset.card_pos.mpr (nonempty_left h sol nz')
  have b := Finset.card_pos.mpr (nonempty_left h sol' ne')
  have d₁ := no_singleton h hc sol nz' w
  have d₂ := no_singleton h hc sol' ne' w'
  have e₁ := no_pair h sol w
  have e₂ := no_pair h sol' w'
  have z := separated w
  rw [eq] at b d₂ e₂
  rcases h.size with h3 | ⟨h4,_⟩ <;> omega



/-- Affine independence of the centres (m=3), or their lifts to the
    paraboloid (m=4), in complex coordinates. -/
def Geometry (a : α → ℂ) :=
  ∀ x : α → ℂ, (∑ i, x i) = 0 →
    (∑ i, a i * x i) = 0 → (∑ i, conj (a i) * x i) = 0 →
    (Fintype.card α = 3 ∨ (∑ i, a i * conj (a i) * x i) = 0) →
    ∀ i, x i = 0

lemma moment_combine (b f g : α → ℂ) (k l : ℂ)
    (hf : (∑ i, b i * f i) = 0) (hg : (∑ i, b i * g i) = 0) :
    (∑ i, b i * (k * f i - l * g i)) = 0 := by
  calc
    _ = ∑ i, (k * (b i * f i) - l * (b i * g i)) :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hf, hg]; ring

lemma separating_index [Nonempty α] (g : Geometry d) (c : ℂ) :
    ∃ p, Sep d c p := by
  let Q := fun x : α → ℂ =>
    (∑ i, d i * x i) = 0 ∧ (∑ i, conj (d i) * x i) = 0 ∧
    (Fintype.card α = 3 ∨ (∑ i, (d i * conj (d i) + c) * x i) = 0)
  have inj (x : α → ℂ) (hx : Q x) (h0 : (∑ i, x i) = 0) : ∀ i, x i = 0 := by
    apply g x h0 hx.1 hx.2.1
    rcases hx.2.2 with h3 | he
    · exact Or.inl h3
    · simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, h0, mul_zero, add_zero] at he
      exact Or.inr he
  by_cases h : ∃ f, Q f ∧ ∃ i, f i ≠ 0
  · obtain ⟨f, hf, i, hi⟩ := h
    refine ⟨i, ?_⟩
    intro x xi x1 x2 x3
    let y := fun j => (∑ k, x k) * f j - (∑ k, f k) * x j
    have hy : Q y := by
      refine ⟨moment_combine _ _ _ _ _ hf.1 x1, moment_combine _ _ _ _ _ hf.2.1 x2, ?_⟩
      rcases hf.2.2 with h3 | e
      · exact Or.inl h3
      rcases x3 with h3 | e'
      · exact Or.inl h3
      · exact Or.inr (moment_combine _ _ _ _ _ e e')
    have ys : (∑ j, y j) = 0 := by
      unfold y
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    have yi := inj y hy ys i
    simp only [y, xi, mul_zero, sub_zero] at yi
    exact inj x ⟨x1,x2,x3⟩ ((mul_eq_zero.mp yi).resolve_right hi)
  · refine ⟨Classical.arbitrary α, ?_⟩
    intro x _ x1 x2 x3 i
    by_contra e
    exact h ⟨x, ⟨x1,x2,x3⟩, i, e⟩

lemma translate {a : α → ℂ} (g : Geometry a) (z : ℂ) :
    Geometry (fun i => z - a i) := by
  intro x h0 h1 h2 h3
  simp only [sub_mul, map_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
    h0, mul_zero, zero_sub, neg_eq_zero] at h1 h2
  apply g x h0 h1 h2
  rcases h3 with eq | h3
  · exact Or.inl eq
  right
  have he : (∑ i, (z - a i) * conj (z - a i) * x i) =
      z * conj z * ∑ i, x i - conj z * ∑ i, a i * x i -
      z * ∑ i, conj (a i) * x i + ∑ i, a i * conj (a i) * x i := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [map_sub]; ring
  rw [he, h0, h1, h2] at h3
  simpa using h3

def K3 (t : ℝ) : Fin 3 → Fin 3 → ℂ :=
  ![![0,t,t],![-t,0,t],![-t,-t,0]]
def K4 (t : ℝ) : Fin 4 → Fin 4 → ℂ :=
  ![![0,t,t,t],![-t,0,t,-t],![-t,-t,0,t],![-t,t,-t,0]]

lemma enum3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
lemma enum4 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

theorem six (a : Fin 3 → ℂ) (g : Geometry a) (ha : Function.Injective a)
    (z : ℂ) (t : ℝ) (ht : t ≠ 0) (U V : Fin 3 → ℂ)
    (s : Sol (K3 t) (fun i => z - a i) U V) : ¬ Nonzero U V := by
  have h : Model (K3 t) (fun i => z - a i) 1 := by
    constructor
    · intro i j
      rcases enum3 i with rfl | rfl | rfl <;>
        rcases enum3 j with rfl | rfl | rfl <;> simp [K3]
    · intro i j
      rcases enum3 i with rfl | rfl | rfl <;>
        rcases enum3 j with rfl | rfl | rfl <;> simp [K3]
    · intro i j
      rcases enum3 i with rfl | rfl | rfl <;>
        rcases enum3 j with rfl | rfl | rfl <;> simp [K3, ht]
    · exact fun i j e => ha (sub_right_injective e)
    · exact Or.inl (Fintype.card_fin 3)
  obtain ⟨p,sp⟩ := separating_index (translate g z) 1
  exact no_solution h one_ne_zero p sp s

theorem eight (a : Fin 4 → ℂ) (g : Geometry a) (ha : Function.Injective a)
    (z : ℂ) (t : ℝ) (ht : t ≠ 0) (U V : Fin 4 → ℂ)
    (s : Sol (K4 t) (fun i => z - a i) U V) : ¬ Nonzero U V := by
  have h : Model (K4 t) (fun i => z - a i) (3 * (t : ℂ)^2) := by
    constructor
    · intro i j
      rcases enum4 i with rfl | rfl | rfl | rfl <;>
        rcases enum4 j with rfl | rfl | rfl | rfl <;> simp [K4]
    · intro i j
      rcases enum4 i with rfl | rfl | rfl | rfl <;>
        rcases enum4 j with rfl | rfl | rfl | rfl <;> simp [K4]
    · intro i j
      rcases enum4 i with rfl | rfl | rfl | rfl <;>
        rcases enum4 j with rfl | rfl | rfl | rfl <;> simp [K4, ht]
    · exact fun i j e => ha (sub_right_injective e)
    · refine Or.inr ⟨Fintype.card_fin 4, ?_⟩
      intro x i
      rcases enum4 i with rfl | rfl | rfl | rfl <;>
        simp [act,Fin.sum_univ_four,K4] <;> ring
  obtain ⟨p,sp⟩ := separating_index (translate g z) (3 * (t : ℂ)^2)
  exact no_solution h (by simp [ht]) p sp s

/-- The original real-linear eigenproblem on two half-vectors. -/
def Eigen (K : α → α → ℂ) (a x y : α → ℂ) (z : ℂ) :=
  (∀ i, a i * x i + act K (fun j => conj (y j)) i = z * x i) ∧
  (∀ i, a i * y i - act K (fun j => conj (x j)) i = z * y i) ∧
  Nonzero x y

lemma convert_eigen (hr : ∀ i j, conj (K i j) = K i j) {a x y : α → ℂ} {z : ℂ}
    (e : Eigen K a x y z) :
    Sol K (fun i => z - a i) x (fun i => conj (y i)) ∧
      Nonzero x (fun i => conj (y i)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    rw [sub_mul, ← e.1 i]
    ring
  · intro i
    have t := congrArg (starRingEnd ℂ) (e.2.1 i)
    simp only [act, map_sub, map_mul, map_sum, hr, starRingEnd_apply, star_star] at t
    rw [map_sub, sub_mul]
    simp only [act, starRingEnd_apply]
    rw [← t]
    ring
  · obtain ⟨i,hi⟩ := e.2.2
    exact ⟨i,by simpa using hi⟩

theorem six_empty (a : Fin 3 → ℂ) (g : Geometry a) (ha : Function.Injective a)
    (t : ℝ) (ht : t ≠ 0) (x y : Fin 3 → ℂ) (z : ℂ) :
    ¬ Eigen (K3 t) a x y z := by
  intro e
  have hr : ∀ i j, conj (K3 t i j) = K3 t i j := by
    intro i j
    rcases enum3 i with rfl | rfl | rfl <;>
      rcases enum3 j with rfl | rfl | rfl <;> simp [K3]
  obtain ⟨s,h⟩ := convert_eigen hr e
  exact six a g ha z t ht _ _ s h

theorem eight_empty (a : Fin 4 → ℂ) (g : Geometry a) (ha : Function.Injective a)
    (t : ℝ) (ht : t ≠ 0) (x y : Fin 4 → ℂ) (z : ℂ) :
    ¬ Eigen (K4 t) a x y z := by
  intro e
  have hr : ∀ i j, conj (K4 t i j) = K4 t i j := by
    intro i j
    rcases enum4 i with rfl | rfl | rfl | rfl <;>
      rcases enum4 j with rfl | rfl | rfl | rfl <;> simp [K4]
  obtain ⟨s,h⟩ := convert_eigen hr e
  exact eight a g ha z t ht _ _ s h


/-- Affine independence already implies distinct centres. -/
theorem Geometry.injective {β : Type} [Fintype β] {a : β → ℂ} (g : Geometry a) :
    Function.Injective a := by
  classical
  intro i j heq
  by_contra h
  let b := fun k : β => (if k=i then (1:ℂ) else 0) - (if k=j then (1:ℂ) else 0)
  have hz : ∀ f : β → ℂ, f i = f j → ∑ k, f k*b k = 0 := by
    intro f hf
    simp [b, mul_sub, sum_sub_distrib, hf]
  have hb := g b (by simp [b, sum_sub_distrib]) (hz a heq)
    (hz _ (by simp [heq])) (Or.inr (hz _ (by simp [heq]))) i
  simp [b,h] at hb

/-- Explicit noncollinear triple. -/
theorem six_example (x y : Fin 3 → ℂ) (z : ℂ) :
    ¬ Eigen (K3 1) ![0,1,I] x y z := by
  have g : Geometry ![0,1,I] := by
    intro b h0 h1 h2 _ k
    simp [Fin.sum_univ_three] at h0 h1 h2
    have t : b 1 = 0 := by linear_combination h1/2 + h2/2
    have w : b 2 = 0 := by simpa [t, I_ne_zero] using h1
    rcases enum3 k with rfl|rfl|rfl <;> simp_all
  exact six_empty _ g g.injective 1 one_ne_zero x y z

/-- Explicit four centres on no circle or line. -/
theorem eight_example (x y : Fin 4 → ℂ) (z : ℂ) :
    ¬ Eigen (K4 1) ![0,1,I,2] x y z := by
  have g : Geometry ![0,1,I,2] := by
    intro b h0 h1 h2 h3 k
    simp [Fin.sum_univ_four, map_ofNat] at h0 h1 h2 h3
    have u : I*b 2 = 0 := by linear_combination h1/2 - h2/2
    have v : b 2 = 0 := by simpa [I_ne_zero] using u
    simp [v] at h1 h3
    have w : b 3 = 0 := by linear_combination h3/2 - h1/2
    have t : b 1 = 0 := by simpa [w] using h1
    rcases enum4 k with rfl|rfl|rfl|rfl <;> simp_all
  exact eight_empty _ g g.injective 1 one_ne_zero x y z

#print axioms six_example
#print axioms eight_example

#print axioms pivot
#print axioms products
#print axioms no_singleton
#print axioms no_solution
#print axioms separating_index
#print axioms translate
#print axioms six
#print axioms eight
#print axioms six_empty
#print axioms eight_empty
end NormalParts

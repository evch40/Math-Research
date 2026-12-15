import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Module
open scoped BigOperators
noncomputable section
namespace FourTranslates

/-!
Signed-diagonal tests for single-mask finite Gabor phase retrieval.

Matrices are curried functions on two copies of Fin n. Rank is the
dimension of the span of their columns. No positivity, self-adjointness
or decomposition into outer products is assumed.

The general theorem uses independence of small diagonal column sets
as an explicit hypothesis. The two-row theorem derives that independence,
including the cyclic endpoints of the limiting four-scan system.
Specialization back to physical windows is not formalized here.
-/

variable {K : Type} [Field K] {n s : ℕ}

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Array2 (K : Type) (n : ℕ) := Fin n → Fin n → K

/-- Ordinary difference, not a residue modulo n. -/
def offset (p : Cell n) : ℤ := (p.1.val : ℤ) - p.2.val

def read (H : Array2 K n) (p : Cell n) : K := H p.1 p.2

def col (H : Array2 K n) (j : Fin n) : Fin n → K := fun i => H i j

def colRank (H : Array2 K n) : ℕ :=
  finrank K (Submodule.span K (Set.range (col H)))

def aboveZero (H : Array2 K n) (d : ℤ) : Prop :=
  ∀ p : Cell n, d < offset p → read H p = 0

open Classical in
def active (H : Array2 K n) (d : ℤ) : Finset (Cell n) :=
  Finset.univ.filter fun p => offset p = d ∧ read H p ≠ 0

@[simp] theorem mem_active {H : Array2 K n} {d : ℤ} {p : Cell n} :
    p ∈ active H d ↔ offset p = d ∧ read H p ≠ 0 := by
  classical
  simp [active]

theorem top_exists {H : Array2 K n} (h : H ≠ 0) :
    ∃ d : ℤ, aboveZero H d ∧ (active H d).Nonempty := by
  classical
  let S := Finset.univ.filter fun p : Cell n => read H p ≠ 0
  have hS : S.Nonempty := by
    by_contra hn
    apply h
    funext i j
    change H i j = 0
    by_contra h0
    exact hn ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image S offset hS
  refine ⟨offset p, ?_, p, mem_active.mpr ⟨rfl,(Finset.mem_filter.mp hp).2⟩⟩
  intro q hq
  by_contra hn
  exact (not_le_of_gt hq) (hmax q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))

/-- The columns picked out by the outermost occupied diagonal are
linearly independent. The largest row with nonzero coefficient
annihilates all earlier columns. -/
theorem top_independent {H : Array2 K n} {d : ℤ} (hz : aboveZero H d) :
    LinearIndependent K (fun p : ↥(active H d) => col H p.val.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hsum q
  by_contra hq
  let S := Finset.univ.filter fun p : ↥(active H d) => g p ≠ 0
  have hS : S.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image S (fun x => x.val.1.val) hS
  have hp0 := (Finset.mem_filter.mp hp).2
  obtain ⟨hpd, hpne⟩ := mem_active.mp p.property
  have hs := congrFun hsum p.val.1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p)] at hs
  · exact (mul_ne_zero hp0 hpne) hs
  intro x _ hxp
  by_cases hx : g x = 0
  · rw [hx, zero_mul]
  have hle : x.val.1.val ≤ p.val.1.val :=
    hmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  have hxd := (mem_active.mp x.property).1
  have hlt : x.val.1.val < p.val.1.val := by
    by_contra hge
    apply hxp
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      omega
    · apply Fin.ext
      unfold offset at hxd hpd
      omega
  have hzero : col H x.val.2 p.val.1 = 0 := by
    apply hz (p.val.1,x.val.2)
    simp only [offset] at hxd ⊢
    omega
  rw [hzero, mul_zero]

theorem top_card_le_rank {H : Array2 K n} {d : ℤ} (hz : aboveZero H d) :
    (active H d).card ≤ colRank H := by
  classical
  rw [← Fintype.card_coe, ← finrank_span_eq_card (top_independent hz)]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨p,rfl⟩
  exact ⟨p.val.2, rfl⟩

section General

variable {V : Type} [AddCommGroup V] [Module K V]

/-- Vector-valued equation on one signed diagonal, with zero entries
omitted. Retaining all the zero entries makes the same sum. -/
def response (H : Array2 K n) (C : Cell n → V) (d : ℤ) : V :=
  ∑ p ∈ active H d, read H p • C p

/-- The full-spark condition used in the general rank argument. -/
def independentOnDiagonals (K : Type) [Field K] [Module K V]
    (C : Cell n → V) (s : ℕ) : Prop :=
  ∀ (d : ℤ) (S : Finset (Cell n)), S.card ≤ s → (∀ p ∈ S, offset p = d) →
    LinearIndependent K (fun p : ↥S => C p.val)

/-- No nonzero matrix of rank at most s survives the signed-diagonal
tests if each test is injective on s-sparse vectors. -/
theorem diagonal_kernel_zero {H : Array2 K n} {C : Cell n → V}
    (hr : colRank H ≤ s) (hc : independentOnDiagonals K C s)
    (hz : ∀ d : ℤ, aboveZero H d → response H C d = 0) :
    H = 0 := by
  classical
  by_contra h
  obtain ⟨d, hd, p, hp⟩ := top_exists h
  have hi := hc d (active H d) (le_trans (top_card_le_rank hd) hr)
    (fun _ hq => (mem_active.mp hq).1)
  have hs : ∑ q : ↥(active H d), read H q.val • C q.val = 0 := by
    change ∑ q ∈ (active H d).attach, read H q.val • C q.val = 0
    rw [Finset.sum_attach (active H d) (fun q => read H q • C q)]
    exact hz d hd
  have hzero := (Fintype.linearIndependent_iff.mp hi) (fun q => read H q.val) hs ⟨p,hp⟩
  exact (mem_active.mp hp).2 hzero

end General

section Four

/-- For t=0 these are the ratios of the second to first surviving
equations on a fixed ordinary diagonal. The argument of a geometric
weight is its exponent, divided by 2. The upper zero, the lower zero
and the nonzero corner on the main diagonal are all included. -/
def slope (f : ℤ → K) (p : Cell n) : K :=
  let i := (p.1.val : ℤ)
  let j := (p.2.val : ℤ)
  if j ≤ i then
    if j = 0 then
      if i = 0 then f (n-1) else 0
    else f (i+j-n-1)
  else
    if j+1 = n then 0 else f (n-3-i-j)

theorem slope_separates {f : ℤ → K} (hf : Function.Injective f)
    (hn : ∀ k, f k ≠ 0) {p q : Cell n}
    (hd : offset p = offset q) (hs : slope f p = slope f q) :
    p = q := by
  have hpi := p.1.isLt
  have hpj := p.2.isLt
  have hqi := q.1.isLt
  have hqj := q.2.isLt
  unfold offset at hd
  unfold slope at hs
  dsimp only at hs
  have key : p.1.val = q.1.val := by
    split_ifs at hs <;> first
      | omega
      | exact False.elim (hn _ hs)
      | exact False.elim (hn _ hs.symm)
      | have := hf hs; omega
  exact Prod.ext (Fin.ext key) (Fin.ext (by omega))

private theorem pair_zero {x y u v f g : K}
    (hf : f ≠ g) (hu : u ≠ 0)
    (h : x • (u,u*f) + y • (v,v*g) = (0:K × K)) : x = 0 := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero, smul_eq_mul] at h₁
  simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, smul_eq_mul] at h₂
  have hzero : x * (u * (f-g)) = 0 := by
    calc
      _ = (x * (u*f) + y * (v*g)) - (x*u + y*v)*g := by ring
      _ = 0 := by rw [h₁,h₂]; simp
  exact (mul_eq_zero.mp hzero).resolve_right (mul_ne_zero hu (sub_ne_zero.mpr hf))

private theorem pair_independent {ι : Type} [Fintype ι]
    {a f : ι → K} (hsize : Fintype.card ι ≤ 2)
    (ha : ∀ i, a i ≠ 0) (hf : Function.Injective f) :
    LinearIndependent K (fun i => (a i, a i * f i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hsum j
  have hj : j ∈ (Finset.univ : Finset ι) := Finset.mem_univ _
  have hc : (Finset.univ : Finset ι).card ≤ 2 := by simpa using hsize
  have hpos : 0 < (Finset.univ : Finset ι).card := Finset.card_pos.mpr ⟨j,hj⟩
  rcases (show (Finset.univ : Finset ι).card = 1 ∨
      (Finset.univ : Finset ι).card = 2 by omega) with h1 | h2
  · obtain ⟨u,hu⟩ := Finset.card_eq_one.mp h1
    rw [hu, Finset.sum_singleton] at hsum
    rw [hu, Finset.mem_singleton] at hj
    subst j
    have hz := congrArg Prod.fst hsum
    simp only [Prod.smul_fst, Prod.fst_zero, smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_right (ha _)
  · obtain ⟨u,v,huv,hu⟩ := Finset.card_eq_two.mp h2
    rw [hu, Finset.sum_pair huv] at hsum
    rw [hu, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact pair_zero (hf.ne huv) (ha _) hsum
    · rw [add_comm] at hsum
      exact pair_zero (hf.ne (Ne.symm huv)) (ha _) hsum

/-- The positive cyclic equations and the negative cyclic equations
after all nonnegative ordinary diagonals have been eliminated. -/
def pairColumn (f : ℤ → K) (p : Cell n) : K × K :=
  let a := if 0 ≤ offset p then f (p.1.val + (p.2.val : ℤ) - n + 1) else 1
  (a, a * slope f p)

theorem pair_full_spark {f : ℤ → K} (hf : Function.Injective f)
    (hn : ∀ k, f k ≠ 0) :
    independentOnDiagonals K (pairColumn (n := n) f) 2 := by
  classical
  intro d S hcard hd
  let a (p : ↥S) : K :=
    if 0 ≤ offset p.val then f (p.val.1.val + (p.val.2.val : ℤ) - n + 1) else 1
  let b (p : ↥S) : K := slope f p.val
  have ha : ∀ p, a p ≠ 0 := by
    intro p
    unfold a
    split
    · exact hn _
    · exact one_ne_zero
  have hb : Function.Injective b := by
    intro p q h
    exact Subtype.ext (slope_separates hf hn
      ((hd p.val p.property).trans (hd q.val q.property).symm) h)
  exact pair_independent (by simpa using hcard) ha hb

private theorem higher_sum_zero {H : Array2 K n} {d e : ℤ}
    (hz : aboveZero H d) (he : d < e) (C : Cell n → K × K) :
    response H C e = 0 := by
  classical
  unfold response
  apply Finset.sum_eq_zero
  intro p hp
  have hp0 : read H p = 0 := hz p (by rw [(mem_active.mp hp).1]; exact he)
  rw [hp0, zero_smul]

/-- A limiting system consisting of two upper equations and two
lower equations, with arbitrary contamination of the lower equations
by the opposing upper diagonal. The positive and negative boundaries
are included in slope. -/
theorem four_scan_limit {H : Array2 K n} {f : ℤ → K}
    (hf : Function.Injective f) (hn : ∀ k, f k ≠ 0)
    (hr : colRank H ≤ 2)
    (upper : ∀ d : ℤ, 0 ≤ d → response H (pairColumn f) d = 0)
    (extra : Cell n → K × K)
    (lower : ∀ d : ℤ, d < 0 →
      response H (pairColumn f) d + response H extra (d+n) = 0) :
    H = 0 := by
  apply diagonal_kernel_zero hr (pair_full_spark hf hn)
  intro d htop
  by_cases hd : 0 ≤ d
  · exact upper d hd
  by_cases hpos : 0 < n
  · have hh := lower d (lt_of_not_ge hd)
    rw [higher_sum_zero htop (show d < d+(n : ℤ) by omega) extra, add_zero] at hh
    exact hh
  · unfold response
    apply Finset.sum_eq_zero
    intro p _
    have := p.1.isLt
    omega

end Four

end FourTranslates

#print axioms FourTranslates.top_card_le_rank
#print axioms FourTranslates.diagonal_kernel_zero
#print axioms FourTranslates.four_scan_limit


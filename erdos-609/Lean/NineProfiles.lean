import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Nine-cycle profiles in the four-colour odd-girth problem

The graph parameters use directed incidence counts: volume is twice the
number of edges of a simple undirected graph. Every nine-cycle chart
with independence number at most eight has volume at most 82. If this
bound is attained, at least four vertices have degree at most two.
-/

namespace FourColours
open Finset

abbrev V := Fin 17
abbrev Z := Fin 9
abbrev Graph := V → V → Prop

private theorem nine (m : Z → ℕ) :
    ∑ i, m i = m 0 + (m 1 + (m 2 + (m 3 + (m 4 + (m 5 + (m 6 + (m 7 + m 8))))))) := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  rfl

set_option maxHeartbeats 3000000

def win (m : Z → ℕ) (i : Z) :=
  m i + m (i+2) + m (i+4) + m (i+6)

def around (m : Z → ℕ) (i : Z) := m (i+8) + m (i+1)

def sums (m : Z → ℕ) := ∑ i, m i * around m i

def loss (d : Z → ℕ) :=
    ∑ i, d i * (d (i+2) + 2*d (i+3) + 2*d (i+4))

private theorem rot (m : Z → ℕ) (j : Z) : ∑ i, m (j+i) = ∑ i, m i := by
  refine sum_bij (fun i _ => j + i) (by simp) ?_ ?_ (by simp)
  · exact fun a _ b _ => (show ∀ i a b : Z, i+a = i+b → a=b by decide +kernel) j a b
  · intro a _
    obtain ⟨i, hi⟩ := (show ∀ j a : Z, ∃ i, j + i = a by decide +kernel) j a
    exact ⟨i, mem_univ _, hi⟩

theorem rot9 (m : Z → ℕ) (j : Z) : ∑ i, m i =
    m j + m (j+1) + m (j+2) + m (j+3) + m (j+4) + m (j+5) + m (j+6) + m (j+7) + m (j+8) := by
  rw [← rot m j, nine]
  simp only [show ∀ i : Z, i+0=i by decide +kernel, Nat.add_assoc]

theorem d_formula (m : Z → ℕ) (sm : ∑ i, m i = 17) (h : ∀ i, win m i ≤ 8) :
    ∃ d : Z → ℕ, ∑ i, d i = 4 ∧ ∀ i, m i = 1 + d (i+1) + d (i+2) := by
  let d i := 8 - win m i
  have he (i : Z) : win m i + d i = 8 := Nat.add_sub_of_le (h i)
  have hm (i : Z) : m i = 1 + d (i+1) + d (i+2) := by
    have h1 := he (i+1)
    have h2 := he (i+2)
    have hs := rot9 m i
    unfold win at h1 h2
    have plus : ∀ i : Z, i+1+2=i+3 ∧ i+1+4=i+5 ∧ i+1+6=i+7 ∧
        i+2+2=i+4 ∧ i+2+4=i+6 ∧ i+2+6=i+8 := by decide +kernel
    rcases plus i with ⟨a,b,c,e,f,g⟩
    rw [a,b,c] at h1
    rw [e,f,g] at h2
    omega
  refine ⟨d, ?_, hm⟩
  have h1 : ∑ i, m i = ∑ i : Z, (1 + d (1+i) + d (2+i)) := by
    refine sum_congr rfl fun i _ => ?_
    rw [hm, (show ∀ a b : Z, a+b=b+a by decide +kernel) i 1,
      (show ∀ a b : Z, a+b=b+a by decide +kernel) i 2]
  rw [sum_add_distrib, sum_add_distrib, rot d 1, rot d 2, sum_const, card_fin] at h1
  simp only [sm, smul_eq_mul, Nat.mul_one] at h1
  omega

theorem count_id (m d : Z → ℕ) (hm : ∀ i, m i = 1 + d (i+1) + d (i+2)) :
    sums m + 2 * loss d = 18 + 8 * (∑ i, d i) + 2 * (∑ i, d i)^2 := by
  unfold sums around loss
  simp only [hm, nine]
  ring!

private theorem loss_support (d : Z → ℕ) (s : ∑ i, d i = 4) (z : loss d = 0) :
    ∃ i : Z, ∀ j : Z, j ≠ i → j ≠ i+1 → d j = 0 := by
  have hzero (i : Z) (hi : d i ≠ 0) : d (i+2) = 0 ∧ d (i+3) = 0 ∧ d (i+4) = 0 := by
    have hs := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp z i (mem_univ i)
    have h := (Nat.mul_eq_zero.mp hs).resolve_left hi
    omega
  have close (i j : Z) (hi : d i ≠ 0) (hj : d j ≠ 0) : i = j ∨ j = i+1 ∨ i = j+1 := by
    have ends : ∀ i j : Z, (i = j ∨ j = i+1 ∨ i = j+1) ∨ j=i+2 ∨ j=i+3 ∨
        j=i+4 ∨ i=j+2 ∨ i=j+3 ∨ i=j+4 := by decide +kernel
    have a := hzero i hi
    have b := hzero j hj
    rcases ends i j with ok|h|h|h|h|h|h
    · exact ok
    all_goals subst_vars; omega
  have hex : ∃ i : Z, d i ≠ 0 := by
    by_contra! h
    simp [h] at s
  obtain ⟨i,hi⟩ := hex
  by_cases hn : d (i+1) = 0
  · refine ⟨i+8, fun j a b => ?_⟩
    by_contra hj
    have hc := close i j hi hj
    have hh : ∀ i j : Z, (i = j ∨ j = i+1 ∨ i = j+1) → j ≠ i+8 → j ≠ i+8+1 → j = i+1 := by
      decide +kernel
    exact hj ((hh i j hc a b) ▸ hn)
  · refine ⟨i, fun j a b => ?_⟩
    by_contra hj
    have ha := close i j hi hj
    have hb := close (i+1) j hn hj
    exact (show ∀ i j : Z, (i=j ∨ j=i+1 ∨ i=j+1) → (i+1=j ∨ j=i+1+1 ∨ i+1=j+1) →
      j ≠ i → j ≠ i+1 → False by decide +kernel) i j ha hb a b

private def low (m : Z → ℕ) : Finset Z := univ.filter (fun j => around m j ≤ 2)

private theorem profile (m : Z → ℕ) (sm : ∑ i, m i = 17) (h : ∀ i, win m i ≤ 8) :
    sums m ≤ 82 ∧ (∀ i, around m i ≤ 6) ∧ (82 ≤ sums m → 4 ≤ #(low m)) ∧ (∀ i, 1 ≤ m i) := by
  obtain ⟨d,sd,hm⟩ := d_formula m sm h
  have hc := count_id m d hm
  rw [sd] at hc
  have ne (i : Z) : around m i = 2 + d i + d (i+1) + d (i+2) + d (i+3) := by
    unfold around
    have hrot : ∀ j : Z, j+8+1=j ∧ j+8+2=j+1 ∧ j+1+1=j+2 ∧ j+1+2=j+3 := by decide +kernel
    rcases hrot i with ⟨a,b,c,e⟩
    rw [hm, hm, a,b,c,e]
    omega
  refine ⟨by omega, ?_, ?_, fun i => by rw [hm]; omega⟩
  · intro i
    have hh := rot9 d i
    rw [ne]
    omega
  · intro ge
    obtain ⟨i,hi⟩ := loss_support d sd (by omega)
    let L : Finset Z := {i+2,i+3,i+4,i+5}
    have cardL : #L = 4 :=
      (show ∀ k : Z, #({k+2,k+3,k+4,k+5} : Finset Z) = 4 by decide +kernel) i
    have dist : ∀ k j : Z, j ∈ ({k+2,k+3,k+4,k+5} : Finset Z) →
        (j≠k ∧ j≠k+1) ∧ (j+1≠k ∧ j+1≠k+1) ∧ (j+2≠k ∧ j+2≠k+1) ∧ (j+3≠k ∧ j+3≠k+1) := by
      decide +kernel
    rw [← cardL]
    apply card_le_card
    intro j hj
    obtain ⟨a,b,c,e⟩ := dist i j hj
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rw [ne, hi _ a.1 a.2, hi _ b.1 b.2, hi _ c.1 c.2, hi _ e.1 e.2]

open scoped Classical

noncomputable def nbr (E : Graph) (v : V) : Finset V := univ.filter (E v)
noncomputable def deg (E : Graph) (v : V) : ℕ := #(nbr E v)
noncomputable def volume (E : Graph) : ℕ := ∑ v, deg E v

def small (E : Graph) := ∀ S : Finset V, (∀ v ∈ S, ∀ w ∈ S, ¬ E v w) → #S ≤ 8
def contact (i j : Z) : Prop := j = i+1 ∨ j = i+8
def chart (E : Graph) := ∃ X : V → Z, ∀ v w, E v w → contact (X v) (X w)

def block (i : Z) : Finset Z := {i,i+2,i+4,i+6}

def freq (X : V → Z) (i : Z) := #(univ.filter fun v => X v = i)

theorem chart_data {E : Graph} {X : V → Z} (hs : small E)
    (hx : ∀ v w, E v w → contact (X v) (X w)) :
    (∑ j, freq X j) = 17 ∧ (∀ i, win (freq X) i ≤ 8) ∧ volume E ≤ sums (freq X) ∧
       ∀ v, deg E v ≤ around (freq X) (X v) := by
  let m (i : Z) := #(univ.filter fun v => X v = i)
  have fibers (F : Finset Z) : ∑ i ∈ F, m i = #(univ.filter fun v => X v ∈ F) :=
    sum_card_fiberwise_eq_card_filter _ _ _
  have sm : ∑ i, m i = 17 := by rw [fibers]; simp
  have hw (i : Z) : win m i ≤ 8 := by
    have dd : ∀ i : Z, i ∉ ({i+2,i+4,i+6} : Finset Z) ∧
        i+2 ∉ ({i+4,i+6} : Finset Z) ∧ i+4 ∉ ({i+6} : Finset Z) := by decide +kernel
    have n : ∀ i j k : Z, j ∈ block i → k ∈ block i → ¬ contact j k := by
      unfold contact; decide +kernel
    have hb : #(univ.filter fun v => X v ∈ block i) ≤ 8 := by
      apply hs
      exact fun v hv w hw h => n i (X v) (X w) (mem_filter.mp hv).2 (mem_filter.mp hw).2 (hx v w h)
    rcases dd i with ⟨a,b,c⟩
    rw [← fibers, block, sum_insert a, sum_insert b, sum_insert c, sum_singleton] at hb
    unfold win
    omega
  have hn (v : V) : deg E v ≤ around m (X v) := by
    let i := X v
    let F : Finset Z := {i+8,i+1}
    have ha : (∑ j ∈ F, m j) = around m i := by
      have hn : i+8 ∉ ({i+1} : Finset Z) :=
        (show ∀ j : Z, j+8 ∉ ({j+1} : Finset Z) by decide +kernel) i
      exact (sum_insert hn).trans (by rw [sum_singleton]; rfl)
    rw [← ha, fibers]
    apply card_le_card
    intro w hw
    rcases hx v w (mem_filter.mp hw).2 with h|h
    · exact mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem (mem_singleton.mpr h)⟩
    · exact mem_filter.mpr ⟨mem_univ _,mem_insert.mpr (Or.inl h)⟩
  have hb : volume E ≤ sums m := by
    calc
      _ ≤ ∑ v, around m (X v) := sum_le_sum fun v _ => hn v
      _ = _ := by
        rw [← sum_fiberwise univ X]
        apply sum_congr rfl
        intro j _
        exact sum_const_nat fun v hv => by rw [(mem_filter.mp hv).2]
  exact ⟨sm,hw,hb,hn⟩

theorem chart_bound {E : Graph} (hs : small E) (hm : chart E) :
    volume E ≤ 82 ∧ (∀ v, deg E v ≤ 6) ∧ (82 ≤ volume E → 4 ≤ #(univ.filter fun v => deg E v ≤ 2)) := by
  obtain ⟨X,hx⟩ := hm
  let m (i : Z) := #(univ.filter fun v => X v = i)
  have fibers (F : Finset Z) : ∑ i ∈ F, m i = #(univ.filter fun v => X v ∈ F) :=
    sum_card_fiberwise_eq_card_filter _ _ _
  obtain ⟨sm,hw,hb,hn⟩ := chart_data hs hx
  obtain ⟨h0,h1,h2,h3⟩ := profile m sm hw
  refine ⟨hb.trans h0, fun v => (hn v).trans (h1 (X v)), ?_⟩
  intro hv
  calc
    4 ≤ #(low m) := h2 (hv.trans hb)
    _ = ∑ _j ∈ low m, 1 := card_eq_sum_ones _
    _ ≤ ∑ j ∈ low m, m j := sum_le_sum fun j _ => h3 j
    _ ≤ _ := by
      rw [fibers]
      exact card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _,(hn v).trans
        (mem_filter.mp (mem_filter.mp hv).2).2⟩

#print axioms chart_bound
end FourColours


import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
The positive-scaling obstruction in the proof of the principal-root theorem.
A list of real roots represents a monic polynomial via the coefficient
recursion for adjoining one factor (z - x). No analytic premise is used
except the explicit real splitting hypothesis for every positive face.
-/

noncomputable section
namespace PowerGap

/-- Coefficient indexed down from the leading power of a monic real product. -/
def coeff : List ℝ → ℕ → ℝ
  | [], 0 => 1
  | [], _+1 => 0
  | _ :: _, 0 => 1
  | x :: xs, j+1 => coeff xs (j+1) - x * coeff xs j

@[simp] lemma top (xs : List ℝ) : coeff xs 0 = 1 := by cases xs <;> rfl

/-- Sum of the squares of the roots. -/
def mass : List ℝ → ℝ
  | [] => 0
  | x :: xs => x^2 + mass xs

theorem newton (xs : List ℝ) :
    coeff xs 1 ^ 2 - 2 * coeff xs 2 = mass xs := by
  induction xs with
  | nil => simp [coeff,mass]
  | cons x xs ih =>
    rw [mass, ← ih]
    simp only [coeff,top]
    ring

theorem mass_nonneg (xs : List ℝ) : 0 ≤ mass xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact add_nonneg (sq_nonneg x) ih

theorem zero_coeff (xs : List ℝ) (h : mass xs = 0) (i : ℕ) (hi : 0 < i) :
    coeff xs i = 0 := by
  induction xs with
  | nil => cases i with
    | zero => omega
    | succ i => rfl
  | cons x xs ih =>
    rw [mass] at h
    have h0 := mass_nonneg xs
    have hx : x = 0 := by nlinarith
    have h1 : mass xs = 0 := by simpa [hx] using h
    cases i with
    | zero => omega
    | succ i => rw [coeff,hx,zero_mul,sub_zero]; exact ih h1

/-- The two face polynomials have matching lower support. On a face
of slope l/q, the normalized coefficient at loss j changes by (-1)^a
between tails, where q*a = l*j. -/
def Faces (l q : ℕ) (xs ys : List ℝ) : Prop :=
  ∀ j : ℕ, 0 < j → coeff xs j ≠ 0 ∨ coeff ys j ≠ 0 →
    ∃ a : ℕ, q * a = l*j ∧ coeff ys j = (-1:ℝ)^a * coeff xs j

theorem face_obstruction {l q : ℕ} (hl : 0 < l) (hlt : l < q)
    {xs ys : List ℝ} (hs : Faces l q xs ys) :
    ∀ j, 0 < j → coeff xs j = 0 ∧ coeff ys j = 0 := by
  have first : coeff xs 1 = 0 ∧ coeff ys 1 = 0 := by
    by_contra! h
    obtain ⟨a, ha, _⟩ := hs 1 (by decide) (by tauto)
    by_cases h0 : a = 0
    · simp [h0] at ha; omega
    · nlinarith [Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0)]
  have second : coeff ys 2 = -coeff xs 2 := by
    by_cases h : coeff xs 2 ≠ 0 ∨ coeff ys 2 ≠ 0
    · obtain ⟨a,ha,he⟩ := hs 2 (by decide) h
      have h0 : a ≠ 0 := by intro h0; simp [h0] at ha; omega
      have h2 : a < 2 := by by_contra! hf; nlinarith
      have h1 : a = 1 := by omega
      simpa [h1] using he
    · push Not at h
      simp [h]
  have hx := mass_nonneg xs
  have hy := mass_nonneg ys
  have px := newton xs
  have py := newton ys
  rw [first.1] at px
  rw [first.2, second] at py
  exact fun j hj => ⟨zero_coeff xs (by nlinarith) j hj, zero_coeff ys (by nlinarith) j hj⟩

/-- S lists the transformed exponents (a, j) = (original position degree
minus n-m, m minus original momentum degree) with both entries positive.
A supporting pair (l,q) maximizes a/j. The two normalized face polynomials
are assumed to split over the reals, with the indicated support and signs. -/
def AllFacesReal (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ l q : ℕ, (l,q) ∈ S →
   (∀ p ∈ S, p.1*q ≤ l*p.2) →
    ∃ xs ys : List ℝ, ∀ j : ℕ, 0 < j →
      (coeff xs j = 0 ∧ coeff ys j = 0 ∧ ∀ a, (a,j) ∈ S → q*a ≠ l*j) ∨
      (∃ a, (a,j) ∈ S ∧ q*a = l*j ∧ coeff xs j ≠ 0 ∧
                      coeff ys j = (-1:ℝ)^a * coeff xs j)

/-- If all exposed faces at both spatial infinities split over the reals,
no monomial can climb above the reference position degree. -/
theorem no_positive_scale (S : Finset (ℕ × ℕ))
    (h : ∀ p ∈ S, 0 < p.1 ∧ p.1 < p.2) (splits : AllFacesReal S) : S = ∅ := by
  by_contra hs
  obtain ⟨⟨l,q⟩,hq,hm⟩ := Finset.exists_max_image S
    (fun p => (p.1:ℝ)/(p.2:ℝ)) (Finset.nonempty_iff_ne_empty.mpr hs)
  obtain ⟨hl,hlq⟩ := h _ hq
  change 0 < l at hl
  change l < q at hlq
  have hq0 : 0 < q := by omega
  have hmax (p : ℕ × ℕ) (hp : p ∈ S) : p.1*q ≤ l*p.2 := by
    have h1 := h p hp
    have h2 : 0 < p.2 := by omega
    have ht : (p.1:ℝ)/(p.2:ℝ) ≤ (l:ℝ)/(q:ℝ) := hm p hp
    rw [div_le_div_iff₀ (by exact_mod_cast h2) (by exact_mod_cast hq0)] at ht
    exact_mod_cast ht
  obtain ⟨xs, ys, hp⟩ := splits l q hq hmax
  have hf : Faces l q xs ys := by
    intro j hj nz
    rcases hp j hj with ⟨h1,h2,_⟩ | ⟨a,_,h3,_,h4⟩
    · exact False.elim (nz.elim (fun g => g h1) (fun g => g h2))
    · exact ⟨a,h3,h4⟩
  rcases hp q hq0 with ⟨_,_,hn⟩ | ⟨_,_,_,hn,_⟩
  · exact hn l hq (Nat.mul_comm q l)
  · exact hn (face_obstruction hl hlq hf q hq0).1

#print axioms newton
#print axioms face_obstruction
#print axioms no_positive_scale
end PowerGap

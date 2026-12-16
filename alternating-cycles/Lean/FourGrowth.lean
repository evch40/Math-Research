import Capacity
import FourKit

/-!
# Exponential block lengths for alternating odd cycles

A second construction uses only four substitutes per positive letter
and starts from an explicit two-coordinate code on five vertices.
-/

namespace OddCycle
namespace Three

open Substitution

variable {m d : Nat} {u v : Word} {P : Rows} {S : Nat → Rows}

structure Maximal (m d : Nat) (P : Rows) : Prop where
  code : Code m d P
  marked : ∀ w ∈ P, Marked m w
  size : P.length = 2^d

theorem expanded (hk : EqualKit m S) (hu : ∀ a ∈ u, Good m a) :
    Code (m+1) (3 * u.length) (expand S u) := by
  induction u with
  | nil => simp [expand, Code, Valid]
  | cons a u ih =>
    obtain ⟨ha, h'⟩ := List.forall_mem_cons.mp hu
    rw [expand, List.length_cons, Nat.mul_succ, Nat.add_comm (3 * u.length) 3]
    exact cart_code (hk.code a ha) (ih h')

theorem rectangle (hk : EqualKit m S) (hu : ∀ a ∈ u, Good m a)
    (hv : ∀ b ∈ v, Good m b) (h : Hits m u v) :
    ∀ p ∈ expand S u, ∀ q ∈ expand S v, Hits (m+1) p q := by
  induction u generalizing v with
  | nil => cases v <;> simp [Hits] at h
  | cons a u ih =>
    cases v with
    | nil => simp [Hits] at h
    | cons b v =>
      obtain ⟨ha, hu⟩ := List.forall_mem_cons.mp hu
      obtain ⟨hb, hv⟩ := List.forall_mem_cons.mp hv
      intro p hp q hq
      obtain ⟨x, hx, r, hr, rfl⟩ := of_cart hp
      obtain ⟨y, hy, s, hs, rfl⟩ := of_cart hq
      rw [Hits] at h
      cases h with
      | inl hab => exact left (hk.arcs a b ha hb hab x hx y hy) r s
      | inr huv =>
        have ex := ((hk.code a ha).1 _ hx).1
        have ey := ((hk.code b hb).1 _ hy).1
        exact right (ih hu hv huv r hr s hs) (ex.trans ey.symm)

theorem exposed (hk : EqualKit m S) (hu : ∀ a ∈ u, Good m a) (h : Marked m u) :
    ∀ p ∈ expand S u, Marked (m+1) p := by
  induction u with
  | nil => simp [Marked] at h
  | cons a u ih =>
    obtain ⟨ha, hu⟩ := List.forall_mem_cons.mp hu
    intro p hp
    obtain ⟨x, hx, r, hr, rfl⟩ := of_cart hp
    obtain ⟨b, hb, hm⟩ := h
    rcases List.mem_cons.mp hb with rfl | hb
    · obtain ⟨b, hb, hm⟩ := hk.marked b ha hm x hx
      exact ⟨b, List.mem_append.mpr (Or.inl hb), hm⟩
    · obtain ⟨c, hc, hm⟩ := ih hu ⟨b, hb, hm⟩ r hr
      exact ⟨c, List.mem_append.mpr (Or.inr hc), hm⟩

theorem count (hk : EqualKit m S) (hu : ∀ a ∈ u, Good m a) :
    (expand S u).length = 4 ^ u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨ha, hu⟩ := List.forall_mem_cons.mp hu
    rw [expand, ← mass_one, mass_cart, mass_one, mass_one, hk.size a ha,
      ih hu, List.length_cons, Nat.pow_succ, Nat.mul_comm]

theorem counts (hk : EqualKit m S) (hp : ∀ u ∈ P, Valid m d u) :
    (P.flatMap (expand S)).length = P.length * 4^d := by
  induction P with
  | nil => simp
  | cons u P ih =>
    obtain ⟨hu, hp⟩ := List.forall_mem_cons.mp hp
    rw [List.flatMap_cons, List.length_append, count hk hu.2, hu.1, ih hp,
      List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem substitute (hp : Maximal m d P) (hk : EqualKit m S) :
    Maximal (m+1) (d * 3) (P.flatMap (expand S)) := by
  have h (u : Word) (hu : u ∈ P) : Code (m+1) (d * 3) (expand S u) := by
    have hh := expanded hk (hp.code.1 _ hu).2
    rwa [(hp.code.1 _ hu).1, Nat.mul_comm] at hh
  constructor
  · constructor
    · intro x hx
      obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hx
      exact (h u hu).1 x hx
    · exact List.pairwise_flatMap.mpr ⟨fun u hu => (h u hu).2,
        hp.code.2.imp_of_mem fun hu hv huv =>
          rectangle hk (hp.code.1 _ hu).2 (hp.code.1 _ hv).2 huv⟩
  · intro x hx
    obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hx
    exact exposed hk (hp.code.1 _ hu).2 (hp.marked _ hu) x hx
  · rw [counts hk hp.code.1, hp.size, Nat.mul_comm d 3, Nat.pow_mul, ← Nat.mul_pow]

theorem start : Maximal 2 2 [[1,3], [3,4], [2,1], [4,2]] := by
  constructor
  · simp [Code, Valid, Hits, Good, Arc, List.pairwise_cons]
  · simp [Marked, Mark]
  · rfl

def lengthAt (m : Nat) := 2 * 3^(m-2)

theorem length_pos (m : Nat) : 0 < lengthAt m :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

theorem length_step {m : Nat} (hm : 2 ≤ m) : lengthAt (m+1) = lengthAt m * 3 := by
  unfold lengthAt
  rw [show m+1-2 = m-2+1 by omega, Nat.pow_succ, Nat.mul_assoc]

theorem exists_family (m : Nat) (hm : 2 ≤ m) : ∃ P : Rows, Maximal m (lengthAt m) P := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : 2 ≤ m
    · obtain ⟨P,hp⟩ := ih h
      obtain ⟨S,hs⟩ := makeEqualKit h
      rw [length_step h]
      exact ⟨_, substitute hp hs⟩
    · have : m = 1 := by omega
      subst m
      exact ⟨_, start⟩

/-- Every alternating odd cycle beats the binary count at a finite length. -/
theorem all_odd (m : Nat) (hm : 2 ≤ m) :
    ∃ P : Rows, Ordered m (lengthAt m) P ∧ P.length = 2 ^ lengthAt m + 1 := by
  obtain ⟨P, hp⟩ := exists_family m hm
  refine ⟨List.replicate (lengthAt m) 0 :: P, ⟨?_, ?_⟩, ?_⟩
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · simp
    obtain ⟨hl, hg⟩ := hp.code.1 _ hw
    exact ⟨hl, fun a ha => (hg a ha).2⟩
  · apply List.pairwise_cons.mpr
    refine ⟨?_, hp.code.2⟩
    intro w hw
    have e := (hp.code.1 _ hw).1
    have h := Substitution.origin w (hp.marked w hw)
    rwa [e] at h
  · rw [List.length_cons, hp.size]

theorem lower {m : Nat} (hm : 2 ≤ m) :
    ((2:ℝ) ^ lengthAt m + 1) ^ (lengthAt m : ℝ)⁻¹ ≤ capacity m := by
  obtain ⟨P,hP,hL⟩ := all_odd m hm
  apply le_csSup (rates_bounded (by omega))
  exact ⟨lengthAt m, length_pos m, P, hP, by rw [hL]; push_cast; rfl⟩

#print axioms substitute
#print axioms all_odd
#print axioms lower

end Three
end OddCycle

import Ten

/-!
# Eight coordinates on the alternating nine-cycle, with propagation

Sixteen positive mixed rows give 256 ordered eight-coordinate words
receiving from the origin. Replacing positive letters via the uniform
three-coordinate substitution therefore works from this seed onward.
-/

namespace OddCycle
namespace EightPositive

open Substitution

abbrev Row := Nat × Word

def rows : List Row :=
  [(3, [7, 7, 1]),
   (3, [8, 7, 3]),
   (3, [5, 8, 3]),
   (4, [5, 3, 3]),
   (1, [7, 5, 2]),
   (3, [8, 7, 2]),
   (3, [6, 8, 5]),
   (4, [6, 3, 5]),
   (1, [3, 6, 4]),
   (2, [3, 1, 4]),
   (2, [1, 2, 7]),
   (4, [2, 4, 7]),
   (1, [4, 6, 6]),
   (2, [4, 1, 6]),
   (2, [7, 2, 8]),
   (2, [8, 2, 6])]

def sub : Nat → Rows
  | 1 => Ten.A
  | 2 => Ten.B
  | 3 => Ten.C
  | _ => Ten.D

theorem sub_ok (a : Nat) : Code 4 5 (sub a) := by
  obtain ⟨hab,hcb,hcd,_⟩ := Ten.seed
  match a with
  | 0 => exact (Ten.split (Ten.checked hcd)).2.1
  | 1 => exact (Ten.split (Ten.checked hab)).1
  | 2 => exact (Ten.split (Ten.checked hab)).2.1
  | 3 => exact (Ten.split (Ten.checked hcb)).1
  | _+4 => exact (Ten.split (Ten.checked hcd)).2.1

def link (u v : Row) : Bool :=
  ((u.1 == 1 && v.1 == 2) || (u.1 == 3 && v.1 == 2) ||
    (u.1 == 3 && v.1 == 4)) || Ten.hit u.2 v.2

theorem cross {u v : Row} (h : link u v = true) :
    Ten.forward (sub u.1) (sub v.1) ∨ Hits 4 u.2 v.2 := by
  obtain ⟨hab,hcb,hcd,_⟩ := Ten.seed
  simp only [link, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (((⟨ha,hb⟩ | ⟨ha,hb⟩) | ⟨ha,hb⟩) | h)
  · rw [ha,hb]
    exact Or.inl (Ten.split (Ten.checked hab)).2.2
  · rw [ha,hb]
    exact Or.inl (Ten.split (Ten.checked hcb)).2.2
  · rw [ha,hb]
    exact Or.inl (Ten.split (Ten.checked hcd)).2.2
  · exact Or.inr (Ten.check_hit h)

def expose (u : Row) : Bool :=
  (u.1 == 1 || u.1 == 4) || u.2.any fun a => a == 1 || a == 8

def check : List Row → Bool
  | [] => true
  | x :: xs => (x.2.length == 3) && x.2.all (fun a => 0 < a && a ≤ 8) &&
      expose x && xs.all (link x) && check xs

def block (x : Row) := (sub x.1).map fun w => w ++ x.2

theorem lift_code {xs : List Row} (h : check xs = true) :
    Code 4 8 (xs.flatMap block) ∧ ∀ w ∈ xs.flatMap block, Marked 4 w := by
  induction xs with
  | nil => simp [Code]
  | cons x xs ih =>
    simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨ex, hv⟩, hm⟩, hx⟩, hxs⟩ := h
    rw [List.flatMap_cons]
    obtain ⟨h1,h2⟩ := sub_ok x.1
    obtain ⟨⟨ht,hp⟩,mt⟩ := ih hxs
    refine ⟨⟨List.forall_mem_append.mpr ⟨?_,ht⟩, ?_⟩,List.forall_mem_append.mpr ⟨?_,mt⟩⟩
    · intro w hw
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
      obtain ⟨e,hh⟩ := h1 u hu
      exact ⟨by rw [List.length_append, e, ex], List.forall_mem_append.mpr ⟨hh, hv⟩⟩
    · apply List.pairwise_append.mpr
      refine ⟨List.pairwise_map.mpr (h2.imp fun h' => left h' x.2 x.2), hp, ?_⟩
      intro w hw z hz
      obtain ⟨y, hy, hz⟩ := List.mem_flatMap.mp hz
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
      rcases cross (hx y hy) with ha | hb
      · exact left (ha u hu v hv) x.2 y.2
      · have e := (h1 u hu).1.trans ((sub_ok y.1).1 v hv).1.symm
        exact right hb e
    · intro w hw
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
      obtain ⟨_,_,_,ha,hd,_⟩ := Ten.seed
      simp only [expose, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hm
      rcases hm with ((h | h) | ⟨a,hv,he⟩)
      · rw [h] at hu
        obtain ⟨a,ha',he⟩ := Ten.marked ha u hu
        exact ⟨a,List.mem_append.mpr (.inl ha'),he⟩
      · rw [h] at hu
        obtain ⟨a,ha',he⟩ := Ten.marked hd u hu
        exact ⟨a,List.mem_append.mpr (.inl ha'),he⟩
      · exact ⟨a,List.mem_append.mpr (.inr hv),he⟩

theorem seed : check rows = true := by decide +kernel

theorem eight : Three.Maximal 4 8 (rows.flatMap block) :=
  ⟨(lift_code seed).1, (lift_code seed).2, by decide +kernel⟩

def lengthAt (m : Nat) := 8 * 3^(m-4)

theorem length_pos (m : Nat) : 0 < lengthAt m :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

theorem length_step {m : Nat} (hm : 4 ≤ m) : lengthAt (m+1) = lengthAt m * 3 := by
  unfold lengthAt
  rw [show m+1-4 = m-4+1 by omega, Nat.pow_succ, Nat.mul_assoc]

theorem exists_family (m : Nat) (hm : 4 ≤ m) : ∃ P : Rows, Three.Maximal m (lengthAt m) P := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : 4 ≤ m
    · obtain ⟨P,hp⟩ := ih h
      obtain ⟨S,hs⟩ := makeEqualKit (show 2 ≤ m by omega)
      rw [length_step h]
      exact ⟨_, Three.substitute hp hs⟩
    · have : m = 3 := by omega
      subst m
      exact ⟨_, eight⟩

/-- Every alternating odd cycle beats the binary count at a finite length. -/
theorem all_odd (m : Nat) (hm : 4 ≤ m) :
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

theorem lower {m : Nat} (hm : 4 ≤ m) :
    ((2:ℝ) ^ lengthAt m + 1) ^ (lengthAt m : ℝ)⁻¹ ≤ capacity m := by
  obtain ⟨P,hP,hL⟩ := all_odd m hm
  apply le_csSup (rates_bounded (by omega))
  exact ⟨lengthAt m, length_pos m, P, hP, by rw [hL]; push_cast; rfl⟩

theorem eight_witness : ∃ P : Rows, Ordered 4 8 P ∧ P.length = 257 :=
  all_odd 4 (by decide)

theorem decimal :
    2000974897633077 / 1000000000000000 < capacity 4 := by
  apply lt_of_lt_of_le _ (lower (by decide : 4 ≤ 4))
  apply lt_of_pow_lt_pow_left₀ (lengthAt 4) (by positivity)
  rw [Real.rpow_inv_natCast_pow (by positivity) (length_pos 4).ne']
  norm_num [lengthAt]

#print axioms seed
#print axioms eight
#print axioms all_odd
#print axioms lower
#print axioms eight_witness
#print axioms decimal

end EightPositive
end OddCycle

import DirectedNine

/-!
# A directed pentagon substitution

The first letter of each of the seventeen rows is a vertex of a directed
pentagon. The last three letters are vertices of the directed nine-cycle.
Substitution replaces two of the pentagon vertices by lists of size 2047
and the other three by single words.
-/

namespace DirectedNine

abbrev Row := Nat × Word

def pentagon (a b : Nat) : Bool :=
  (a == 0 && b == 1) || (a == 0 && b == 4) ||
  (a == 2 && b == 1) || (a == 2 && b == 3) || (a == 4 && b == 3)

def substitute : Nat → List Word
  | 0 => [List.replicate 11 0]
  | 1 => P
  | 2 => [h]
  | 3 => Q
  | _ => [l]

theorem substitute_code (i : Nat) : Code 11 (substitute i) := by
  match i with
  | 0 => exact one (by simp [Valid])
  | 1 => exact chain_X.1
  | 2 => exact one (by simp [Valid, h])
  | 3 => exact chain_L.1
  | _+4 => exact one (by simp [Valid, l])

def weight (i : Nat) := if i = 1 ∨ i = 3 then 2047 else 1

theorem substitute_length (i : Nat) : (substitute i).length = weight i := by
  match i with
  | 0 => rfl
  | 1 => exact chain_X.2.1
  | 2 => rfl
  | 3 => exact chain_L.2.1
  | _+4 => rfl

theorem cross {a b : Nat} (hc : pentagon a b = true) :
    ∀ u ∈ substitute a, ∀ v ∈ substitute b, Hits u v := by
  simp only [pentagon, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with (((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
  · exact List.forall_mem_singleton.mpr chain_X.2.2.1
  · exact List.forall_mem_singleton.mpr (List.forall_mem_singleton.mpr rfl)
  · exact List.forall_mem_singleton.mpr chain_X.2.2.2
  · exact List.forall_mem_singleton.mpr chain_L.2.2.1
  · exact List.forall_mem_singleton.mpr chain_L.2.2.2

def link (x y : Row) := pentagon x.1 y.1 || hit x.2 y.2

def goodRows : List Row → Bool
  | [] => true
  | x :: xs => (x.1 < 5) && (x.2.length == 3) && x.2.all (fun a => a < 9) &&
      xs.all (link x) && goodRows xs

def block (x : Row) : List Word := prod (substitute x.1) [x.2]

theorem lift_code {xs : List Row} (hc : goodRows xs = true) :
    Code 14 (xs.flatMap block) := by
  induction xs with
  | nil => simp [Code]
  | cons x xs ih =>
    simp only [goodRows, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨_, ex⟩, hv⟩, hx⟩, hxs⟩ := hc
    rw [List.flatMap_cons]
    have hb : Code 14 (block x) :=
      prod_code (substitute_code x.1) (one (show Valid 3 x.2 from ⟨ex, hv⟩))
    apply hb.append (ih hxs)
    intro w hw z hz
    obtain ⟨y, hy, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨u, hu, m, hm, rfl⟩ := cases_prod hw
    obtain ⟨v, hv, n, hn, rfl⟩ := cases_prod hz
    rw [List.mem_singleton.mp hm, List.mem_singleton.mp hn]
    have he := hx y hy
    rw [link, Bool.or_eq_true] at he
    rcases he with hp | ht
    · exact (cross hp u hu v hv).left _ _
    · have eq := ((substitute_code x.1).1 _ hu).1.trans
        ((substitute_code y.1).1 _ hv).1.symm
      exact Hits.right ht eq

theorem lift_length (xs : List Row) :
    (xs.flatMap block).length = (xs.map (fun x => weight x.1)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons]
    simp [block, prod_length, substitute_length]

def rows : List Row :=
  [(0, [0, 0, 0]),
   (4, [5, 7, 0]),
   (2, [7, 8, 0]),
   (4, [5, 5, 1]),
   (2, [7, 6, 1]),
   (4, [6, 5, 5]),
   (3, [1, 5, 5]),
   (2, [8, 6, 7]),
   (1, [3, 6, 7]),
   (4, [6, 3, 6]),
   (3, [1, 3, 6]),
   (3, [2, 3, 1]),
   (2, [8, 4, 8]),
   (1, [3, 4, 8]),
   (1, [4, 4, 3]),
   (3, [2, 1, 2]),
   (1, [4, 2, 4])]

theorem check_rows : goodRows rows = true ∧ (rows.map (fun x => weight x.1)).sum = 16385 := by
  decide +kernel

theorem witness14 : ∃ L : List Word, Code 14 L ∧ L.length = 16385 :=
  ⟨rows.flatMap block, lift_code check_rows.1, (lift_length rows).trans check_rows.2⟩

#print axioms check_rows
#print axioms lift_code
#print axioms witness14

end DirectedNine

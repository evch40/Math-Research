import Std

/-!
# Finite certificates for the two-state seven-antihole code

The alphabet is `Fin 7`; the additional cell value 7 represents a star.
In zero-based positions 1 and 2 the embedding E records its input exactly.
The order of the lists A and B follows the accompanying Python verifier.
A comes from the 14 December 2026 Agentic Information Theory entry
on odd-cycle complements, deleting 31116 and 30*16.

Every decidable finite claim is reduced by the Lean kernel.
-/

namespace ResidualSeven

abbrev Letter := Fin 7
abbrev Cell := Fin 8
abbrev Row := Vector Cell 5
abbrev Word := Vector Letter 5

def R (a b : Letter) : Prop :=
  a.val = 0 ∨ b.val = 6 ∨ (b.val = 1 ∧ 2 ≤ a.val ∧ a.val ≤ 5)

instance (a b : Letter) : Decidable (R a b) := by
  unfold R
  infer_instance

def gap (a b : Nat) : Prop := (a + 1) % 7 = b ∨ (b + 1) % 7 = a

instance (a b : Nat) : Decidable (gap a b) := by
  unfold gap
  infer_instance

/-- A witness with two fixed symbols separated in the seven-antihole. -/
def Sep (s t : Row) : Prop :=
  ∃ j : Fin 5, (s.get j).val < 7 ∧ (t.get j).val < 7 ∧
    gap (s.get j).val (t.get j).val

instance (s t : Row) : Decidable (Sep s t) := by
  unfold Sep
  infer_instance

def fits (c : Cell) (a : Letter) : Prop := c.val = 7 ∨ c.val = a.val

instance (c : Cell) (a : Letter) : Decidable (fits c a) := by
  unfold fits
  infer_instance

def fills (p : Row) (x : Word) : Prop := ∀ j, fits (p.get j) (x.get j)

def starCount (p : Row) : Nat :=
  (p.toList.filter (fun c => c.val == 7)).length

def A : Vector Row 22 :=
  #v[#v[4,5,5,6,6], #v[6,6,5,5,0], #v[1,0,0,0,4],
     #v[5,3,1,2,1], #v[4,1,5,5,6], #v[2,4,5,6,6],
     #v[2,2,3,5,6], #v[6,5,5,5,5], #v[3,4,1,0,1],
     #v[5,2,2,0,3], #v[3,1,0,3,6], #v[1,6,0,4,4],
     #v[5,3,2,2,3], #v[1,7,1,6,0], #v[1,7,6,0,2],
     #v[2,7,4,3,4], #v[4,7,6,4,1], #v[6,7,0,6,5],
     #v[5,7,2,1,5], #v[4,7,4,5,3], #v[0,7,4,2,2],
     #v[0,7,3,7,0]]

def B : Vector Row 15 :=
  #v[#v[0,0,6,6,7], #v[1,6,0,0,7], #v[1,6,7,6,6],
     #v[0,7,0,0,2], #v[3,6,5,6,0], #v[4,6,3,6,0],
     #v[2,1,2,1,4], #v[0,4,0,2,1], #v[0,2,0,3,1],
     #v[0,0,5,6,2], #v[0,5,0,4,3], #v[6,6,4,1,5],
     #v[0,3,0,5,3], #v[2,1,1,6,6], #v[5,1,6,6,5]]

def E (a b : Letter) : Row :=
  if (a.val = 2 ∨ a.val = 4) ∧ b.val = 1 then
    #v[3, a.castSucc, b.castSucc, 6, 1]
  else
    #v[3, a.castSucc, b.castSucc, 1, 6]

/-- Fixed witnesses remain valid for every simultaneous pair of fillings. -/
theorem sep_fills {s t : Row} {x y : Word}
    (h : Sep s t) (hx : fills s x) (hy : fills t y) :
    ∃ j : Fin 5, gap (x.get j).val (y.get j).val := by
  obtain ⟨j, hs, ht, hw⟩ := h
  have ex := (hx j).resolve_left (by omega)
  have ey := (hy j).resolve_left (by omega)
  exact ⟨j, ex ▸ ey ▸ hw⟩

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem R_size :
    (((List.finRange 7).flatMap fun i =>
      (List.finRange 7).filter fun j => decide (R i j))).length = 17 := by
  decide +kernel

theorem A_counts : ∀ i : Fin 22, starCount (A.get i) =
    (if i.val < 13 then 0 else if i.val < 21 then 1 else 2) := by
  decide +kernel

theorem B_counts : ∀ i : Fin 15, starCount (B.get i) =
    (if i.val < 4 then 1 else 0) := by
  decide +kernel

theorem A_cross : ∀ i j : Fin 22, i ≠ j → Sep (A.get i) (A.get j) := by
  decide +kernel

theorem B_cross : ∀ i j : Fin 15, i ≠ j → Sep (B.get i) (B.get j) := by
  decide +kernel

theorem E_data : ∀ a b : Letter,
    starCount (E a b) = 0 ∧ (E a b)[1] = a.castSucc ∧ (E a b)[2] = b.castSucc := by
  decide +kernel

theorem E_exact : ∀ a b c d : Letter,
    Sep (E a b) (E c d) ↔ gap a.val c.val ∨ gap b.val d.val := by
  decide +kernel

theorem E_cross : ∀ (i : Fin 22) (a b : Letter), R a b → Sep (A.get i) (E a b) := by
  decide +kernel

theorem B_slots : ∀ (i : Fin 15) (a b : Letter),
    (fits (B.get i)[0] a → fits (B.get i)[1] b → R a b) ∧
    (fits (B.get i)[2] a → fits (B.get i)[3] b → R a b) := by
  decide +kernel

/-- Both residual pairs belong to R, for any admissible filling. -/
theorem B_legal (i : Fin 15) (x : Word) (hx : fills (B.get i) x) :
    R x[0] x[1] ∧ R x[2] x[3] :=
  ⟨(B_slots i x[0] x[1]).1 (hx 0) (hx 1), (B_slots i x[2] x[3]).2 (hx 2) (hx 3)⟩

#print axioms sep_fills
#print axioms R_size
#print axioms A_counts
#print axioms B_counts
#print axioms A_cross
#print axioms B_cross
#print axioms E_data
#print axioms E_exact
#print axioms E_cross
#print axioms B_legal

end ResidualSeven

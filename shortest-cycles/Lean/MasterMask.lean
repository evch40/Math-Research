import TelBase
namespace Shortest.Tel.Master
def mkCol (g : ℕ) (P : ℕ → Bool) : ℕ :=
  ((List.range g).map (fun j => if P j then 1 <<< j else 0)).foldr (· ||| ·) 0

private theorem bit_list (P : ℕ → Bool) (j : ℕ) (l : List ℕ) :
    (((l.map (fun a => if P a then 1 <<< a else 0)).foldr (· ||| ·) 0).testBit j) =
      (decide (j ∈ l) && P j) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.foldr_cons,Nat.testBit_or,ih]
    simp only [Nat.one_shiftLeft]
    by_cases e : j = a
    · subst a
      cases P j <;> simp
    · cases P a <;> simp [e,Ne.symm e]

theorem bit_col (g : ℕ) (P : ℕ → Bool) {j : ℕ} (hj : j < g) :
    (mkCol g P).testBit j = P j := by
  rw [mkCol,bit_list]
  simp [hj]

end Shortest.Tel.Master

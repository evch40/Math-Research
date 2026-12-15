import Std

/-!
# A length-six substitution for the nine-antihole

Two symbols separate when they are consecutive on the nine-cycle.
The constant table is indexed from zero. Each row in the variable
table gives the nine block images of the letters 0, …, 8, in order.

The finite certificate is checked by kernel reduction. The last theorem
constructs a code of size 27 k + 19 l and length n + 6 from arbitrary
codes of sizes k, l and lengths n, n + 1, respectively.
-/

namespace NineAntihole

abbrev Letter := Fin 9
abbrev Block := Vector Letter 6
abbrev Word (n : Nat) := Fin n → Letter

def Gap (a b : Letter) : Prop :=
  (a.val + 1) % 9 = b.val ∨ (b.val + 1) % 9 = a.val

instance (a b : Letter) : Decidable (Gap a b) := by
  unfold Gap
  infer_instance

def BlockSep (p q : Block) : Prop := ∃ i : Fin 6, Gap (p.get i) (q.get i)

instance (p q : Block) : Decidable (BlockSep p q) := by
  unfold BlockSep
  infer_instance

def Sep {n : Nat} (p q : Word n) : Prop := ∃ i : Fin n, Gap (p i) (q i)

/-- A zero-error code. Distinct indices must produce distinguishable words. -/
def Code {n k : Nat} (f : Fin k → Word n) : Prop :=
  ∀ i j, i ≠ j → Sep (f i) (f j)

theorem Code.injective {n k : Nat} {f : Fin k → Word n} (h : Code f) :
    Function.Injective f := by
  intro i j he
  by_cases hij : i = j
  · exact hij
  obtain ⟨u, hu⟩ := h i j hij
  rw [he] at hu
  have ht : ∀ x : Letter, ¬ Gap x x := by decide +kernel
  exact False.elim (ht _ hu)

def fixed : Vector Block 27 :=
  #v[#v[0,0,0,0,0,0], #v[8,7,7,7,7,5], #v[8,7,7,5,5,6],
     #v[6,7,8,7,7,5], #v[6,7,8,5,5,6], #v[6,7,3,8,7,7],
     #v[6,7,3,6,7,8], #v[4,3,4,8,7,7], #v[2,4,4,8,7,7],
     #v[4,3,4,6,7,8], #v[2,4,4,6,7,8], #v[7,7,5,5,5,1],
     #v[7,7,5,3,1,2], #v[7,7,5,1,2,2], #v[5,5,6,5,5,1],
     #v[5,5,6,3,1,2], #v[5,5,6,1,2,2], #v[5,5,1,6,7,3],
     #v[5,5,1,4,6,3], #v[5,5,1,4,3,4], #v[5,5,1,2,4,4],
     #v[3,1,2,6,7,3], #v[1,2,2,6,7,3], #v[3,1,2,4,3,4],
     #v[3,1,2,2,4,4], #v[1,2,2,4,3,4], #v[1,2,2,2,4,4]]

def cycles : Vector (Vector Block 9) 19 :=
  #v[#v[#v[4,8,6,7,7,5], #v[4,8,5,7,7,5], #v[4,8,4,7,7,5],
        #v[4,8,3,7,7,5], #v[4,8,2,7,7,5], #v[4,6,1,7,7,5],
        #v[4,8,0,7,7,5], #v[4,6,8,7,0,5], #v[4,8,7,7,7,5]],
     #v[#v[2,6,6,5,8,5], #v[4,8,5,5,8,5], #v[4,8,4,3,8,5],
        #v[4,8,3,5,8,5], #v[4,8,2,3,8,5], #v[4,8,1,5,8,5],
        #v[4,8,0,5,6,5], #v[4,6,8,5,8,5], #v[4,8,7,5,6,5]],
     #v[#v[4,8,6,5,5,6], #v[4,8,5,5,5,6], #v[4,8,4,5,5,6],
        #v[4,8,3,5,5,6], #v[4,8,2,5,5,6], #v[4,6,1,5,5,6],
        #v[4,8,0,5,5,6], #v[4,6,8,5,5,6], #v[4,8,7,5,5,6]],
     #v[#v[4,8,6,3,6,6], #v[4,8,5,3,6,6], #v[4,8,4,3,6,4],
        #v[4,8,3,3,6,6], #v[4,8,2,3,6,4], #v[4,8,1,3,6,6],
        #v[4,8,0,3,6,6], #v[4,6,8,3,6,6], #v[4,8,7,3,6,6]],
     #v[#v[4,8,3,6,6,5], #v[4,8,3,6,5,7], #v[4,8,3,6,4,7],
        #v[4,8,3,6,3,7], #v[4,8,3,6,2,7], #v[4,8,3,6,1,7],
        #v[4,8,3,6,0,7], #v[2,6,3,4,8,7], #v[4,6,3,8,7,7]],
     #v[#v[6,7,3,4,6,8], #v[6,7,3,4,8,0], #v[4,7,3,4,6,1],
        #v[6,7,3,4,8,2], #v[4,7,3,4,8,3], #v[6,7,3,4,8,4],
        #v[6,7,3,4,8,5], #v[6,7,3,4,8,6], #v[6,7,3,4,8,7]],
     #v[#v[2,6,3,4,8,6], #v[4,6,3,6,7,8], #v[4,8,3,2,6,6],
        #v[4,6,3,6,5,8], #v[4,8,3,2,4,6], #v[4,8,3,4,3,6],
        #v[4,8,3,4,2,6], #v[2,6,3,4,1,6], #v[4,8,3,4,0,6]],
     #v[#v[4,3,4,4,8,8], #v[4,3,4,4,8,0], #v[2,3,2,4,8,1],
        #v[4,3,4,4,8,2], #v[2,3,2,4,8,3], #v[4,3,4,4,8,4],
        #v[4,3,4,4,8,5], #v[4,3,4,4,8,6], #v[4,3,4,4,8,7]],
     #v[#v[2,4,4,4,8,8], #v[2,4,4,4,8,0], #v[2,2,2,4,8,1],
        #v[2,4,4,4,8,2], #v[2,2,2,4,8,3], #v[2,4,4,4,8,4],
        #v[2,4,4,4,8,5], #v[2,4,4,4,8,6], #v[2,4,4,4,8,7]],
     #v[#v[3,8,7,5,4,3], #v[3,8,7,5,3,1], #v[3,8,7,5,2,3],
        #v[3,8,7,5,1,3], #v[3,8,7,5,0,3], #v[3,8,7,3,8,1],
        #v[3,8,7,5,7,3], #v[3,8,7,3,6,1], #v[3,6,7,5,5,1]],
     #v[#v[7,7,4,3,6,1], #v[7,7,3,3,6,1], #v[7,7,2,3,6,1],
        #v[7,7,1,3,6,1], #v[0,7,0,3,6,1], #v[5,5,8,3,6,1],
        #v[0,0,7,3,6,1], #v[5,5,6,3,6,1], #v[7,7,5,3,6,1]],
     #v[#v[3,6,6,5,3,1], #v[3,6,8,5,2,3], #v[3,6,6,5,1,3],
        #v[3,6,8,5,0,3], #v[3,6,6,3,8,1], #v[3,6,8,5,7,3],
        #v[3,6,6,3,6,1], #v[3,6,6,5,5,1], #v[3,6,8,5,4,3]],
     #v[#v[8,7,7,3,6,6], #v[8,7,7,3,6,7], #v[8,7,7,3,6,8],
        #v[8,7,7,3,6,0], #v[8,0,7,3,6,1], #v[8,7,7,3,6,2],
        #v[8,0,7,3,6,3], #v[8,7,7,3,6,4], #v[8,7,7,3,6,5]],
     #v[#v[6,7,8,3,6,4], #v[6,7,8,3,6,3], #v[6,7,8,3,6,2],
        #v[6,7,8,3,6,1], #v[6,7,8,3,6,0], #v[6,7,8,3,6,8],
        #v[6,7,8,3,6,7], #v[6,7,8,3,6,6], #v[6,7,8,3,6,5]],
     #v[#v[3,6,4,3,1,2], #v[3,6,3,3,1,2], #v[3,6,2,3,1,2],
        #v[3,6,1,3,1,2], #v[3,6,0,3,1,2], #v[3,6,8,3,1,2],
        #v[3,6,7,3,1,2], #v[3,6,6,3,1,2], #v[3,6,5,3,1,2]],
     #v[#v[3,6,4,1,2,2], #v[3,6,3,1,2,2], #v[3,6,2,1,2,2],
        #v[3,6,1,1,2,2], #v[3,6,0,1,2,2], #v[3,6,8,1,2,2],
        #v[3,6,7,1,2,2], #v[3,6,6,1,2,2], #v[3,6,5,1,2,2]],
     #v[#v[3,6,1,4,6,3], #v[3,6,1,4,7,3], #v[3,6,1,4,8,3],
        #v[3,6,1,4,0,3], #v[3,6,1,4,1,3], #v[3,6,1,4,2,3],
        #v[3,6,1,4,3,3], #v[3,6,1,4,4,3], #v[3,6,1,4,5,3]],
     #v[#v[3,6,1,2,4,2], #v[3,6,1,2,3,2], #v[3,6,1,0,2,2],
        #v[3,6,1,2,1,2], #v[3,6,1,0,0,2], #v[3,6,1,2,8,2],
        #v[3,6,1,2,7,2], #v[3,6,1,2,6,2], #v[3,6,1,2,5,2]],
     #v[#v[3,0,2,4,8,3], #v[3,8,0,4,6,3], #v[3,7,2,4,8,3],
        #v[3,6,0,4,8,3], #v[3,5,2,4,8,3], #v[1,4,2,4,8,3],
        #v[3,3,2,4,8,3], #v[1,2,2,4,8,3], #v[3,1,2,4,6,3]]]

def row (s : Fin 19) (a : Letter) : Block := (cycles.get s).get a

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem fixed_fixed : ∀ i j, i ≠ j → BlockSep (fixed.get i) (fixed.get j) := by
  decide +kernel

theorem fixed_cycle : ∀ i s a, BlockSep (fixed.get i) (row s a) := by
  decide +kernel

theorem cycle_cycle : ∀ s t, s ≠ t → ∀ a b, BlockSep (row s a) (row t b) := by
  decide +kernel

theorem cycle_step : ∀ s a b, Gap a b → BlockSep (row s a) (row s b) := by
  decide +kernel

theorem sep_symm {n : Nat} {x y : Word n} (h : Sep x y) : Sep y x := by
  obtain ⟨i, u | v⟩ := h
  · exact ⟨i, Or.inr u⟩
  · exact ⟨i, Or.inl v⟩

def put {n : Nat} (p : Block) (q : Word n) : Word (n + 6) := fun i =>
  if h : i.val < 6 then p.get ⟨i.val, h⟩ else q ⟨i.val - 6, by omega⟩

theorem by_block {n : Nat} {p q : Block} (x y : Word n) (h : BlockSep p q) :
    Sep (put p x) (put q y) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨⟨i.val, by omega⟩, ?_⟩
  simpa [put, i.isLt] using hi

theorem by_tail {n : Nat} {x y : Word n} (p q : Block) (h : Sep x y) :
    Sep (put p x) (put q y) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨⟨i.val + 6, by omega⟩, ?_⟩
  have hn : ¬ i.val + 6 < 6 := by omega
  simpa [put, hn] using hi

def short {n : Nat} (x : Word (n + 1)) : Word n := fun i => x i.succ

def expand {n : Nat} (s : Fin 19) (x : Word (n + 1)) : Word (n + 6) :=
  put (row s (x 0)) (short x)

theorem same_row {n : Nat} (s : Fin 19) {x y : Word (n + 1)} (h : Sep x y) :
    Sep (expand s x) (expand s y) := by
  obtain ⟨i, hi⟩ := h
  cases i using Fin.cases with
  | zero => exact by_block _ _ (cycle_step s _ _ hi)
  | succ j => exact by_tail _ _ ⟨j, hi⟩

theorem different_rows {n : Nat} {s t : Fin 19} (x y : Word (n + 1)) (h : s ≠ t) :
    Sep (expand s x) (expand t y) :=
  by_block _ _ (cycle_cycle s t h _ _)

/-- Use the row number as the least significant digit in each range.
This works even if one of the input codes is empty. -/
def lift {n k l : Nat} (f : Fin k → Word n) (g : Fin l → Word (n + 1)) :
    Fin (27 * k + 19 * l) → Word (n + 6) := fun i =>
  if h : i.val < 27 * k then
    put (fixed.get ⟨i.val % 27, by omega⟩) (f ⟨i.val / 27, by omega⟩)
  else
    expand ⟨(i.val - 27 * k) % 19, by omega⟩ (g ⟨(i.val - 27 * k) / 19, by omega⟩)

theorem lift_code {n k l : Nat} {f : Fin k → Word n} {g : Fin l → Word (n + 1)}
    (hf : Code f) (hg : Code g) : Code (lift f g) := by
  intro i j hij
  unfold lift
  split <;> split
  · by_cases hr : i.val % 27 = j.val % 27
    · exact by_tail _ _ (hf _ _ (by
        intro he
        have hv := congrArg Fin.val he
        dsimp only at hv
        apply hij
        apply Fin.ext
        omega))
    · exact by_block _ _ (fixed_fixed _ _ (by intro he; apply hr; exact congrArg Fin.val he))
  · exact by_block _ _ (fixed_cycle _ _ _)
  · exact sep_symm (by_block _ _ (fixed_cycle _ _ _))
  · by_cases hr : (i.val - 27 * k) % 19 = (j.val - 27 * k) % 19
    · have eq : (⟨(i.val - 27 * k) % 19, by omega⟩ : Fin 19) =
          ⟨(j.val - 27 * k) % 19, by omega⟩ := Fin.ext hr
      rw [eq]
      exact same_row _ (hg _ _ (by
        intro he
        have hv := congrArg Fin.val he
        dsimp only at hv
        apply hij
        apply Fin.ext
        omega))
    · exact different_rows _ _ (by intro he; apply hr; exact congrArg Fin.val he)

theorem recurrence {n k l : Nat} (h : ∃ f : Fin k → Word n, Code f)
    (h' : ∃ g : Fin l → Word (n + 1), Code g) :
    ∃ F : Fin (27 * k + 19 * l) → Word (n + 6), Code F := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨lift f g, lift_code hf hg⟩

/-- The ordinary binary instantiation has 65 codewords of length six. -/
theorem length_six : ∃ F : Fin 65 → Word 6, Code F := by
  let f : Fin 1 → Word 0 := fun _ _ => 0
  let g : Fin 2 → Word 1 := fun j _ => ⟨j.val, by omega⟩
  have hf : Code f := by intro i j hij; exact False.elim (hij (Subsingleton.elim _ _))
  have hg : Code g := by
    intro i j hij
    refine ⟨0, ?_⟩
    simp only [g, Gap]
    omega
  exact recurrence (n := 0) (k := 1) (l := 2) ⟨f, hf⟩ ⟨g, hg⟩

#print axioms fixed_fixed
#print axioms fixed_cycle
#print axioms cycle_cycle
#print axioms cycle_step
#print axioms Code.injective
#print axioms lift_code
#print axioms recurrence
#print axioms length_six

end NineAntihole

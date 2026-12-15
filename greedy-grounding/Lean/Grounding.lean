import Std

/-!
# A pinned Gaussian tree: exact grounded inverses and all two-step choices

There are nine free coordinates: 0 is the center, 1 and 5 are anchors,
2--4 and 6--8 are their respective leaves. The permanent pin is omitted.
The pin-to-center resistance is 8, center-to-anchor resistances are 1,
and the six leaf resistances are 1/16. We use the integer matrix 8L.

A covariance is stored as its integer numerator and positive common
denominator. For every selection of up to two distinct coordinates we
verify the inverse equations with zero padding, not a floating-point
estimate of those inverses. All comparisons are by cross multiplication.
-/

namespace Grounding

abbrev Node := Fin 9

/-- The ith row of eight times the pinned Laplacian applied to f. -/
def network (i : Node) (f : Node → Int) : Int :=
  if i = 0 then f 0 + 8*(f 0 - f 1) + 8*(f 0 - f 5)
  else if i = 1 then
    8*(f 1 - f 0) + 128*((f 1 - f 2) + (f 1 - f 3) + (f 1 - f 4))
  else if i = 5 then
    8*(f 5 - f 0) + 128*((f 5 - f 6) + (f 5 - f 7) + (f 5 - f 8))
  else 128*(f i - f (if i.val < 5 then 1 else 5))

structure Cov where
  den : Int
  num : Node → Node → Int

def traceNum (A : Cov) :=
  A.num 0 0 + A.num 1 1 + A.num 2 2 + A.num 3 3 + A.num 4 4 +
  A.num 5 5 + A.num 6 6 + A.num 7 7 + A.num 8 8

/-- Inverse of the free principal submatrix, padded by zero rows and columns.
Symmetry makes these right-inverse equations left-inverse equations too. -/
def Inverse (pinned : Node → Bool) (A : Cov) : Prop :=
  0 < A.den ∧
  (∀ i j, A.num i j = A.num j i) ∧
  (∀ i j, pinned i = true → A.num i j = 0) ∧
  (∀ i j, pinned i = false → network i (fun v => A.num v j) =
    if i = j then 8*A.den else 0)

/-- Schur update at the observed coordinate x. -/
def observe (A : Cov) (x : Node) : Cov :=
  ⟨A.den*A.num x x,
   fun i j => A.num x x * A.num i j - A.num i x * A.num x j⟩

private theorem linearity (A : Cov) (x i j : Node) :
    network i (fun v => (observe A x).num v j) =
    A.num x x * network i (fun v => A.num v j) -
    A.num x j * network i (fun v => A.num v x) := by
  unfold network
  dsimp only [observe]
  by_cases a : i = 0
  · simp only [ite_eq_left a]; grind
  by_cases b : i = 1
  · simp only [ite_eq_right a, ite_eq_left b]; grind
  by_cases c : i = 5
  · simp only [ite_eq_right a, ite_eq_right b, ite_eq_left c]; grind
  · simp only [ite_eq_right a, ite_eq_right b, ite_eq_right c]; grind

theorem observe_inverse {s : Node → Bool} {A : Cov} (h : Inverse s A)
    (x : Node) (pos : 0 < A.num x x) :
    Inverse (fun i => s i || i == x) (observe A x) := by
  obtain ⟨hd,sym,zero,eqn⟩ := h
  refine ⟨Int.mul_pos hd pos, ?_, ?_, ?_⟩
  · intro i j
    dsimp only [observe]
    rw [sym i j, sym i x, sym x j]
    grind
  · intro i j hi
    simp only [Bool.or_eq_true, beq_iff_eq] at hi
    dsimp only [observe]
    rcases hi with hs | rfl
    · rw [zero i j hs,zero i x hs]
      grind
    · grind
  · intro i j hi
    simp at hi
    rw [linearity, eqn i j hi.1, eqn i x hi.1, ite_eq_right hi.2]
    dsimp only [observe]
    split <;> grind

/-- Common-path covariance for the pinned tree, scaled by 16. -/
def base : Cov :=
  ⟨16, fun i j =>
    if i = 0 ∨ j = 0 then 128
    else if (i.val < 5) ↔ (j.val < 5) then
      if i = j ∧ i ≠ 1 ∧ i ≠ 5 then 145 else 144
    else 128⟩

theorem base_inverse : Inverse (fun _ => false) base := by
  unfold Inverse
  decide +kernel

def single (i : Node) := observe base i
def pair (i j : Node) := observe (single i) j

theorem single_inverse (i : Node) : Inverse (fun a => a == i) (single i) := by
  have h : ∀ x, 0 < base.num x x := by decide +kernel
  simpa only [single, Bool.false_or] using observe_inverse base_inverse i (h i)

theorem pair_inverse (i j : Node) (d : i ≠ j) :
    Inverse (fun a => a == i || a == j) (pair i j) := by
  have h : ∀ x y, x ≠ y → 0 < (single x).num y y := by decide +kernel
  exact observe_inverse (single_inverse i) j (h i j d)

/-- The center is uniquely best as a singleton, with trace 67/8. -/
theorem unique_center :
    8*traceNum (single 0) = 67*(single 0).den ∧
    ∀ i, i ≠ 0 → 67*(single i).den < 8*traceNum (single i) := by
  decide +kernel

/-- Every completion of the greedy first choice costs at least 35/8.
Taking an anchor achieves this lower bound. -/
theorem greedy_trace :
    8*traceNum (pair 0 1) = 35*(pair 0 1).den ∧
    ∀ i, i ≠ 0 → 35*(pair 0 i).den ≤ 8*traceNum (pair 0 i) := by
  decide +kernel

/-- The optimal trace is 115/136, achieved at the two anchors. -/
theorem optimal_trace :
    136*traceNum (pair 1 5) = 115*(pair 1 5).den ∧
    ∀ i j, i ≠ j → 115*(pair i j).den ≤ 136*traceNum (pair i j) := by
  decide +kernel

/-- The direct cost ratio is 119/23 and thus exceeds 5. -/
theorem ratio :
    23 * traceNum (pair 0 1) * (pair 1 5).den =
      119 * traceNum (pair 1 5) * (pair 0 1).den ∧
    5 * traceNum (pair 1 5) * (pair 0 1).den <
      traceNum (pair 0 1) * (pair 1 5).den := by
  decide +kernel

#print axioms observe_inverse
#print axioms base_inverse
#print axioms single_inverse
#print axioms pair_inverse
#print axioms unique_center
#print axioms greedy_trace
#print axioms optimal_trace
#print axioms ratio

def noWorse (A B : Cov) : Prop :=
  traceNum A * B.den ≤ traceNum B * A.den

def Greedy (i j : Node) : Prop :=
  i ≠ j ∧
  (∀ v, noWorse (single i) (single v)) ∧
  (∀ v, v ≠ i → noWorse (pair i j) (pair i v))

def Optimal (a b : Node) : Prop :=
  a ≠ b ∧ ∀ u v, u ≠ v → noWorse (pair a b) (pair u v)

theorem greedy_choices (i j : Node) :
    Greedy i j ↔ i = 0 ∧ (j = 1 ∨ j = 5) := by
  have all : ∀ x y, Greedy x y ↔ x = 0 ∧ (y = 1 ∨ y = 5) := by
    unfold Greedy noWorse
    decide +kernel
  exact all i j

theorem optimal_choices (a b : Node) :
    Optimal a b ↔ (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1) := by
  have all : ∀ i j, Optimal i j ↔ (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) := by
    unfold Optimal noWorse
    decide +kernel
  exact all a b

/-- Each possible tie-breaking has the stated cost ratio to each optimum. -/
theorem all_ratios {i j a b : Node} (g : Greedy i j) (o : Optimal a b) :
    23 * traceNum (pair i j) * (pair a b).den =
      119 * traceNum (pair a b) * (pair i j).den := by
  obtain ⟨rfl, j0⟩ := (greedy_choices i j).mp g
  have ab := (optimal_choices a b).mp o
  rcases j0 with rfl | rfl <;>
    rcases ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    decide +kernel

#print axioms greedy_choices
#print axioms optimal_choices
#print axioms all_ratios

end Grounding

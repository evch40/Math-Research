import Std

/-!
# An auxiliary distinguishability relation alongside three nine-letter channels

A graph is represented by its edge relation. H is the graph of pairs not
already distinguished by the three ordinary letters. The ancillary channel
must distinguish those pairs, i.e., realize a graph homomorphism H → E.

The finite searches are *not* formalized in this file. Their roles are
explicit assumptions, not axioms. The elementary two-dimensional panel
bound is a further named hypothesis in the window upper bound.
-/

namespace Ancillary

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

structure Triple where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq, Repr

abbrev Edge (V : Type) := V → V → Prop

def contact (q x y : Nat) : Prop :=
  x+1 = y ∨ y+1 = x ∨ (x+1 = q ∧ y = 0) ∨ (y+1 = q ∧ x = 0)

def cycle (q : Nat) : Edge (Fin q) := fun i j => contact q i.val j.val

def sep (a b : Triple) : Prop :=
  contact 9 a.x b.x ∨ contact 9 a.y b.y ∨ contact 9 a.z b.z

def valid {n : Nat} (f : Fin n → Triple) : Prop :=
  ∀ i, (f i).x < 9 ∧ (f i).y < 9 ∧ (f i).z < 9

def near {n : Nat} (f : Fin n → Triple) : Edge (Fin n) :=
  fun i j => i ≠ j ∧ ¬sep (f i) (f j)

def maps {U V : Type} (R : Edge U) (S : Edge V) : Prop :=
  ∃ g : U → V, ∀ i j, R i j → S (g i) (g j)

def triangleFree {V : Type} (E : Edge V) : Prop :=
  ∀ a b c, E a b → E b c → E c a → False

def admits {V : Type} (E : Edge V) (n : Nat) : Prop :=
  ∃ f : Fin n → Triple, valid f ∧ maps (near f) E

theorem admits_iff {V : Type} {E : Edge V} {n : Nat} :
    admits E n ↔ ∃ f : Fin n → Triple, ∃ g : Fin n → V,
      valid f ∧ ∀ i j, i ≠ j → sep (f i) (f j) ∨ E (g i) (g j) := by
  constructor
  · rintro ⟨f, hf, g, hg⟩
    refine ⟨f, g, hf, fun i j hij => ?_⟩
    by_cases h : sep (f i) (f j)
    · exact .inl h
    · exact .inr (hg i j ⟨hij, h⟩)
  · rintro ⟨f, g, hf, hg⟩
    exact ⟨f, hf, g, fun i j h => (hg i j h.1).resolve_left h.2⟩

theorem comp {U V W : Type} {R : Edge U} {S : Edge V} {T : Edge W}
    (a : maps R S) (b : maps S T) : maps R T := by
  obtain ⟨g, hg⟩ := a
  obtain ⟨h, hh⟩ := b
  exact ⟨fun i => h (g i), fun i j hij => hh _ _ (hg i j hij)⟩

theorem pull {U V : Type} {R : Edge U} {S : Edge V}
    (a : maps R S) (h : triangleFree S) : triangleFree R := by
  obtain ⟨g, hg⟩ := a
  exact fun i j k x y z => h _ _ _ (hg i j x) (hg j k y) (hg k i z)

theorem pentagon_injective {V : Type} {E : Edge V} (hE : triangleFree E)
    {g : Fin 5 → V} (hg : ∀ i j, cycle 5 i j → E (g i) (g j)) :
    Function.Injective g := by
  have dist : ∀ i j : Fin 5, i ≠ j → cycle 5 i j ∨
      ∃ k l : Fin 5, cycle 5 i k ∧ cycle 5 k l ∧ cycle 5 l j := by
    unfold cycle contact
    decide +kernel
  intro i j eq
  apply Classical.byContradiction
  intro h
  rcases dist i j h with d | ⟨k, l, d, e, f⟩
  · have u := hg i j d
    rw [eq] at u
    exact hE _ _ _ u u u
  · have u := hg l j f
    rw [←eq] at u
    exact hE _ _ _ (hg i k d) (hg k l e) u

def binary (i : Fin 16) : Triple :=
  ⟨i.val % 2, i.val / 2 % 2, i.val / 4 % 2⟩

def bit (i : Fin 16) : Fin 2 := ⟨i.val / 8, by omega⟩

theorem cube : admits (cycle 2) 16 := by
  refine admits_iff.mpr ⟨binary, bit, ?_⟩
  unfold valid cycle sep contact
  decide +kernel

theorem lower16 {V : Type} {E : Edge V} {x y : V}
    (h : E x y) (g : E y x) : admits E 16 := by
  obtain ⟨f, hf, u⟩ := cube
  refine ⟨f, hf, comp u ⟨fun i => if i.val = 0 then x else y, ?_⟩⟩
  intro i j hij
  unfold cycle contact at hij
  simp only
  split <;> split
  · omega
  · exact h
  · exact g
  · omega

def seed (i : Fin 17) : Triple :=
  match i.val with
  | 0 => ⟨4, 2, 4⟩
  | 1 => ⟨4, 4, 3⟩
  | 2 => ⟨3, 4, 8⟩
  | 3 => ⟨3, 6, 7⟩
  | 4 => ⟨2, 1, 2⟩
  | 5 => ⟨2, 3, 1⟩
  | 6 => ⟨1, 3, 6⟩
  | 7 => ⟨1, 5, 5⟩
  | 8 => ⟨8, 4, 8⟩
  | 9 => ⟨8, 6, 7⟩
  | 10 => ⟨7, 6, 1⟩
  | 11 => ⟨7, 8, 0⟩
  | 12 => ⟨6, 3, 6⟩
  | 13 => ⟨6, 5, 5⟩
  | 14 => ⟨5, 5, 1⟩
  | 15 => ⟨5, 7, 0⟩
  | _ => ⟨0, 0, 0⟩

def extra (i : Fin 17) : Fin 5 :=
  match i.val with
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 3
  | 5 => 3
  | 6 => 3
  | 7 => 3
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 4
  | 13 => 4
  | 14 => 4
  | 15 => 4
  | _ => 0

theorem lower_pentagon : admits (cycle 5) 17 := by
  refine admits_iff.mpr ⟨seed, extra, ?_⟩
  unfold valid cycle sep contact
  decide +kernel

-- The reduction of the 17-row threshold. The hypothesis is the exclusion
-- by Threshold17.cpp, not a fact asserted without proof.
def exclusion17 : Prop :=
  ∀ f : Fin 17 → Triple, valid f → triangleFree (near f) → maps (cycle 5) (near f)

theorem criterion17 {V : Type} {E : Edge V} (free : triangleFree E)
    (checked : exclusion17) : admits E 17 ↔ maps (cycle 5) E := by
  constructor
  · rintro ⟨f, hf, g⟩
    exact comp (checked f hf (pull g free)) g
  · intro p
    obtain ⟨f, hf, u⟩ := lower_pentagon
    exact ⟨f, hf, comp u p⟩

-- templates.txt, one eighteen-row triple at each index.
def template (k : Fin 12) (i : Fin 18) : Triple :=
  match k.val with
  | 0 => 
    match i.val with
    | 0 => ⟨0, 0, 0⟩
    | 1 => ⟨0, 1, 2⟩
    | 2 => ⟨1, 2, 7⟩
    | 3 => ⟨1, 3, 0⟩
    | 4 => ⟨2, 6, 5⟩
    | 5 => ⟨2, 7, 7⟩
    | 6 => ⟨3, 1, 3⟩
    | 7 => ⟨3, 4, 5⟩
    | 8 => ⟨4, 7, 1⟩
    | 9 => ⟨4, 8, 3⟩
    | 10 => ⟨5, 2, 8⟩
    | 11 => ⟨5, 3, 1⟩
    | 12 => ⟨6, 4, 6⟩
    | 13 => ⟨6, 5, 8⟩
    | 14 => ⟨7, 0, 6⟩
    | 15 => ⟨7, 8, 4⟩
    | 16 => ⟨8, 5, 2⟩
    | _ => ⟨8, 6, 4⟩
  | 1 => 
    match i.val with
    | 0 => ⟨0, 0, 0⟩
    | 1 => ⟨0, 1, 2⟩
    | 2 => ⟨1, 2, 7⟩
    | 3 => ⟨1, 3, 0⟩
    | 4 => ⟨2, 6, 5⟩
    | 5 => ⟨2, 7, 7⟩
    | 6 => ⟨3, 1, 3⟩
    | 7 => ⟨3, 4, 5⟩
    | 8 => ⟨4, 7, 1⟩
    | 9 => ⟨4, 8, 3⟩
    | 10 => ⟨5, 2, 8⟩
    | 11 => ⟨5, 3, 1⟩
    | 12 => ⟨6, 5, 8⟩
    | 13 => ⟨6, 6, 4⟩
    | 14 => ⟨7, 0, 6⟩
    | 15 => ⟨7, 8, 4⟩
    | 16 => ⟨8, 4, 6⟩
    | _ => ⟨8, 5, 2⟩
  | 2 => 
    match i.val with
    | 0 => ⟨0, 0, 0⟩
    | 1 => ⟨0, 1, 2⟩
    | 2 => ⟨1, 2, 7⟩
    | 3 => ⟨1, 3, 0⟩
    | 4 => ⟨2, 6, 5⟩
    | 5 => ⟨2, 7, 7⟩
    | 6 => ⟨3, 3, 1⟩
    | 7 => ⟨3, 4, 5⟩
    | 8 => ⟨4, 7, 1⟩
    | 9 => ⟨4, 8, 3⟩
    | 10 => ⟨5, 0, 8⟩
    | 11 => ⟨5, 1, 3⟩
    | 12 => ⟨6, 5, 8⟩
    | 13 => ⟨6, 6, 4⟩
    | 14 => ⟨7, 2, 6⟩
    | 15 => ⟨7, 8, 4⟩
    | 16 => ⟨8, 4, 6⟩
    | _ => ⟨8, 5, 2⟩
  | 3 => 
    match i.val with
    | 0 => ⟨0, 0, 0⟩
    | 1 => ⟨0, 1, 2⟩
    | 2 => ⟨1, 2, 7⟩
    | 3 => ⟨1, 3, 0⟩
    | 4 => ⟨2, 6, 5⟩
    | 5 => ⟨2, 7, 7⟩
    | 6 => ⟨3, 3, 1⟩
    | 7 => ⟨3, 4, 5⟩
    | 8 => ⟨4, 7, 1⟩
    | 9 => ⟨4, 8, 3⟩
    | 10 => ⟨5, 1, 3⟩
    | 11 => ⟨5, 2, 6⟩
    | 12 => ⟨6, 4, 6⟩
    | 13 => ⟨6, 5, 8⟩
    | 14 => ⟨7, 0, 8⟩
    | 15 => ⟨7, 8, 4⟩
    | 16 => ⟨8, 5, 2⟩
    | _ => ⟨8, 6, 4⟩
  | 4 => 
    match i.val with
    | 0 => ⟨0, 0, 0⟩
    | 1 => ⟨0, 1, 2⟩
    | 2 => ⟨1, 2, 7⟩
    | 3 => ⟨1, 3, 0⟩
    | 4 => ⟨2, 6, 5⟩
    | 5 => ⟨2, 7, 7⟩
    | 6 => ⟨3, 3, 1⟩
    | 7 => ⟨3, 4, 5⟩
    | 8 => ⟨4, 7, 1⟩
    | 9 => ⟨4, 8, 3⟩
    | 10 => ⟨5, 1, 3⟩
    | 11 => ⟨5, 2, 6⟩
    | 12 => ⟨6, 5, 8⟩
    | 13 => ⟨6, 6, 4⟩
    | 14 => ⟨7, 0, 8⟩
    | 15 => ⟨7, 8, 4⟩
    | 16 => ⟨8, 4, 6⟩
    | _ => ⟨8, 5, 2⟩
  | 5 => 
    match i.val with
    | 0 => ⟨0, 0, 0⟩
    | 1 => ⟨0, 1, 2⟩
    | 2 => ⟨1, 2, 7⟩
    | 3 => ⟨1, 3, 0⟩
    | 4 => ⟨2, 6, 5⟩
    | 5 => ⟨2, 7, 7⟩
    | 6 => ⟨3, 3, 1⟩
    | 7 => ⟨3, 4, 5⟩
    | 8 => ⟨4, 7, 1⟩
    | 9 => ⟨4, 8, 3⟩
    | 10 => ⟨5, 1, 3⟩
    | 11 => ⟨5, 2, 8⟩
    | 12 => ⟨6, 4, 6⟩
    | 13 => ⟨6, 5, 8⟩
    | 14 => ⟨7, 0, 6⟩
    | 15 => ⟨7, 8, 4⟩
    | 16 => ⟨8, 5, 2⟩
    | _ => ⟨8, 6, 4⟩
  | 6 => 
    match i.val with
    | 0 => ⟨0, 0, 0⟩
    | 1 => ⟨0, 1, 2⟩
    | 2 => ⟨1, 2, 7⟩
    | 3 => ⟨1, 3, 0⟩
    | 4 => ⟨2, 6, 5⟩
    | 5 => ⟨2, 7, 7⟩
    | 6 => ⟨3, 3, 1⟩
    | 7 => ⟨3, 4, 5⟩
    | 8 => ⟨4, 7, 1⟩
    | 9 => ⟨4, 8, 3⟩
    | 10 => ⟨5, 1, 3⟩
    | 11 => ⟨5, 2, 8⟩
    | 12 => ⟨6, 5, 8⟩
    | 13 => ⟨6, 6, 4⟩
    | 14 => ⟨7, 0, 6⟩
    | 15 => ⟨7, 8, 4⟩
    | 16 => ⟨8, 4, 6⟩
    | _ => ⟨8, 5, 2⟩
  | 7 => 
    match i.val with
    | 0 => ⟨0, 0, 0⟩
    | 1 => ⟨0, 1, 2⟩
    | 2 => ⟨1, 2, 7⟩
    | 3 => ⟨1, 3, 0⟩
    | 4 => ⟨2, 6, 5⟩
    | 5 => ⟨2, 7, 7⟩
    | 6 => ⟨3, 3, 3⟩
    | 7 => ⟨3, 4, 5⟩
    | 8 => ⟨4, 7, 1⟩
    | 9 => ⟨4, 8, 3⟩
    | 10 => ⟨5, 0, 8⟩
    | 11 => ⟨5, 1, 1⟩
    | 12 => ⟨6, 5, 8⟩
    | 13 => ⟨6, 6, 4⟩
    | 14 => ⟨7, 2, 6⟩
    | 15 => ⟨7, 8, 4⟩
    | 16 => ⟨8, 4, 6⟩
    | _ => ⟨8, 5, 2⟩
  | 8 => 
    match i.val with
    | 0 => ⟨0, 0, 0⟩
    | 1 => ⟨0, 1, 2⟩
    | 2 => ⟨1, 2, 7⟩
    | 3 => ⟨1, 3, 0⟩
    | 4 => ⟨2, 6, 5⟩
    | 5 => ⟨2, 7, 7⟩
    | 6 => ⟨3, 3, 3⟩
    | 7 => ⟨3, 4, 5⟩
    | 8 => ⟨4, 7, 1⟩
    | 9 => ⟨4, 8, 3⟩
    | 10 => ⟨5, 1, 1⟩
    | 11 => ⟨5, 2, 6⟩
    | 12 => ⟨6, 5, 8⟩
    | 13 => ⟨6, 6, 4⟩
    | 14 => ⟨7, 0, 8⟩
    | 15 => ⟨7, 8, 4⟩
    | 16 => ⟨8, 4, 6⟩
    | _ => ⟨8, 5, 2⟩
  | 9 => 
    match i.val with
    | 0 => ⟨0, 0, 0⟩
    | 1 => ⟨0, 1, 2⟩
    | 2 => ⟨1, 2, 7⟩
    | 3 => ⟨1, 3, 0⟩
    | 4 => ⟨2, 7, 7⟩
    | 5 => ⟨2, 8, 3⟩
    | 6 => ⟨3, 1, 3⟩
    | 7 => ⟨3, 4, 5⟩
    | 8 => ⟨4, 6, 5⟩
    | 9 => ⟨4, 7, 1⟩
    | 10 => ⟨5, 0, 8⟩
    | 11 => ⟨5, 3, 1⟩
    | 12 => ⟨6, 5, 8⟩
    | 13 => ⟨6, 6, 4⟩
    | 14 => ⟨7, 2, 6⟩
    | 15 => ⟨7, 8, 4⟩
    | 16 => ⟨8, 4, 6⟩
    | _ => ⟨8, 5, 2⟩
  | 10 => 
    match i.val with
    | 0 => ⟨0, 0, 0⟩
    | 1 => ⟨0, 1, 2⟩
    | 2 => ⟨1, 2, 7⟩
    | 3 => ⟨1, 3, 0⟩
    | 4 => ⟨2, 7, 7⟩
    | 5 => ⟨2, 8, 3⟩
    | 6 => ⟨3, 1, 3⟩
    | 7 => ⟨3, 4, 5⟩
    | 8 => ⟨4, 6, 5⟩
    | 9 => ⟨4, 7, 8⟩
    | 10 => ⟨5, 0, 8⟩
    | 11 => ⟨5, 3, 1⟩
    | 12 => ⟨6, 5, 1⟩
    | 13 => ⟨6, 6, 4⟩
    | 14 => ⟨7, 2, 6⟩
    | 15 => ⟨7, 8, 4⟩
    | 16 => ⟨8, 4, 6⟩
    | _ => ⟨8, 5, 2⟩
  | _ => 
    match i.val with
    | 0 => ⟨0, 0, 0⟩
    | 1 => ⟨0, 1, 2⟩
    | 2 => ⟨1, 3, 0⟩
    | 3 => ⟨1, 4, 5⟩
    | 4 => ⟨2, 7, 7⟩
    | 5 => ⟨2, 8, 3⟩
    | 6 => ⟨3, 2, 7⟩
    | 7 => ⟨3, 3, 3⟩
    | 8 => ⟨4, 6, 5⟩
    | 9 => ⟨4, 7, 1⟩
    | 10 => ⟨5, 0, 8⟩
    | 11 => ⟨5, 1, 1⟩
    | 12 => ⟨6, 4, 6⟩
    | 13 => ⟨6, 5, 8⟩
    | 14 => ⟨7, 2, 6⟩
    | 15 => ⟨7, 8, 4⟩
    | 16 => ⟨8, 5, 2⟩
    | _ => ⟨8, 6, 4⟩

theorem template_valid : ∀ k : Fin 12, valid (template k) := by
  unfold valid
  decide +kernel

def census18 : Prop :=
  ∀ f : Fin 18 → Triple, valid f → triangleFree (near f) →
    ∃ k : Fin 12, maps (near (template k)) (near f)

theorem criterion18 {V : Type} {E : Edge V} (free : triangleFree E)
    (checked : census18) :
    admits E 18 ↔ ∃ k : Fin 12, maps (near (template k)) E := by
  constructor
  · rintro ⟨f, hf, g⟩
    obtain ⟨k, z⟩ := checked f hf (pull g free)
    exact ⟨k, comp z g⟩
  · rintro ⟨k, u⟩
    exact ⟨template k, template_valid k, u⟩

def indicator (x t : Nat) : Nat :=
  if (x + 9 - t) % 9 ∈ [0, 2, 4, 6] then 1 else 0

theorem four (x : Nat) (hx : x < 9) :
    indicator x 0 +
    indicator x 1 +
    indicator x 2 +
    indicator x 3 +
    indicator x 4 +
    indicator x 5 +
    indicator x 6 +
    indicator x 7 +
    indicator x 8 = 4 := by
  have h : ∀ y : Fin 9,
    indicator y.val 0 +
    indicator y.val 1 +
    indicator y.val 2 +
    indicator y.val 3 +
    indicator y.val 4 +
    indicator y.val 5 +
    indicator y.val 6 +
    indicator y.val 7 +
    indicator y.val 8 = 4 := by decide +kernel
  exact h ⟨x,hx⟩

def count (l : List Triple) (t : Nat) := (l.map fun a => indicator a.x t).sum

theorem cover (l : List Triple) (h : ∀ x ∈ l, x.x < 9) :
    count l 0 + count l 1 + count l 2 + count l 3 + count l 4 + count l 5 + count l 6 + count l 7 + count l 8 =
    4 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    specialize ih (fun x hx => h x (by simp [hx]))
    have ha := four a.x (h a (by simp))
    simp only [count, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

def panelBound : Prop :=
  ∀ n (f : Fin n → Triple), valid f → triangleFree (near f) →
    ∀ t : Fin 9, count ((List.finRange n).map f) t.val ≤ 8

theorem upper18 {V : Type} {E : Edge V} (free : triangleFree E)
    (panels : panelBound) {n : Nat} (code : admits E n) : n ≤ 18 := by
  obtain ⟨f, hf, g⟩ := code
  have h := panels n f hf (pull g free)
  let l := (List.finRange n).map f
  have hl : l.length = n := by simp [l]
  have hm : ∀ x ∈ l, x.x < 9 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact (hf i).1
  have sum := cover l hm
  rw [hl] at sum
  have h0 : count l 0 ≤ 8 := h 0
  have h1 : count l 1 ≤ 8 := h 1
  have h2 : count l 2 ≤ 8 := h 2
  have h3 : count l 3 ≤ 8 := h 3
  have h4 : count l 4 ≤ 8 := h 4
  have h5 : count l 5 ≤ 8 := h 5
  have h6 : count l 6 ≤ 8 := h 6
  have h7 : count l 7 ≤ 8 := h 7
  have h8 : count l 8 ≤ 8 := h 8
  omega

#print axioms lower_pentagon
#print axioms lower16
#print axioms pentagon_injective
#print axioms criterion17
#print axioms template_valid
#print axioms criterion18
#print axioms upper18

end Ancillary


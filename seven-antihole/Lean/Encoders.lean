import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import ResidualSeven

/-!
# Encoding free letters and a finite residual alphabet
-/
open ResidualSeven

namespace CycleCoding
noncomputable section

abbrev Tail (n : ℕ) := Fin n → Letter

def apart {n : ℕ} (u v : Tail n) := ∃ i, gap (u i).val (v i).val
def apart5 (u v : Word) := ∃ i, gap (u.get i).val (v.get i).val

def cross {X Y : Type} (r : X → X → Prop) (s : Y → Y → Prop) (a b : X × Y) :=
  r a.1 b.1 ∨ s a.2 b.2

def good {X I : Type} (r : X → X → Prop) (f : I → X) :=
  ∀ i j, i ≠ j → r (f i) (f j)

def Code {X : Type} (r : X → X → Prop) (n m : ℕ) :=
  ∃ f : Fin m → X × Tail n, good (cross r apart) f

abbrev S := {z : Letter × Letter // R z.1 z.2}

def rs (a b : S) := gap a.1.1.val b.1.1.val ∨ gap a.1.2.val b.1.2.val

def plain (_ _ : Unit) := False

lemma flipGap {i j : ℕ} (h : gap i j) : gap j i := h.symm

lemma flip5 {u v : Word} (h : apart5 u v) : apart5 v u := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j, flipGap hj⟩

lemma good.reindex {X I J : Type} {r : X → X → Prop} {f : I → X}
    (hf : good r f) (e : J ≃ I) : good r (f ∘ e) := by
  intro i j h
  exact hf _ _ (e.injective.ne h)

lemma good.cases {X I J : Type} {r : X → X → Prop} {f : I → X} {g : J → X}
    (hf : good r f) (hg : good r g) (h : ∀ i j, r (f i) (g j) ∧ r (g j) (f i)) :
    good r (Sum.elim f g) := by
  rintro (i|i) (j|j) hij
  · exact hf i j (by intro e; rw [e] at hij; exact hij rfl)
  · exact (h i j).1
  · exact (h j i).2
  · exact hg i j (by intro e; rw [e] at hij; exact hij rfl)

def join {n k : ℕ} (u : Tail n) (v : Tail k) : Tail (n+k) :=
  Fin.addCases (motive := fun _ => Letter) u v

def trunc {n k : ℕ} (w : Tail (n+k)) : Tail n := fun i => w (Fin.castAdd k i)
def suffix {n k : ℕ} (w : Tail (n+k)) : Tail k := fun i => w (Fin.natAdd n i)

lemma apart_join {n k : ℕ} {u v : Tail n} {p q : Tail k}
    (h : apart u v ∨ apart p q) : apart (join u p) (join v q) := by
  rcases h with ⟨i,hi⟩ | ⟨i,hi⟩
  · exact ⟨Fin.castAdd k i, by simpa only [join,Fin.addCases_left] using hi⟩
  · exact ⟨Fin.natAdd n i, by simpa only [join,Fin.addCases_right] using hi⟩

lemma apart_split {n k : ℕ} {u v : Tail (n+k)} (h : apart u v) :
    apart (trunc u) (trunc v) ∨ apart (suffix u) (suffix v) := by
  obtain ⟨i,hi⟩ := h
  cases i using Fin.addCases with
  | left j => exact Or.inl ⟨j,hi⟩
  | right j => exact Or.inr ⟨j,hi⟩

abbrev Star (p : Row) := {j : Fin 5 // (p.get j).val = 7}
def size (p : Row) := Fintype.card (Star p)

def unpack (p : Row) (v : Tail (size p)) : Word :=
  Vector.ofFn fun j => if h : (p.get j).val = 7 then
    v (Fintype.equivFin (Star p) ⟨j,h⟩)
  else ⟨(p.get j).val, by have h7 := (p.get j).isLt; omega⟩

lemma getUnpack (p : Row) (v : Tail (size p)) (j : Fin 5) :
    (unpack p v).get j = if h : (p.get j).val = 7 then
        v (Fintype.equivFin (Star p) ⟨j,h⟩)
      else ⟨(p.get j).val, by have h7 := (p.get j).isLt; omega⟩ := by
  change (unpack p v)[j.val] = _
  unfold unpack
  rw [Vector.getElem_ofFn]

lemma fits_unpack (p : Row) (v : Tail (size p)) : fills p (unpack p v) := by
  intro j
  rw [getUnpack]
  split
  · exact Or.inl (by assumption)
  · exact Or.inr rfl

lemma apart_unpack {p : Row} {u v : Tail (size p)} (h : apart u v) :
    apart5 (unpack p u) (unpack p v) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨⟨j,hj⟩,rfl⟩ := (Fintype.equivFin (Star p)).surjective i
  exact ⟨j,by rw [getUnpack,getUnpack,dite_eq_left hj,dite_eq_left hj]; exact hi⟩

theorem build_patterns {X : Type} {r : X → X → Prop} {n k : ℕ} (p : Fin k → Row)
    (hc : ∀ i j, i ≠ j → Sep (p i) (p j)) (m : Fin k → ℕ)
    (ha : ∀ i, Code r (n + size (p i)) (m i)) :
    ∃ f : Fin (∑ i, m i) → X × Tail n × Word,
      good (cross r (cross apart apart5)) f ∧ ∀ a, ∃ i, fills (p i) (f a).2.2 := by
  choose u hu using ha
  let J := Σ i : Fin k, Fin (m i)
  let g : J → X × Tail n × Word := fun ⟨i,a⟩ =>
    let w := u i a
    (w.1,trunc w.2,unpack (p i) (suffix w.2))
  let e : Fin (∑ i, m i) ≃ J := (Fintype.equivFinOfCardEq (by
    simp only [J,Fintype.card_sigma,Fintype.card_fin])).symm
  refine ⟨g ∘ e,good.reindex ?_ e,?_⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩ hab
    by_cases hij : i = j
    · subst j
      have diff : a ≠ b := by intro h; subst b; exact hab rfl
      rcases hu i a b diff with hx|hw
      · exact Or.inl hx
      rcases apart_split hw with ht|hs
      · exact Or.inr (Or.inl ht)
      · exact Or.inr (Or.inr (apart_unpack hs))
    · exact Or.inr (Or.inr (sep_fills (hc i j hij) (fits_unpack _ _) (fits_unpack _ _)))
  · intro a
    exact ⟨(e a).1, fits_unpack _ _⟩

theorem sizes_A : ∀ i : Fin 22, size (A.get i) = (if i.val < 13 then 0 else if i.val < 21 then 1 else 2) := by
  decide +kernel

theorem sizes_B : ∀ i : Fin 15, size (B.get i) = (if i.val < 4 then 1 else 0) := by
  decide +kernel

def expand (s : S) : Word := unpack (E s.1.1 s.1.2) (fun _ => 0)

set_option maxHeartbeats 800000 in
theorem composeA {X : Type} {r : X → X → Prop} {n m₀ m₁ m₂ m₃ : ℕ}
    (h₀ : Code r n m₀) (h₁ : Code r (n+1) m₁) (h₂ : Code r (n+2) m₂)
    (h₃ : Code (cross r rs) n m₃) :
    Code r (n+5) (13*m₀ + 8*m₁ + m₂ + m₃) := by
  let m : Fin 22 → ℕ := fun i => if i.val < 13 then m₀ else if i.val < 21 then m₁ else m₂
  have he : ∑ i, m i = 13*m₀ + 8*m₁ + m₂ := by
    have h0 : (Finset.univ.filter (fun i : Fin 22 => i.val < 13)).card = 13 := by decide +kernel
    have h1 : ((Finset.univ.filter (fun i : Fin 22 => ¬ i.val < 13)).filter
       (fun i => i.val < 21)).card = 8 := by decide +kernel
    have h2 : ((Finset.univ.filter (fun i : Fin 22 => ¬ i.val < 13)).filter
       (fun i => ¬ i.val < 21)).card = 1 := by decide +kernel
    unfold m
    simp only [Finset.sum_ite, Finset.sum_const, h0,h1,h2, smul_eq_mul]
    omega
  have ha : ∀ i, Code r (n + size (A.get i)) (m i) := by
    intro i
    rw [sizes_A]
    unfold m
    split
    · exact h₀
    · split
      · exact h₁
      · exact h₂
  obtain ⟨f,hf,fill⟩ := build_patterns (fun i => A.get i) A_cross m ha
  obtain ⟨v,hv⟩ := h₃
  let g : Fin m₃ → X × Tail n × Word := fun j => ((v j).1.1,(v j).2,expand (v j).1.2)
  have hg : good (cross r (cross apart apart5)) g := by
    intro i j h
    rcases hv i j h with (hx|hs)|ht
    · exact Or.inl hx
    · exact Or.inr (Or.inr (sep_fills ((E_exact _ _ _ _).mpr hs) (fits_unpack _ _) (fits_unpack _ _)))
    · exact Or.inr (Or.inl ht)
  have both : good (cross r (cross apart apart5)) (Sum.elim f g) := by
    apply good.cases hf hg
    intro i j
    obtain ⟨k,hk⟩ := fill i
    have hh : apart5 (f i).2.2 (g j).2.2 := sep_fills
      (E_cross k _ _ (v j).1.2.property) hk (fits_unpack _ _)
    exact ⟨Or.inr (Or.inr hh),Or.inr (Or.inr (flip5 hh))⟩
  let e : Fin (13*m₀ + 8*m₁ + m₂ + m₃) ≃ (Fin (∑ i, m i) ⊕ Fin m₃) :=
    (Fintype.equivFinOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin,he])).symm
  let t := Sum.elim f g ∘ e
  refine ⟨fun j => ((t j).1, join (t j).2.1 (t j).2.2.get),?_⟩
  intro i j h
  rcases both.reindex e i j h with hx|ht
  · exact Or.inl hx
  · exact Or.inr (apart_join ht)

end
end CycleCoding


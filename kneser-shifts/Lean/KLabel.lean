import FanChains
import CrownBase
import ShoreSwap

/-!
The chain labeling for the Kneser-to-shift obstruction.
We shift each tail color by one so that zero also works as an input label.
-/

open Finset Fan
namespace OddCrown
noncomputable section
variable {α : Type*} [LinearOrder α] {U A B I J : Finset α} {r : ℕ}
    {x h : Finset α → ℕ} {Z W : Face α} {C : Finset (Face α)}

structure Coloring (U : Finset α) (r : ℕ) (x h : Finset α → ℕ) : Prop where
  pos : 1 ≤ r
  size : U.card = 2*r+4
  diag : ∀ A ∈ U.powersetCard (r+1), x A ≠ h A
  edge : ∀ A ∈ U.powersetCard (r+1), ∀ B ∈ U.powersetCard (r+1), Disjoint A B →
    h A = x B ∨ h B = x A

def palette (r : ℕ) (x : Finset α → ℕ) (A : Finset α) : Finset ℕ :=
  (A.powersetCard (r+1)).image (fun S => x S+1)

def peak (r : ℕ) (x : Finset α → ℕ) (A : Finset α) : ℕ :=
  (A.powersetCard (r+1)).sup (fun S => x S+1)

omit [LinearOrder α] in
theorem Coloring.diff (H : Coloring U r x h) (ha : A ∈ U.powersetCard (r+1))
    (hb : B ∈ U.powersetCard (r+1)) (hd : Disjoint A B) : x A ≠ x B := by
  rcases H.edge A ha B hb hd with h1|h2
  · exact fun hh => H.diag A ha (hh.trans h1.symm)
  · exact fun hh => H.diag B hb (hh.symm.trans h2.symm)

omit [LinearOrder α] in
theorem Coloring.cap (H : Coloring U r x h) (hi : I ⊆ U) (hj : J ⊆ U)
    (hd : Disjoint I J) (ha : 2 ≤ (palette r x I).card)
    (hb : 2 ≤ (palette r x J).card) :
    (palette r x I).card = 2 ∧ (palette r x J).card = 2 := by
  apply Crown.square (h := fun A => h A+1) (g := fun A => h A+1) _ ha hb
  intro A hA B hB
  have he := H.edge A (powersetCard_mono hi hA) B (powersetCard_mono hj hB)
    (hd.mono (mem_powersetCard.mp hA).1 (mem_powersetCard.mp hB).1)
  simpa using he

omit [LinearOrder α] in
theorem peak_zero (x : Finset α → ℕ) (ha : A.card ≤ r) : peak r x A = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro B hb
  have := (mem_powersetCard.mp hb).2
  have := card_le_card (mem_powersetCard.mp hb).1
  omega

omit [LinearOrder α] in
theorem peak_self (x : Finset α → ℕ) (ha : A.card = r+1) : peak r x A = x A+1 := by
  simp [peak, ← ha, powersetCard_self]

omit [LinearOrder α] in
theorem peak_le (x : Finset α → ℕ) (r : ℕ) (ha : A ⊆ B) : peak r x A ≤ peak r x B :=
  sup_mono (powersetCard_mono ha)

omit [LinearOrder α] in
theorem peak_get (x : Finset α → ℕ) (ha : r+1 ≤ A.card) :
    ∃ B ∈ A.powersetCard (r+1), peak r x A = x B + 1 :=
  exists_mem_eq_sup _ (powersetCard_nonempty.mpr ha) _

omit [LinearOrder α] in
theorem peak_pos (x : Finset α → ℕ) (ha : r+1 ≤ A.card) : 0 < peak r x A := by
  obtain ⟨_,_,e⟩ := peak_get x ha
  omega

omit [LinearOrder α] in
theorem peak_member {u : ℕ} (hu : peak r x A = u) (hp : 0 < u) :
    u ∈ palette r x A := by
  by_cases ha : A.card ≤ r
  · rw [peak_zero x ha] at hu; omega
  obtain ⟨B,hb,e⟩ := peak_get x (show r+1 ≤ A.card by omega)
  exact mem_image.mpr ⟨B,hb,e.symm.trans hu⟩

omit [LinearOrder α] in
theorem peak_major {u : ℕ} (hu : u ∈ palette r x A) : u ≤ peak r x A := by
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hu
  exact le_sup (f := fun S => x S+1) hb

omit [LinearOrder α] in
theorem palette_mono (r : ℕ) (x : Finset α → ℕ) (ha : A ⊆ B) :
    palette r x A ⊆ palette r x B := image_mono _ (powersetCard_mono ha)

theorem Coloring.distinct (H : Coloring U r x h) (v : Valid U Z)
    (hp : 0 < peak r x Z.1 ∨ 0 < peak r x Z.2) :
    peak r x Z.1 ≠ peak r x Z.2 := by
  intro e
  have h₁ := peak_member (x := x) (r := r) (A := Z.1) rfl (by omega)
  have h₂ := peak_member e.symm (by omega)
  obtain ⟨A,ha,ea⟩ := mem_image.mp h₁
  obtain ⟨B,hb,eb⟩ := mem_image.mp h₂
  have d := H.diff (powersetCard_mono (subset_union_left.trans v.2.2) ha)
    (powersetCard_mono (subset_union_right.trans v.2.2) hb)
    (v.1.mono (mem_powersetCard.mp ha).1 (mem_powersetCard.mp hb).1)
  omega

def Small (r : ℕ) (Z : Face α) : Prop := Z.1.card ≤ r ∧ Z.2.card ≤ r

instance (r : ℕ) (Z : Face α) : Decidable (Small r Z) := by unfold Small; infer_instance

def rankSign (Z : Face α) : Bool :=
  if h : (supp Z).Nonempty then decide ((supp Z).max' h ∈ Z.1) else false

def label (r : ℕ) (x : Finset α → ℕ) (Z : Face α) : Label :=
  if Small r Z then ((supp Z).card, rankSign Z)
  else (2*r + max (peak r x Z.1) (peak r x Z.2), decide (peak r x Z.2 < peak r x Z.1))

theorem Small.upper (s : Small r Z) : (supp Z).card ≤ 2*r := by
  have := card_union_le Z.1 Z.2
  unfold supp
  unfold Small at s
  omega

omit [LinearOrder α] in
theorem Small.down (s : Small r W) (e : sub Z W) : Small r Z :=
  ⟨(card_le_card e.1).trans s.1, (card_le_card e.2).trans s.2⟩

omit [LinearOrder α] in
theorem large_pos (x : Finset α → ℕ) (s : ¬ Small r Z) :
    0 < peak r x Z.1 ∨ 0 < peak r x Z.2 := by
  by_cases he : r+1 ≤ Z.1.card
  · exact .inl (peak_pos x he)
  exact .inr (peak_pos x (by unfold Small at s; omega))

theorem large_lt (x : Finset α → ℕ) (s : ¬ Small r Z) : 2*r < (label r x Z).1 := by
  have := large_pos x s
  simp only [label, ite_eq_right s]
  omega

theorem mag_mono (r : ℕ) (x : Finset α → ℕ) (e : sub Z W) :
    (label r x Z).1 ≤ (label r x W).1 := by
  by_cases sw : Small r W
  · simp only [label, ite_eq_left sw, ite_eq_left (sw.down e)]
    exact card_le_card e.support
  by_cases sz : Small r Z
  · have := large_lt x sw
    simpa only [label, ite_eq_left sz, ite_eq_right sw] using
      sz.upper.trans (large_lt x sw).le
  simp only [label, ite_eq_right sz, ite_eq_right sw]
  exact Nat.add_le_add_left (max_le_max (peak_le x r e.1) (peak_le x r e.2)) _

theorem Coloring.adm (H : Coloring U r x h) : Admissible U (label r x) := by
  constructor
  · intro Z v
    have hs : Small r Z.swap ↔ Small r Z := and_comm
    have vs : supp Z.swap = supp Z := union_comm _ _
    by_cases s : Small r Z
    · simp only [label, ite_eq_left s, ite_eq_left (hs.mpr s), vs, rankSign, dite_eq_left v.2.1,
        Prod.fst_swap]
      have hm := (supp Z).max'_mem v.2.1
      have hf := disjoint_left.mp v.1
      rw [← decide_not]
      congr 2
      apply propext
      exact ⟨fun h h' => hf h' h, fun h => (mem_union.mp hm).resolve_left h⟩
    · have e := H.distinct v (large_pos x s)
      simp only [label, ite_eq_right s, ite_eq_right (mt hs.mp s), Prod.fst_swap, Prod.snd_swap,
        max_comm (peak r x Z.2) (peak r x Z.1), ← decide_not]
      congr 2
      apply propext
      omega
  · intro Z W _ vw e he
    by_cases sw : Small r W
    · simp only [label, ite_eq_left sw, ite_eq_left (sw.down e)] at he
      rw [e.eq_of_card_ge vw.1 he.ge]
    by_cases sz : Small r Z
    · have hlt := large_lt x sw
      rw [← he] at hlt
      simp only [label, ite_eq_left sz] at hlt
      exact False.elim ((not_lt_of_ge sz.upper) hlt)
    have hd := H.distinct vw (large_pos x sw)
    have h₁ := peak_le x r e.1
    have h₂ := peak_le x r e.2
    simp only [label, ite_eq_right sz, ite_eq_right sw] at he ⊢
    congr 1
    apply propext
    omega

/-- The order of the labels agrees with the order of the supports. -/
structure Chain (U : Finset α) (r : ℕ) (x : Finset α → ℕ) (C : Finset (Face α)) : Prop where
  full : Full U C
  strict : ∀ Z ∈ C, ∀ W ∈ C, (supp Z).card < (supp W).card →
    (label r x Z).1 < (label r x W).1
  sign : ∀ Z ∈ C, (label r x Z).2 = decide ((supp Z).card % 2 = 1)

theorem chain_iff : Chain U r x C ↔ C ∈ good U (label r x) := by
  rw [mem_good]
  have hc (c : Full U C) (s : ∀ Z ∈ C, ∀ W ∈ C, (supp Z).card < (supp W).card →
      (label r x Z).1 < (label r x W).1) (Z : Face α) (hz : Z ∈ C) :
      decide ((C.filter (fun W => (label r x W).1 < (label r x Z).1)).card % 2 = 0) =
      decide ((supp Z).card % 2 = 1) := by
    let R := fun W : Face α => (supp W).card
    have hi : (C.filter (fun W => (label r x W).1 < (label r x Z).1)).image R =
        Icc 1 ((supp Z).card-1) := by
      ext n
      constructor
      · intro hn
        obtain ⟨W,hw,rfl⟩ := mem_image.mp hn
        obtain ⟨hw,hm⟩ := mem_filter.mp hw
        have hs : R W < (supp Z).card := by
          by_contra! he
          exact not_le_of_gt hm (mag_mono r x (c.monotone hz hw he))
        exact mem_Icc.mpr ⟨card_pos.mpr (c.1 W hw).2.1, by omega⟩
      · intro hn
        obtain ⟨hp,hl⟩ := mem_Icc.mp hn
        obtain ⟨W,hw,e⟩ := c.at_rank hp (hl.trans
          ((Nat.sub_le _ _).trans (card_le_card (c.1 Z hz).2.2)))
        exact mem_image.mpr ⟨W,mem_filter.mpr ⟨hw,s W hw Z hz (by omega)⟩,e⟩
    rw [← card_image_of_injOn (f := R) (c.injective.mono
      (Finset.filter_subset _ C)), hi, Nat.card_Icc]
    have hp := card_pos.mpr (c.1 Z hz).2.1
    congr 1
    apply propext
    omega
  constructor
  · intro h
    refine ⟨h.full,?_,fun Z hz => (h.sign Z hz).trans (hc h.full h.strict Z hz).symm⟩
    intro Z hz W hw e
    rcases lt_trichotomy (supp Z).card (supp W).card with hlt|heq|hgt
    · exact False.elim ((h.strict Z hz W hw hlt).ne e)
    · exact h.full.injective hz hw heq
    · exact False.elim ((h.strict W hw Z hz hgt).ne e.symm)
  · rintro ⟨c,i,g⟩
    have s (Z) (hz : Z ∈ C) (W) (hw : W ∈ C)
        (e : (supp Z).card < (supp W).card) :
        (label r x Z).1 < (label r x W).1 := by
      refine lt_of_le_of_ne (mag_mono r x (c.monotone hz hw e.le)) ?_
      intro he
      have : Z = W := i hz hw he
      exact e.ne (congrArg (fun z => (supp z).card) this)
    exact ⟨c,s,fun Z hz => (g Z hz).trans (hc c s Z hz)⟩

end
end OddCrown


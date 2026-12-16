import KLabel

/-! The shape of the last four increments in an alternating chain. -/

open Finset Fan
namespace OddCrown
noncomputable section
variable {α : Type*} [LinearOrder α] {U A B I J : Finset α} {r : ℕ}
    {x h : Finset α → ℕ} {Z W : Face α} {C : Finset (Face α)}

theorem rank_eq (v : Valid U Z) : (supp Z).card = Z.1.card + Z.2.card :=
  card_union_of_disjoint v.1

theorem Chain.high (_c : Chain U r x C) (_hz : Z ∈ C) (hn : 2*r < (supp Z).card) :
    ¬ Small r Z := fun s => (not_le_of_gt hn) s.upper

theorem Chain.odd (c : Chain U r x C) (hz : Z ∈ C) (hl : ¬ Small r Z)
    (hs : (supp Z).card % 2 = 1) :
    peak r x Z.2 < peak r x Z.1 ∧ (label r x Z).1 = 2*r+peak r x Z.1 := by
  have e := c.sign Z hz
  simp only [label, ite_eq_right hl, hs, decide_true, decide_eq_true_eq] at e
  exact ⟨e,by simp only [label, ite_eq_right hl, max_eq_left e.le]⟩

theorem Chain.even (c : Chain U r x C) (hz : Z ∈ C) (hl : ¬ Small r Z)
    (hs : (supp Z).card % 2 = 0) :
    peak r x Z.1 ≤ peak r x Z.2 ∧ (label r x Z).1 = 2*r+peak r x Z.2 := by
  have e := c.sign Z hz
  simp [label, hl, hs] at e
  exact ⟨e,by simp only [label, ite_eq_right hl, max_eq_right e]⟩

omit [LinearOrder α] in
theorem card_two {A : Finset ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (hlt : a < b) : 2 ≤ A.card := one_lt_card.mpr ⟨a,ha,b,hb,hlt.ne⟩

omit [LinearOrder α] in
theorem card_three {A : Finset ℕ} {a b c : ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (hc : c ∈ A) (hl : a < b) (hr : b < c) : 3 ≤ A.card := by
  have he : ({a,b,c} : Finset ℕ) ⊆ A := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  simpa [hl.ne,hr.ne,(hl.trans hr).ne] using card_le_card he

theorem Chain.small_base (c : Chain U r x C) (H : Coloring U r x h)
    (hz : Z ∈ C) (he : (supp Z).card = 2*r) : Small r Z := by
  by_contra hbig
  have hu := H.size
  obtain ⟨P,hP,eP⟩ := c.full.at_rank (n := 2*r+1) (by omega) (by omega)
  obtain ⟨Q,hQ,eQ⟩ := c.full.at_rank (n := 2*r+2) (by omega) (by omega)
  obtain ⟨R,hR,eR⟩ := c.full.at_rank (n := 2*r+3) (by omega) (by omega)
  obtain ⟨S,hS,eS⟩ := c.full.at_rank (n := 2*r+4) (by omega) (by omega)
  have h₀ := c.strict Z hz P hP (by omega)
  have h₁ := c.strict P hP Q hQ (by omega)
  have h₂ := c.strict Q hQ R hR (by omega)
  have h₃ := c.strict R hR S hS (by omega)
  have he₀ := (c.even hz hbig (by omega)).2
  have he₁ := (c.odd hP (c.high hP (by omega)) (by omega)).2
  have he₂ := (c.even hQ (c.high hQ (by omega)) (by omega)).2
  have he₃ := (c.odd hR (c.high hR (by omega)) (by omega)).2
  have he₄ := (c.even hS (c.high hS (by omega)) (by omega)).2
  have hlt := large_lt x hbig
  have ys : 3 ≤ (palette r x S.2).card :=
    card_three (palette_mono r x (c.full.monotone hz hS (by omega)).2
        (peak_member (u := peak r x Z.2) rfl (by omega)))
      (palette_mono r x (c.full.monotone hQ hS (by omega)).2
        (peak_member (u := peak r x Q.2) rfl (by omega)))
      (peak_member (u := peak r x S.2) rfl (by omega)) (by omega) (by omega)
  have xs : 2 ≤ (palette r x S.1).card :=
    card_two (palette_mono r x (c.full.monotone hP hS (by omega)).1
        (peak_member (u := peak r x P.1) rfl (by omega)))
      (palette_mono r x (c.full.monotone hR hS (by omega)).1
        (peak_member (u := peak r x R.1) rfl (by omega))) (by omega)
  have vs := c.full.1 S hS
  have hc := (H.cap (subset_union_left.trans vs.2.2) (subset_union_right.trans vs.2.2)
    vs.1 xs (by omega)).2
  omega

theorem Chain.step_left (c : Chain U r x C) (hz : Z ∈ C) (hw : W ∈ C)
    (hd : (supp Z).card + 1 = (supp W).card) (hl : 2*r < (supp W).card)
    (hs : (supp W).card % 2 = 1) :
    Z.2 = W.2 ∧ (∃ i ∉ Z.1, insert i Z.1 = W.1) := by
  have e := c.full.monotone hz hw (by omega)
  have hh := (c.odd hw (c.high hw hl) hs).1
  have hd₁ : Z.1 ≠ W.1 := by
    intro he
    rw [← he] at hh
    by_cases h₀ : Small r Z
    · exact (not_lt_of_ge (Nat.zero_le _)) ((peak_zero x h₀.1) ▸ hh : peak r x W.2 < 0)
    have hh' := (c.odd hw (c.high hw hl) hs).2
    have hc := c.strict Z hz W hw (by omega)
    rw [hh',← he] at hc
    simp only [label, ite_eq_right h₀] at hc
    omega
  have d₁ : Z.1.card < W.1.card :=
    lt_of_not_ge (fun h => hd₁ (eq_of_subset_of_card_le e.1 h))
  have d₂ := card_le_card e.2
  rw [rank_eq (c.full.1 Z hz),rank_eq (c.full.1 W hw)] at hd
  exact ⟨eq_of_subset_of_card_le e.2 (by omega),exists_eq_insert_iff.mpr ⟨e.1,by omega⟩⟩

theorem Chain.step_right (c : Chain U r x C) (hz : Z ∈ C) (hw : W ∈ C)
    (hd : (supp Z).card + 1 = (supp W).card) (hl : 2*r < (supp W).card)
    (hs : (supp W).card % 2 = 0) :
    Z.1 = W.1 ∧ (∃ j ∉ Z.2, insert j Z.2 = W.2) := by
  have e := c.full.monotone hz hw (by omega)
  have hh := (c.even hw (c.high hw hl) hs).2
  have hd₂ : Z.2 ≠ W.2 := by
    intro he
    rw [←he] at hh
    by_cases h₀ : Small r Z
    · have := large_lt x (c.high hw hl)
      rw [peak_zero x h₀.2] at hh
      omega
    have hc := c.strict Z hz W hw (by omega)
    rw [hh] at hc
    simp only [label, ite_eq_right h₀] at hc
    omega
  have d₂ : Z.2.card < W.2.card :=
    lt_of_not_ge (fun h => hd₂ (eq_of_subset_of_card_le e.2 h))
  have d₁ := card_le_card e.1
  rw [rank_eq (c.full.1 Z hz),rank_eq (c.full.1 W hw)] at hd
  exact ⟨eq_of_subset_of_card_le e.1 (by omega),exists_eq_insert_iff.mpr ⟨e.2,by omega⟩⟩

/-- Append one new top rank to a chain. -/
theorem Chain.append (c : Chain (supp Z) r x C) (hz : Z ∈ C)
    (hd : Disjoint W.1 W.2) (he : sub Z W)
    (hc : (supp Z).card + 1 = (supp W).card)
    (hl : (label r x Z).1 < (label r x W).1)
    (hs : (label r x W).2 = decide ((supp W).card % 2 = 1)) :
    Chain (supp W) r x (insert W C) := by
  have hle (X) (hx : X ∈ C) := card_le_card (c.full.1 X hx).2.2
  have hv (X) (hx : X ∈ C) : sub X Z := c.full.monotone hx hz (hle _ hx)
  have hw : W ∉ C := fun hw => (not_le_of_gt (by omega : (supp Z).card < (supp W).card))
    (hle W hw)
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro X hx
      rcases mem_insert.mp hx with rfl|hx
      · exact ⟨hd,card_pos.mp (by omega),Subset.rfl⟩
      · obtain ⟨hdx,hnx,hsx⟩ := c.full.1 X hx
        exact ⟨hdx,hnx,hsx.trans he.support⟩
    · intro X hX Y hY
      rcases mem_insert.mp hX with rfl|hx <;> rcases mem_insert.mp hY with rfl|hy
      · exact .inl ⟨Subset.rfl,Subset.rfl⟩
      · exact .inr ((hv Y hy).transitive he)
      · exact .inl ((hv X hx).transitive he)
      · exact c.full.2.1 X hx Y hy
    · rw [card_insert_of_notMem hw,c.full.2.2,hc]
  · intro X hX Y hY hlt
    rcases mem_insert.mp hX with rfl|hx <;> rcases mem_insert.mp hY with rfl|hy
    · exact False.elim (lt_irrefl _ hlt)
    · have := hle Y hy; omega
    · exact lt_of_le_of_lt (mag_mono r x (hv _ hx)) hl
    · exact c.strict X hx Y hy hlt
  · intro X hx
    rcases mem_insert.mp hx with rfl|hx
    · exact hs
    · exact c.sign X hx

end
end OddCrown


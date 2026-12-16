import KLabel

/-! The small-label prefix in a positive alternating maximal chain. -/

open Finset Fan
namespace OddCrown
noncomputable section

variable {α : Type*} [LinearOrder α] {U I J : Finset α} {r : ℕ}
    {x : Finset α → ℕ} {Z W : Face α} {C : Finset (Face α)} {a b : α}

private def digit (s : Bool) (n : ℕ) : Bool := if n % 2 = 1 then s else !s

private theorem digit_step (s : Bool) (n : ℕ) : digit s (n+1) = digit (!s) n := by
  unfold digit
  split_ifs <;> first | omega | rfl | simp

private theorem alt_iff (U I : Finset α) (s : Bool) :
    alt U I s = 1 ↔
      ∀ a ∈ U, decide (a ∈ I) = digit s (U.filter (· ≤ a)).card := by
  induction U using Finset.induction_on_min generalizing s with
  | empty => simp [alt, signs]
  | insert a U ha ih =>
    have hna : a ∉ U := fun h => (ha a h).false
    have h1 : ((insert a U).filter (· ≤ a)).card = 1 := by
      have he : U.filter (· ≤ a) = ∅ :=
        filter_eq_empty_iff.mpr fun i h => (ha i h).not_ge
      simp [filter_insert, he]
    have h2 (b) (hb : b ∈ U) :
        ((insert a U).filter (· ≤ b)).card = (U.filter (· ≤ b)).card + 1 := by
      rw [filter_insert, ite_eq_left (ha b hb).le, card_insert_of_notMem]
      exact fun h => hna (mem_filter.mp h).1
    rw [alt, sort_insert _ (fun b hb => (ha b hb).le) hna, List.map_cons,
      signs, forall_mem_insert, h1]
    change (if s = decide (a ∈ I) then alt U I (!s) else 0) = 1 ↔
      decide (a ∈ I) = s ∧ _
    by_cases e : s = decide (a ∈ I)
    · rw [ite_eq_left e, ih, and_iff_right e.symm]
      exact forall_congr' fun b => forall_congr' fun hb => by rw [h2 b hb, digit_step]
    · simp [e, Ne.symm e]

private theorem ground (U I : Finset α) : alt U I true = 1 ↔
    ∀ a ∈ U, decide (a ∈ I) = decide ((U.filter (· ≤ a)).card % 2 = 1) := by
  have e (n : ℕ) : digit true n = decide (n % 2 = 1) := by
    unfold digit
    split <;> simp_all
  simp only [alt_iff, e]

private def part (I J : Finset α) (a : α) : Face α :=
  (I.filter (· ≤ a), J.filter (· ≤ a))

/-- Starting at the least element, insert each element of I ∪ J on its own shore. -/
def segment (I J : Finset α) : Finset (Face α) := (I ∪ J).image (part I J)

private theorem part_supp (I J : Finset α) (a : α) :
    supp (part I J a) = (I ∪ J).filter (· ≤ a) := (filter_union _ _ _).symm

private theorem part_below (I J : Finset α) (a : α) : sub (part I J a) (I,J) :=
  ⟨filter_subset _ _, filter_subset _ _⟩

private theorem part_mono (I J : Finset α) (h : a ≤ b) :
    sub (part I J a) (part I J b) := by
  have aux (S : Finset α) : S.filter (· ≤ a) ⊆ S.filter (· ≤ b) := by
    intro t ht
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1, ((mem_filter.mp ht).2).trans h⟩
  exact ⟨aux _,aux _⟩

private theorem part_mem (ha : a ∈ I ∪ J) : a ∈ supp (part I J a) := by
  rw [part_supp]
  exact mem_filter.mpr ⟨ha,le_rfl⟩

private theorem part_max (ha : a ∈ I ∪ J) :
    (supp (part I J a)).max' ⟨a,part_mem ha⟩ = a := by
  apply (max'_eq_iff _ _ _).mpr
  refine ⟨part_mem ha, ?_⟩
  intro b hb
  rw [part_supp] at hb
  exact (mem_filter.mp hb).2

theorem segment_top (hi : 1 ≤ I.card) (J : Finset α) : (I,J) ∈ segment I J := by
  have hu : (I ∪ J).Nonempty := (card_pos.mp hi).mono subset_union_left
  refine mem_image.mpr ⟨_,max'_mem _ hu, ?_⟩
  have h1 (a) (ha : a ∈ I) := le_max' (I ∪ J) a (mem_union.mpr (.inl ha))
  have h2 (a) (ha : a ∈ J) := le_max' (I ∪ J) a (mem_union.mpr (.inr ha))
  exact Prod.ext (filter_eq_self.mpr h1) (filter_eq_self.mpr h2)

private theorem part_sign (ha : a ∈ I ∪ J) :
    rankSign (part I J a) = decide (a ∈ I) := by
  have hne : (supp (part I J a)).Nonempty := ⟨a,part_mem ha⟩
  rw [rankSign, dite_eq_left hne]
  have hm : (supp (part I J a)).max' hne = a := part_max ha
  rw [hm]
  simp [part]

private theorem segment_card (I J : Finset α) : (segment I J).card = (I ∪ J).card := by
  apply card_image_of_injOn
  intro a ha b hb e
  have hh : a ∈ supp (part I J b) := e ▸ part_mem (show a ∈ I ∪ J from ha)
  have hk : b ∈ supp (part I J a) := e.symm ▸ part_mem (show b ∈ I ∪ J from hb)
  rw [part_supp] at hh hk
  exact le_antisymm (mem_filter.mp hh).2 (mem_filter.mp hk).2

private theorem part_small (hi : I.card = r) (hj : J.card = r) (a : α) :
    Small r (part I J a) :=
  Small.down (show Small r (I,J) from ⟨hi.le,hj.le⟩) (part_below I J a)

/-- Every alternating ground prefix gives a positive small-label chain. -/
theorem segment_chain (r : ℕ) (x : Finset α → ℕ) (hi : I.card = r)
    (hj : J.card = r) (hd : Disjoint I J) (ha : alt (I ∪ J) I true = 1) :
    Chain (I ∪ J) r x (segment I J) := by
  refine ⟨⟨?_,?_, segment_card I J⟩,?_,?_⟩
  · intro Z hz
    obtain ⟨a,he,rfl⟩ := mem_image.mp hz
    exact ⟨hd.mono (filter_subset _ _) (filter_subset _ _), ⟨a, part_mem he⟩,
      (part_below I J a).support⟩
  · intro Z hz W hw
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    obtain ⟨b,_,rfl⟩ := mem_image.mp hw
    exact (le_total a b).imp (part_mono I J) (part_mono I J)
  · intro Z hz W hw hlt
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    obtain ⟨b,_,rfl⟩ := mem_image.mp hw
    simpa only [label, ite_eq_left (part_small hi hj a), ite_eq_left (part_small hi hj b)]
      using hlt
  · intro Z hz
    obtain ⟨a,he,rfl⟩ := mem_image.mp hz
    simp only [label, ite_eq_left (part_small hi hj a), part_sign he, part_supp]
    exact (ground _ _).mp ha a he

private theorem rankSign_congr (v : Valid U Z) (w : Valid U W) (hs : sub Z W)
    (hm : (supp Z).max' v.2.1 = (supp W).max' w.2.1) : rankSign Z = rankSign W := by
  rw [rankSign, rankSign, dite_eq_left v.2.1, dite_eq_left w.2.1, ← hm, decide_eq_decide]
  refine ⟨fun h => hs.1 h, ?_⟩
  intro h
  exact (mem_union.mp (max'_mem (supp Z) v.2.1)).resolve_right
    (fun h' => disjoint_left.mp w.1 h (hs.2 h'))

private theorem Chain.max_step (c : Chain U r x C) (hz : Z ∈ C) (hw : W ∈ C)
    (sw : Small r W) (e : (supp W).card = (supp Z).card + 1) :
    (supp Z).max' (c.full.1 Z hz).2.1 < (supp W).max' (c.full.1 W hw).2.1 := by
  have hs := c.full.monotone hz hw (by omega)
  have vz := c.full.1 Z hz
  have vw := c.full.1 W hw
  apply lt_of_le_of_ne (max'_subset vz.2.1 hs.support)
  intro hm
  have eq := rankSign_congr vz vw hs hm
  have sz := c.sign Z hz
  have st := c.sign W hw
  simp only [label, ite_eq_left sw, ite_eq_left (sw.down hs)] at sz st
  rw [sz, st, decide_eq_decide] at eq
  omega

private theorem Chain.small_prefix (c : Chain U r x C)
    (hi : I.card = r) (hj : J.card = r) (hc : (I,J) ∈ C)
    (hz : Z ∈ C) (hle : (supp Z).card ≤ 2*r) :
    Z = part I J ((supp Z).max' (c.full.1 Z hz).2.1) := by
  have hd : Disjoint I J := (c.full.1 _ hc).1
  have ht : (supp (I,J)).card = 2*r := by
    change (I ∪ J).card = 2*r
    rw [card_union_of_disjoint hd, hi, hj, two_mul]
  let Q (n : ℕ) := ∀ V ∈ C, (supp V).card = n → ∀ a ∈ I ∪ J,
    ∀ b ∈ supp V, a ≤ b → a ∈ supp V
  have hh : Q (supp Z).card := by
    refine Nat.decreasingInduction' (motive := Q) ?_ hle ?_
    · intro k hk _ ih V hv ev a ha b hb hab
      have hle' := card_le_card (c.full.1 _ hc).2.2
      obtain ⟨Y,hy,ey⟩ := c.full.at_rank (n := k+1) (by omega) (by omega)
      have hsub := c.full.monotone hv hy (by omega)
      have hs : Small r Y := Small.down (show Small r (I,J) from ⟨hi.le,hj.le⟩)
        (c.full.monotone hy hc (by omega))
      have vv := (c.full.1 _ hv).2.1
      have vy := (c.full.1 _ hy).2.1
      have hlt := c.max_step hv hy hs (by omega)
      have hlt' : (supp Y).max' vy ∉ supp V := fun h =>
        not_lt_of_ge (le_max' _ _ h) hlt
      have hsub' : supp V ⊆ (supp Y).erase ((supp Y).max' vy) :=
        subset_erase.mpr ⟨hsub.support,hlt'⟩
      have he := eq_of_subset_of_card_le hsub' (by
        rw [card_erase_of_mem (max'_mem _ vy), ey, ev]; omega)
      rw [he]
      exact mem_erase.mpr ⟨(lt_of_le_of_lt (hab.trans (le_max' _ _ hb)) hlt).ne,
        ih _ hy ey a ha b (hsub.support hb) hab⟩
    · intro V hv ev a ha _ _ _
      have e : V = (I,J) := c.full.injective hv hc (ev.trans ht.symm)
      rw [e]
      exact ha
  have vs := (c.full.1 _ hz).2.1
  let m := (supp Z).max' vs
  have hu := c.full.monotone hz hc (by omega)
  have hs : sub Z (part I J m) :=
    ⟨fun t h => mem_filter.mpr ⟨hu.1 h, le_max' (supp Z) t (mem_union.mpr (.inl h))⟩,
     fun t h => mem_filter.mpr ⟨hu.2 h, le_max' (supp Z) t (mem_union.mpr (.inr h))⟩⟩
  refine hs.eq_of_card_ge (hd.mono (filter_subset _ _) (filter_subset _ _)) (card_le_card ?_)
  rw [part_supp]
  intro a ha
  exact hh Z hz rfl a (mem_filter.mp ha).1 _ (max'_mem _ vs) (mem_filter.mp ha).2

/-- The prefix at a balanced small face is determined, including its orientation. -/
theorem Chain.segment_eq (c : Chain U r x C) (hi : I.card = r)
    (hj : J.card = r) (hc : (I,J) ∈ C) :
    alt (I ∪ J) I true = 1 ∧ C.filter (fun Z => (supp Z).card ≤ 2*r) = segment I J := by
  let D := C.filter (fun Z => (supp Z).card ≤ 2*r)
  have hd : Disjoint I J := (c.full.1 _ hc).1
  have ht : (supp (I,J)).card = 2*r := by
    change (I ∪ J).card = 2*r
    rw [card_union_of_disjoint hd, hi, hj, two_mul]
  have e : D = segment I J := by
    apply eq_of_subset_of_card_le
    · intro Z hz
      obtain ⟨hz,hle⟩ := mem_filter.mp hz
      exact mem_image.mpr ⟨_,(c.full.monotone hz hc (hle.trans ht.ge)).support
        (max'_mem _ (c.full.1 _ hz).2.1), (c.small_prefix hi hj hc hz hle).symm⟩
    · have hx : Icc 1 (2*r) ⊆ D.image (fun Z => (supp Z).card) := by
        intro n hn
        obtain ⟨hp,hle⟩ := mem_Icc.mp hn
        have hu := card_le_card (c.full.1 _ hc).2.2
        obtain ⟨Z,hz,he⟩ := c.full.at_rank hp (hle.trans (ht.ge.trans hu))
        exact mem_image.mpr ⟨Z,mem_filter.mpr ⟨hz,he.le.trans hle⟩,he⟩
      have hle := (card_le_card hx).trans card_image_le
      rw [Nat.card_Icc] at hle
      rw [segment_card, card_union_of_disjoint hd, hi, hj]
      omega
  refine ⟨(ground _ _).mpr ?_,e⟩
  intro a ha
  have he : part I J a ∈ D := e.symm ▸ mem_image_of_mem (part I J) ha
  have hv := c.sign _ (mem_filter.mp he).1
  simpa only [label, ite_eq_left (part_small hi hj a), part_sign ha, part_supp] using hv

#print axioms segment_top
#print axioms segment_chain
#print axioms Chain.segment_eq

end
end OddCrown


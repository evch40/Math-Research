import ShoreSum
open Finset Fan
namespace Shore
variable {α : Type*} [LinearOrder α]

private theorem head_sign {a : α} {U : Finset α} (P : Finset α) (s : Bool)
    (ha : ∀ x ∈ U, a < x) :
    alt (insert a U) P s =
      if s = decide (a ∈ P) then alt U P (!s) else 0 := by
  have hn : a ∉ U := fun hn => lt_irrefl a (ha a hn)
  simp only [alt, sort_insert (· ≤ ·) (fun x hx => (ha x hx).le) hn,
    List.map_cons, signs]


theorem alt_eq_zero_or_one (U P : Finset α) (s : Bool) :
    alt U P s = 0 ∨ alt U P s = 1 :=
  (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) _

private theorem alt_formula (U P : Finset α) (s : Bool) :
    alt U P s = 1 ↔ ∀ i ∈ U, i ∈ P ↔
      s = decide ((U.filter (· < i)).card % 2 = 0) := by
  induction U using induction_on_min generalizing s with
  | empty => simp [alt,signs]
  | insert a U ha ih =>
    have hn : a ∉ U := fun ht => lt_irrefl _ (ha a ht)
    have h0 : ((insert a U).filter (· < a)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,ht⟩ := mem_filter.mp hx
      rcases mem_insert.mp hx with rfl | hx
      · exact lt_irrefl _ ht
      · exact lt_asymm (ha x hx) ht
    have h1 (i : α) (hi : i ∈ U) : ((insert a U).filter (· < i)).card =
        (U.filter (· < i)).card + 1 := by
      rw [filter_insert, ite_eq_left (ha i hi), card_insert_of_notMem]
      exact fun hx => hn (mem_filter.mp hx).1
    have h2 (i : α) (hi : i ∈ U) :
        (s = decide (((insert a U).filter (· < i)).card % 2 = 0)) ↔
        (!s) = decide ((U.filter (· < i)).card % 2 = 0) := by
      rw [h1 i hi]
      cases s <;> simp <;> omega
    rw [head_sign P s ha, forall_mem_insert, h0]
    simp only [card_empty, Nat.zero_mod, decide_true]
    split
    · rename_i hs
      rw [ih, and_iff_right (show a ∈ P ↔ s = true by rw [hs]; simp)]
      exact forall_congr' fun i => forall_congr' fun hi => iff_congr Iff.rfl (h2 i hi).symm
    · rename_i hs
      have hx : ¬ (a ∈ P ↔ s = true) := by
        intro hx
        exact hs (by cases s <;> simp_all)
      simp [hx]

theorem alt_eq_one_iff (U P : Finset α) :
    alt U P true = 1 ↔ ∀ i ∈ U, i ∈ P ↔ (U.filter (· < i)).card % 2 = 0 := by
  rw [alt_formula]; simp

private theorem alt_swap {I J : Finset α} (hd : Disjoint I J) :
    alt (J ∪ I) J true = alt (I ∪ J) I false := by
  rw [union_comm J I]
  suffices ∀ (U : Finset α) (s : Bool), U ⊆ I ∪ J → alt U J s = alt U I (!s) from
    this _ true (Subset.refl _)
  intro U s
  induction U using induction_on_min generalizing s with
  | empty => simp [alt, signs]
  | insert a U ha ih =>
    intro hs
    obtain ⟨hi,hU⟩ := insert_subset_iff.mp hs
    have he : decide (a ∈ J) = !decide (a ∈ I) := by
      rcases mem_union.mp hi with hi | hi
      · simp [hi,disjoint_left.mp hd hi]
      · simp [hi,disjoint_right.mp hd hi]
    rw [head_sign J s ha, head_sign I (!s) ha, he, ih _ hU]
    cases s <;> simp

/-- Interchange the disjoint shores of prescribed equal size. -/
theorem swap_shores (U : Finset α) (d : ℕ) (f : Finset α → Finset α → ZMod 2) :
    (∑ I ∈ U.powersetCard d, ∑ J ∈ (U \ I).powersetCard d, f I J) =
    (∑ I ∈ U.powersetCard d, ∑ J ∈ (U \ I).powersetCard d, f J I) := by
  have he (I : Finset α) :
      (U \ I).powersetCard d = (U.powersetCard d).filter (Disjoint I) := by
    ext J
    simp only [mem_filter,mem_powersetCard,subset_sdiff,disjoint_comm (a := I)]
    tauto
  simp_rw [he, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun I _ => sum_congr rfl fun J _ => by simp only [disjoint_comm (a := J)]

/-- Sum over all pairs of disjoint shores of the same size. -/
theorem g_global (U : Finset α) (d : ℕ) (A : Finset α → Finset α)
    (h : Finset α → α → α → ZMod 2) (hn : U.card = 2*d + 4) :
    (∑ I ∈ U.powersetCard d, ∑ J ∈ (U \ I).powersetCard d,
      alt (I ∪ J) I true * (g (A I) (h I) (U \ (I ∪ J)) +
        g (A J) (h J) (U \ (I ∪ J)))) = 0 := by
  simp_rw [mul_add, sum_add_distrib]
  rw [swap_shores U d (fun I J => alt (I ∪ J) I true * g (A J) (h J) (U \ (I ∪ J))),
    ← sum_add_distrib]
  refine sum_eq_zero fun I hI => ?_
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hI
  rw [← sum_add_distrib]
  refine Eq.trans ?_ (g_total U I (A I) (h I) hs (by rw [hc,hn]))
  refine sum_congr (by rw [hc]) fun J hJ => ?_
  have hd : Disjoint I J := disjoint_left.mpr fun _ hy hk =>
    (mem_sdiff.mp ((mem_powersetCard.mp hJ).1 hk)).2 hy
  rw [alt_swap hd, union_comm J I, add_mul]

#print axioms alt_eq_one_iff
#print axioms g_global

end Shore


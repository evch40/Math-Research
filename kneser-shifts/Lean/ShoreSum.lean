import FanBase
import Shore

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

private def del (U P : Finset α) (s : Bool) : ZMod 2 :=
  ∑ j ∈ U, if j ∈ P then 0 else alt (U.erase j) P s

private theorem del_step {a : α} {U : Finset α} (P : Finset α) (s : Bool)
    (ha : ∀ x ∈ U, a < x) :
    del (insert a U) P s =
    (if a ∈ P then 0 else alt U P s) +
    (if s = decide (a ∈ P) then del U P (!s) else 0) := by
  have hn : a ∉ U := fun hn => lt_irrefl a (ha a hn)
  rw [del, sum_insert hn, erase_insert hn]
  congr 1
  split
  · rename_i hs
    refine sum_congr rfl fun j hj => ?_
    rw [erase_insert_of_ne (ha j hj).ne, head_sign P s
      (fun x hx => ha x (mem_erase.mp hx).2), ite_eq_left hs]
  · rename_i hs
    refine sum_eq_zero fun j hj => ?_
    rw [erase_insert_of_ne (ha j hj).ne, head_sign P s
      (fun x hx => ha x (mem_erase.mp hx).2), ite_eq_right hs, ite_self]

private theorem del_formula (U P : Finset α) (s : Bool) :
    del U P s = if U.card % 2 = 1 then alt U P false
      else if s then alt U P true + alt U P false else 0 := by
  induction U using induction_on_min generalizing s with
  | empty => simp [del, alt, signs, CharTwo.add_self_eq_zero]
  | insert a U ha ih =>
    have hn : a ∉ U := fun hn => lt_irrefl a (ha a hn)
    rw [del_step P s ha, ih, card_insert_of_notMem hn, head_sign P false ha, head_sign P true ha]
    have ee : ((U.card + 1) % 2 = 1) ↔ U.card % 2 ≠ 1 := by omega
    cases s <;> by_cases h : a ∈ P <;> by_cases hc : U.card % 2 = 1 <;>
      simp [h, ee, hc, add_comm, CharTwo.add_self_eq_zero]
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- Each unordered alternation occurs an even number of times after deleting one negative sign. -/
theorem del_cancel {I K : Finset α} (hd : Disjoint I K) (hk : K.card = I.card + 1) :
    (∑ j ∈ K, (alt (I ∪ K.erase j) I true + alt (I ∪ K.erase j) I false)) = 0 := by
  have hcard : (I ∪ K).card % 2 = 1 := by
    rw [card_union_of_disjoint hd]
    omega
  have hd' (s : Bool) :
      (∑ j ∈ K, alt (I ∪ K.erase j) I s) = del (I ∪ K) I s := by
    unfold del
    rw [sum_union hd, sum_eq_zero (s := I) (fun j hj => ite_eq_left hj), zero_add]
    refine sum_congr rfl fun j hj => ?_
    have he := disjoint_left.mp hd
    have hn : j ∉ I := fun h => he h hj
    rw [ite_eq_right hn, show (I ∪ K).erase j = I ∪ K.erase j by
      ext y; simp only [mem_erase, mem_union]
      by_cases h : y = j
      · subst y; simp [hn]
      · simp [h]]
  rw [sum_add_distrib, hd' true, hd' false, del_formula, del_formula _ _ false]
  simp only [hcard, ite_true, CharTwo.add_self_eq_zero]

private def cone (A : Finset α) (h : α → α → ZMod 2) (q : α) (S : Finset α) : ZMod 2 :=
  if q ∈ S then 0 else g A h (insert q S)

private theorem cone_sum (A : Finset α) (h : α → α → ZMod 2) (q : α)
    (T : Finset α) (ht : T.card = 4) :
    g A h T = ∑ x ∈ T, cone A h q (T.erase x) := by
  by_cases hq : q ∈ T
  · rw [sum_eq_single_of_mem q hq]
    · simp [cone, insert_erase hq]
    · intro x _ hx
      simp [cone, hx.symm, hq]
  · have h5 := g_cycle A h (insert q T) (by rw [card_insert_of_notMem hq, ht])
    rw [sum_insert hq, erase_insert hq] at h5
    have h1 : (∑ x ∈ T, g A h ((insert q T).erase x)) =
        ∑ x ∈ T, cone A h q (T.erase x) := by
      refine sum_congr rfl fun x hx => ?_
      have hn : q ≠ x := fun e => hq (e ▸ hx)
      rw [erase_insert_of_ne hn, cone, ite_eq_right (fun hk => hq (mem_erase.mp hk).2)]
    rw [h1] at h5
    exact add_right_cancel (h5.trans (CharTwo.add_self_eq_zero _).symm)

/-- Count containments J ⊂ K of consecutive sizes in either order. -/
private theorem incidence (V : Finset α) (k : ℕ) (f : Finset α → α → ZMod 2) :
    (∑ J ∈ V.powersetCard k, ∑ x ∈ V \ J, f J x) =
    (∑ K ∈ V.powersetCard (k+1), ∑ x ∈ K, f (K.erase x) x) := by
  rw [sum_sigma' (σ := fun _ => α), sum_sigma' (σ := fun _ => α)]
  refine sum_bij' (fun z _ => ⟨insert z.2 z.1, z.2⟩)
    (fun z _ => ⟨z.1.erase z.2, z.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨J,x⟩ hx
    obtain ⟨hj,hx⟩ := mem_sigma.mp hx
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hj
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hx
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset hv hs, (card_insert_of_notMem hn).trans (by rw [hc])⟩, mem_insert_self ..⟩
  · rintro ⟨K,x⟩ hx
    obtain ⟨hk,hx⟩ := mem_sigma.mp hx
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hk
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr
      ⟨(erase_subset x K).trans hs, (card_erase_of_mem hx).trans (by rw [hc]; omega)⟩,
      mem_sdiff.mpr ⟨hs hx, notMem_erase _ _⟩⟩
  · rintro ⟨J,x⟩ hx
    have hn : x ∉ J := (mem_sdiff.mp (mem_sigma.mp hx).2).2
    simp [hn]
  · rintro ⟨K,x⟩ hx
    have hk : x ∈ K := (mem_sigma.mp hx).2
    simp [insert_erase hk]
  · rintro ⟨J,x⟩ hx
    have hn : x ∉ J := (mem_sdiff.mp (mem_sigma.mp hx).2).2
    simp [hn]

/-- Fixed-shore cancellation: the palette and weights may depend arbitrarily
on the fixed shore I, but not on the moving shore J. -/
theorem g_total (U I A : Finset α) (h : α → α → ZMod 2)
    (hi : I ⊆ U) (hn : U.card = 2 * I.card + 4) :
    (∑ J ∈ (U \ I).powersetCard I.card,
      (alt (I ∪ J) I true + alt (I ∪ J) I false) * g A h (U \ (I ∪ J))) = 0 := by
  let V := U \ I
  have hv : V.card = I.card + 4 := by rw [show V = U \ I from rfl, card_sdiff_of_subset hi]; omega
  obtain ⟨q, _⟩ := card_pos.mp (show 0 < V.card by omega)
  let b (J : Finset α) := alt (I ∪ J) I true + alt (I ∪ J) I false
  let f (J : Finset α) (x : α) := b J * cone A h q ((V \ J).erase x)
  calc
    _ = ∑ J ∈ V.powersetCard I.card, ∑ x ∈ V \ J, f J x := by
      refine sum_congr rfl fun J hJ => ?_
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hJ
      have he : U \ (I ∪ J) = V \ J := by
        ext x; simp only [V, mem_sdiff, mem_union]; tauto
      have h4 : (V \ J).card = 4 := by rw [card_sdiff_of_subset hs]; omega
      rw [he, cone_sum A h q _ h4, mul_sum]
    _ = 0 := by
      rw [incidence V I.card f]
      refine sum_eq_zero fun K hK => ?_
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hK
      have hd : Disjoint I K := disjoint_left.mpr fun _ hy hk =>
        (mem_sdiff.mp (hs hk)).2 hy
      calc
        _ = ∑ x ∈ K, b (K.erase x) * cone A h q (V \ K) := by
          refine sum_congr rfl fun x hx => ?_
          dsimp only [f]
          rw [← sdiff_insert, insert_erase hx]
        _ = 0 := by rw [← sum_mul, show (∑ x ∈ K, b (K.erase x)) = 0 from del_cancel hd hc, zero_mul]

#print axioms del_cancel
#print axioms g_total

end Shore


import KLabel

/-!
The two positive and two negative extension choices in a crown.
Repeated tail labels cancel in characteristic two. If the two
labels on each side are distinct, they exhaust their palettes.
-/
open Finset
namespace OddCrown
noncomputable section

private theorem ordered_pair {a c e f : ℕ} (ha : a ≤ c) (he : e ≤ f)
    (h : ({a,c} : Finset ℕ) = {e,f}) : a=e ∧ c=f := by
  have H := Finset.ext_iff.mp h
  have i := H a
  have j := H c
  have k := H e
  have l := H f
  simp only [mem_insert, mem_singleton, or_true, true_or, true_iff, iff_true, eq_self] at i j k l
  omega

private theorem sorted_cross (a c b d : ℕ) (ha : a ≤ c) (hb : b ≤ d) :
    Crown.cross {a,c} {b,d} = if a<b ∧ b<c ∧ c<d then 1 else 0 := by
  unfold Crown.cross
  congr 1
  apply propext
  constructor
  · rintro ⟨e,f,g,i,h₁,h₂,h₃,h₄,h₅⟩
    obtain ⟨rfl,rfl⟩ := ordered_pair ha (le_of_lt (lt_trans h₃ h₄)) h₁
    obtain ⟨rfl,rfl⟩ := ordered_pair hb (le_of_lt (lt_trans h₄ h₅)) h₂
    exact ⟨h₃,h₄,h₅⟩
  · exact fun h => ⟨a,b,c,d,rfl,rfl,h⟩

private def pulse (a b p q : ℕ) : ZMod 2 :=
  if a+1 < b+1 ∧ b+1 < p ∧ p < q then 1 else 0

private theorem sorted_pulse (a c b d p q : ℕ) (ha : a ≤ c) (hb : b ≤ d)
    (hl : a≠c → b≠d → p = max a c +1 ∧ q=max b d+1) :
    pulse a b p q + pulse a d p q + (pulse c b p q + pulse c d p q)
      = Crown.cross {a,c} {b,d} := by
  rw [sorted_cross a c b d ha hb]
  by_cases h₁ : a = c
  · subst c; rw [CharTwo.add_self_eq_zero, ite_eq_right (by omega)]
  by_cases h₂ : b = d
  · subst d; rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, ite_eq_right (by omega)]
  obtain ⟨rfl,rfl⟩ := hl h₁ h₂
  rw [max_eq_right ha, max_eq_right hb]
  unfold pulse
  simp only [Nat.succ_lt_succ_iff]
  rw [ite_eq_right (show ¬(a<d ∧ d<c ∧ c<d) by omega),
      ite_eq_right (show ¬(c<b ∧ b<c ∧ c<d) by omega),
      ite_eq_right (show ¬(c<d ∧ d<c ∧ c<d) by omega)]
  simp

private theorem pair_pulse (a c b d p q : ℕ)
    (hl : a≠c → b≠d → p = max a c +1 ∧ q=max b d+1) :
    pulse a b p q + pulse a d p q + (pulse c b p q + pulse c d p q)
      = Crown.cross {a,c} {b,d} := by
  rcases le_total a c with ha | ha <;> rcases le_total b d with hb | hb
  · exact sorted_pulse a c b d p q ha hb hl
  · rw [pair_comm b d, add_comm (pulse a b p q), add_comm (pulse c b p q)]
    apply sorted_pulse a c d b p q ha hb
    exact fun h₁ h₂ => by rw [max_comm d b]; exact hl h₁ (Ne.symm h₂)
  · rw [pair_comm a c, add_comm]
    apply sorted_pulse c a b d p q ha hb
    exact fun h₁ h₂ => by rw [max_comm c a]; exact hl (Ne.symm h₁) h₂
  · rw [pair_comm a c, pair_comm b d, add_comm, add_comm (pulse a b p q),
      add_comm (pulse c b p q)]
    apply sorted_pulse c a d b p q ha hb
    exact fun h₁ h₂ => by rw [max_comm c a, max_comm d b]; exact hl (Ne.symm h₁) (Ne.symm h₂)

private theorem peak_pair {α : Type*} {r a c : ℕ} {x : Finset α → ℕ} {U : Finset α}
    (ua : a+1 ∈ palette r x U) (uc : c+1 ∈ palette r x U)
    (ne : a≠c) (hc : (palette r x U).card=2) : peak r x U = max a c + 1 := by
  have ha := peak_major ua
  have hb := peak_major uc
  have hm := peak_member (x:=x) (r:=r) (A:=U) rfl (by omega)
  have he : ({a+1,c+1} : Finset ℕ) = palette r x U :=
    eq_of_subset_of_card_le (insert_subset ua (singleton_subset_iff.mpr uc))
      (by rw [card_pair (by omega), hc])
  rw [← he] at hm
  simp only [mem_insert,mem_singleton] at hm
  omega

private theorem ext_color {α : Type*} [LinearOrder α] {r : ℕ} {I S : Finset α}
    (x : Finset α → ℕ) (hi : I.card = r) (dis : Disjoint I S)
    {a : α} (ha : a ∈ S) : x (insert a I)+1 ∈ palette r x (I∪S) :=
  mem_image.mpr ⟨insert a I,mem_powersetCard.mpr
    ⟨insert_subset (mem_union.mpr (.inr ha)) subset_union_left,
        by rw [card_insert_of_notMem (disjoint_right.mp dis ha), hi]⟩,rfl⟩

theorem interlace {α : Type*} [LinearOrder α] {U I J S B : Finset α} {r : ℕ}
    {x h : Finset α → ℕ} (H : Coloring U r x h) (hi : I.card = r) (hj : J.card = r)
    (hs : S.card = 2) (hb : B.card = 2) (his : Disjoint I S) (hjb : Disjoint J B)
    (hL : I ∪ S ⊆ U) (hR : J ∪ B ⊆ U) (hd : Disjoint (I ∪ S) (J ∪ B)) :
    (∑ i ∈ S, ∑ j ∈ B, if x (insert i I)+1 < x (insert j J)+1 ∧
        x (insert j J)+1 < peak r x (I ∪ S) ∧ peak r x (I ∪ S) < peak r x (J ∪ B)
        then (1 : ZMod 2) else 0) =
    Crown.cross (S.image (fun i => x (insert i I))) (B.image (fun j => x (insert j J))) := by
  obtain ⟨a,c,hac,rfl⟩ := card_eq_two.mp hs
  obtain ⟨b,d,hbd,rfl⟩ := card_eq_two.mp hb
  simp only [sum_pair hac, sum_pair hbd, image_insert, image_singleton]
  apply pair_pulse
  intro hx hy
  have ua := ext_color x hi his (show a ∈ ({a,c} : Finset α) by simp)
  have uc := ext_color x hi his (show c ∈ ({a,c} : Finset α) by simp)
  have ub := ext_color x hj hjb (show b ∈ ({b,d} : Finset α) by simp)
  have ud := ext_color x hj hjb (show d ∈ ({b,d} : Finset α) by simp)
  obtain ⟨hl,hr⟩ := H.cap hL hR hd
    (one_lt_card.mpr ⟨_,ua,_,uc,by omega⟩) (one_lt_card.mpr ⟨_,ub,_,ud,by omega⟩)
  exact ⟨peak_pair ua uc hx hl, peak_pair ub ud hy hr⟩

end
end OddCrown
#print axioms OddCrown.interlace


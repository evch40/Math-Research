import FanParity

/-!
# Kneser coloring lower bound from the alternating chain lemma

Only the parity package is imported; no graph homomorphism
classification is used. Below k on each shore, use the support
size. Above it, take the largest color on either shore.
-/

open Finset Fan
namespace KneserShift
noncomputable section
variable {α : Type*} [LinearOrder α] {U : Finset α} {k q : ℕ}
  {c : Finset α → ℕ} {Z W : Face α}

private def high (k : ℕ) (c : Finset α → ℕ) (A : Finset α) : ℕ :=
  (A.powersetCard k).sup (fun S => c S + 1)

private def lab (k : ℕ) (c : Finset α → ℕ) (Z : Face α) : Label :=
  if high k c Z.1 = 0 ∧ high k c Z.2 = 0 then
    ((supp Z).card, if h : (supp Z).Nonempty then decide ((supp Z).max' h ∈ Z.1) else false)
  else (2*(k-1) + max (high k c Z.1) (high k c Z.2), decide (high k c Z.2 < high k c Z.1))

omit [LinearOrder α] in
private theorem high_le {A B : Finset α} (s : A ⊆ B) : high k c A ≤ high k c B :=
  sup_mono (powersetCard_mono s)

omit [LinearOrder α] in
private theorem high_realized {A : Finset α} (h : 0 < high k c A) :
    ∃ S ∈ A.powersetCard k, high k c A = c S+1 := by
  by_cases he : (A.powersetCard k).Nonempty
  · exact exists_mem_eq_sup _ he _
  rw [high, not_nonempty_iff_eq_empty.mp he] at h
  simp at h

private theorem high_zero (h : high k c Z.1 = 0 ∧ high k c Z.2 = 0) :
    (supp Z).card ≤ 2*(k-1) := by
  have low {A : Finset α} (e : high k c A = 0) : A.card < k := by
    by_contra! hn
    obtain ⟨S,hs⟩ := powersetCard_nonempty.mpr hn
    have hh : c S+1 ≤ high k c A := le_sup (f := fun S => c S + 1) hs
    omega
  have h₁ := low h.1
  have h₂ := low h.2
  have h₃ := card_union_le Z.1 Z.2
  unfold supp
  omega

private theorem label_ok
    (proper : ∀ A ∈ U.powersetCard k, ∀ B ∈ U.powersetCard k, Disjoint A B → c A ≠ c B) :
    Admissible U (lab k c) := by
  have unequal {X : Face α} (v : Valid U X)
      (ne : ¬ (high k c X.1 = 0 ∧ high k c X.2 = 0)) :
      high k c X.1 ≠ high k c X.2 := by
    intro he
    obtain ⟨A,ha,ea⟩ := high_realized (by omega : 0 < high k c X.1)
    obtain ⟨B,hb,eb⟩ := high_realized (by omega : 0 < high k c X.2)
    have d := proper A (powersetCard_mono (subset_union_left.trans v.2.2) ha)
      B (powersetCard_mono (subset_union_right.trans v.2.2) hb)
      (v.1.mono (mem_powersetCard.mp ha).1 (mem_powersetCard.mp hb).1)
    omega
  constructor
  · intro X v
    have hs : (high k c X.2 = 0 ∧ high k c X.1 = 0) ↔
        (high k c X.1 = 0 ∧ high k c X.2 = 0) := and_comm
    have vs : supp X.swap = supp X := union_comm _ _
    by_cases s : high k c X.1 = 0 ∧ high k c X.2 = 0
    · simp only [lab, ite_eq_left s, ite_eq_left (hs.mpr s), vs, dite_eq_left v.2.1,
        Prod.fst_swap, Prod.snd_swap]
      have hm := (supp X).max'_mem v.2.1
      have hf := disjoint_left.mp v.1
      rw [← decide_not]
      congr 2
      apply propext
      exact ⟨fun h h' => hf h' h, fun h => (mem_union.mp hm).resolve_left h⟩
    · have e := unequal v s
      simp only [lab, ite_eq_right s, ite_eq_right (mt hs.mp s), Prod.fst_swap, Prod.snd_swap,
        max_comm (high k c X.2) (high k c X.1), ← decide_not]
      congr 2
      apply propext
      omega
  · intro X Y _ vy e he
    have h₁ : high k c X.1 ≤ high k c Y.1 := high_le e.1
    have h₂ : high k c X.2 ≤ high k c Y.2 := high_le e.2
    by_cases sy : high k c Y.1 = 0 ∧ high k c Y.2 = 0
    · have sx : high k c X.1 = 0 ∧ high k c X.2 = 0 := by omega
      simp only [lab, ite_eq_left sy, ite_eq_left sx] at he
      rw [e.eq_of_card_ge vy.1 he.ge]
    by_cases sx : high k c X.1 = 0 ∧ high k c X.2 = 0
    · have := high_zero sx
      simp only [lab, ite_eq_left sx, ite_eq_right sy] at he
      omega
    have hd := unequal vy sy
    simp only [lab, ite_eq_right sx, ite_eq_right sy] at he ⊢
    congr 1
    apply propext
    omega

/-- The numerical lower bound underlying the four-color obstruction. -/
theorem color_bound (color : ∀ A, c A < q)
    (proper : ∀ A ∈ U.powersetCard k, ∀ B ∈ U.powersetCard k, Disjoint A B → c A ≠ c B) :
    U.card ≤ 2*(k-1)+q := by
  classical
  have odd := Fan.fan (label_ok proper)
  have nonempty : (good U (lab k c)).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero] at odd
    exact zero_ne_one odd
  obtain ⟨C,hc⟩ := nonempty
  obtain ⟨full,alt⟩ := mem_good.mp hc
  have subm : C.image (fun X => (lab k c X).1) ⊆ Icc 1 (2*(k-1)+q) := by
    intro i hi
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hi
    have hp := card_pos.mpr (full.1 X hX).2.1
    apply mem_Icc.mpr
    have ub (A : Finset α) : high k c A ≤ q :=
      Finset.sup_le fun S _ => Nat.succ_le_of_lt (color S)
    have h₁ := ub X.1
    have h₂ := ub X.2
    unfold lab
    split
    · rename_i h
      have := high_zero h
      simp only
      omega
    · simp only
      omega
  have hh := card_le_card subm
  rw [card_image_of_injOn alt.1, full.2.2, Nat.card_Icc] at hh
  omega

private def index (ab : Bool × Bool) : ℕ :=
  (if ab.1 then 2 else 0) + (if ab.2 then 1 else 0)

theorem no_four_colors {α : Type*} [LinearOrder α] {U : Finset α} {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d)
    (hu : U.card = 2*k+d) (c : Finset α → Bool × Bool)
    (h : ∀ A ∈ U.powersetCard k, ∀ B ∈ U.powersetCard k, Disjoint A B → c A ≠ c B) : False := by
  have bound : ∀ A, index (c A) < 4 := fun A =>
    (by decide : ∀ ab : Bool × Bool, index ab < 4) (c A)
  have inj : ∀ a b : Bool × Bool, index a = index b → a=b := by decide
  have h' := color_bound (c := fun A => index (c A)) (k:=k) (U:=U) bound
    (fun A ha B hb e eq => h A ha B hb e (inj _ _ eq))
  omega

end
end KneserShift
#print axioms KneserShift.color_bound
#print axioms KneserShift.no_four_colors


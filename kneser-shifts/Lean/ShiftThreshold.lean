import KneserEven

/-!
# The symmetric shift threshold

The vertices, both adjacency predicates, and the homomorphism
condition are explicit. The only non-elementary input isolated
here is the base obstruction for 2k+2 points when k ≥ 2.
-/

open Finset
namespace KneserShift
variable {α : Type*} [LinearOrder α]

/-- Kneser vertices: all k-subsets of the prescribed ground set. -/
abbrev Vertex (U : Finset α) (k : ℕ) := {A : Finset α // A ∈ U.powersetCard k}

/-- Shift vertices: ordered pairs of distinct letters. -/
abbrev Shift (m : ℕ) := {v : Fin m × Fin m // v.1 ≠ v.2}

def Adj {m : ℕ} (u v : Shift m) : Prop := u.val.2 = v.val.1 ∨ v.val.2 = u.val.1

/-- Existence of an edge-preserving vertex map to the symmetric shift graph Sₘ. -/
def Maps (U : Finset α) (k m : ℕ) : Prop :=
  ∃ f : Vertex U k → Shift m, ∀ A B, Disjoint A.val B.val → Adj (f A) (f B)

theorem labels_of_map {U : Finset α} {k m : ℕ} (hf : Maps U k m) :
    ∃ x h : Finset α → ℕ, (∀ A ∈ U.powersetCard k, x A ≠ h A) ∧
      ∀ A ∈ U.powersetCard k, ∀ B ∈ U.powersetCard k,
      Disjoint A B → h A = x B ∨ h B = x A := by
  obtain ⟨f,hf⟩ := hf
  let x (A : Finset α) := if ha : A ∈ U.powersetCard k then (f ⟨A,ha⟩).val.1.val else 0
  let h (A : Finset α) := if ha : A ∈ U.powersetCard k then (f ⟨A,ha⟩).val.2.val else 0
  refine ⟨x,h,?_,?_⟩
  · intro A ha
    simp only [x,h,dite_eq_left ha]
    exact fun e => (f ⟨A,ha⟩).property (Fin.ext e)
  · intro A ha B hb hdis
    simp only [x,h,dite_eq_left ha,dite_eq_left hb]
    rcases hf ⟨A,ha⟩ ⟨B,hb⟩ hdis with h | h
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr (congrArg Fin.val h)

private def tri (a : Fin 3) : Shift 3 :=
  ⟨(a, a + 1), (by decide : ∀ i : Fin 3, i ≠ i + 1) a⟩

private theorem tri_adj {a b : Fin 3} (h : a ≠ b) : Adj (tri a) (tri b) :=
  (by unfold Adj tri; decide : ∀ u v : Fin 3, u ≠ v → Adj (tri u) (tri v)) a b h

/-- The standard three-coloring, followed by a triangle in S₃. -/
theorem small_map {U : Finset α} {k : ℕ} (hk : 1 ≤ k) (hu : U.card ≤ 2*k+1) :
    Maps U k 3 := by
  by_cases hs : U.card ≤ 1
  · refine ⟨fun _ => tri 0, ?_⟩
    intro A B hd
    obtain ⟨ha,ca⟩ := mem_powersetCard.mp A.property
    obtain ⟨hb,cb⟩ := mem_powersetCard.mp B.property
    have ht := card_le_card (union_subset ha hb)
    rw [card_union_of_disjoint hd,ca,cb] at ht
    omega
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (lt_of_not_ge hs)
  let c (A : Vertex U k) : Fin 3 := if i ∈ A.val then 0 else if j ∈ A.val then 1 else 2
  refine ⟨fun A => tri (c A), fun A B hd => tri_adj ?_⟩
  have he : i ∈ A.val ∨ i ∈ B.val ∨ j ∈ A.val ∨ j ∈ B.val := by
    by_contra! h
    obtain ⟨ha,ca⟩ := mem_powersetCard.mp A.property
    obtain ⟨hb,cb⟩ := mem_powersetCard.mp B.property
    have ht := card_le_card (insert_subset hi (insert_subset hj (union_subset ha hb)))
    rw [card_insert_of_notMem (by simp [h,hij]), card_insert_of_notMem (by simp [h]),
      card_union_of_disjoint hd, ca, cb] at ht
    omega
  have h₁ : i ∈ A.val → i ∉ B.val := fun e => disjoint_left.mp hd e
  have h₂ : j ∈ A.val → j ∉ B.val := fun e => disjoint_left.mp hd e
  dsimp only [c]
  split_ifs <;> first | decide | tauto

/-- K₄ has no representation by shift labels. -/
private theorem no_four {U : Finset α} (hu : 4 ≤ U.card) (m : ℕ) :
    ¬ Maps U 1 m := by
  intro hf
  obtain ⟨x,h,hn,ha⟩ := labels_of_map hf
  obtain ⟨a,ha',b,hb,c,hc,d,hd,hab,hac,had,hbc,hbd,hcd⟩ :=
    three_lt_card.mp hu
  have el (i : α) (hi : i ∈ U) : {i} ∈ U.powersetCard 1 :=
    mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hi, card_singleton _⟩
  have edge (i j : α) (hi : i ∈ U) (hj : j ∈ U) (hne : i ≠ j) :
      h {i} = x {j} ∨ h {j} = x {i} :=
    ha _ (el i hi) _ (el j hj) (by simpa using hne)
  have ea := hn _ (el a ha')
  have eb := hn _ (el b hb)
  have ec := hn _ (el c hc)
  have ed := hn _ (el d hd)
  have eab := edge _ _ ha' hb hab
  have eac := edge _ _ ha' hc hac
  have ead := edge _ _ ha' hd had
  have ebc := edge _ _ hb hc hbc
  have ebd := edge _ _ hb hd hbd
  have ecd := edge _ _ hc hd hcd
  grind

/-- Relativize the base obstruction to any larger ground set. -/
theorem large_no_map
    (base : ∀ {V : Finset α} {r : ℕ} {x h : Finset α → ℕ},
      1 ≤ r → V.card = 2*r+4 → (∀ A ∈ V.powersetCard (r+1), x A ≠ h A) →
        Edges V r x h → False)
    {U : Finset α} {k m : ℕ} (hk : 1 ≤ k) (hu : 2*k+2 ≤ U.card) :
    ¬ Maps U k m := by
  by_cases hk' : k = 1
  · subst k; exact no_four hu m
  intro hf
  obtain ⟨x,h,hn,ha⟩ := labels_of_map hf
  obtain ⟨V,hv,cv⟩ := exists_subset_card_eq hu
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  exact base (V := V) (r := r) (x := x) (h := h) (by omega) (by omega)
    (fun A hm => hn A (powersetCard_mono hv hm))
    (fun A hm B hm' hd => ha A (powersetCard_mono hv hm) B (powersetCard_mono hv hm') hd)

#print axioms labels_of_map
#print axioms small_map
#print axioms large_no_map

end KneserShift


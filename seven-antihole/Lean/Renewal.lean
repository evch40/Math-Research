import Joint
open ResidualSeven

namespace CycleCoding
noncomputable section

def idx (i : Fin 13) : Fin 15 := ⟨if i.val < 8 then i.val + 1 else i.val + 2, by split <;> omega⟩

def FB (a b : Letter) : Word :=
  match a.val,b.val with
  | 0, 0 => #v[0,0,0,6,2]
  | 0, 1 => #v[0,0,1,6,2]
  | 0, 2 => #v[0,0,2,6,2]
  | 0, 3 => #v[0,0,3,6,2]
  | 0, 4 => #v[0,2,4,6,2]
  | 0, 5 => #v[0,0,5,6,2]
  | 0, 6 => #v[0,0,6,6,2]
  | 1, 6 => #v[0,0,6,6,3]
  | 2, 1 => #v[0,0,1,6,4]
  | 2, 6 => #v[0,0,6,6,4]
  | 3, 1 => #v[0,0,1,6,5]
  | 3, 6 => #v[0,0,6,6,5]
  | 4, 1 => #v[0,2,1,6,6]
  | 4, 6 => #v[0,2,6,6,6]
  | 5, 1 => #v[0,0,1,6,0]
  | 5, 6 => #v[0,0,6,6,0]
  | 6, 6 => #v[0,2,6,6,1]
  | _,_ => #v[0,0,0,0,0]

def asRow (w : Word) : Row := Vector.ofFn (fun j => (w.get j).castSucc)

lemma fits_asRow (w : Word) : fills (asRow w) w := by
  intro j
  change fits (asRow w)[j.val] _
  rw [asRow, Vector.getElem_ofFn]
  exact Or.inr rfl

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem F_legal : ∀ a b : Letter, R a b → R (FB a b)[0] (FB a b)[1] ∧
    R (FB a b)[2] (FB a b)[3] := by decide +kernel

theorem F_cross : ∀ (i : Fin 13) (a b : Letter), R a b →
    Sep (B.get (idx i)) (asRow (FB a b)) := by decide +kernel

theorem F_transfer : ∀ a b c d : Letter, R a b → R c d →
    (gap a.val c.val ∨ gap b.val d.val) →
    Sep (asRow (FB a b)) (asRow (FB c d)) := by decide +kernel

theorem composeF {n m₀ m₁ m₂ : ℕ} (h₀ : Code plain n m₀) (h₁ : Code plain (n+1) m₁)
    (h₂ : Code rs n m₂) : Code (cross rs rs) (n+1) (10*m₀ + 3*m₁ + m₂) := by
  let m : Fin 13 → ℕ := fun i => if i.val < 3 then m₁ else m₀
  have he : ∑ i, m i = 10*m₀ + 3*m₁ := by
    have e₀ : (Finset.univ.filter (fun i : Fin 13 => i.val < 3)).card = 3 := by decide +kernel
    have e₁ : (Finset.univ.filter (fun i : Fin 13 => ¬ i.val < 3)).card = 10 := by decide +kernel
    unfold m
    simp only [Finset.sum_ite, Finset.sum_const,e₀,e₁,smul_eq_mul]
    omega
  have ha : ∀ i, Code plain (n + size (B.get (idx i))) (m i) := by
    intro i
    rw [sizes_B]
    unfold m
    have d : (idx i).val < 4 ↔ i.val < 3 := by unfold idx; split <;> simp <;> omega
    simp only [d]
    split
    · exact h₁
    · exact h₀
  have ci : ∀ i j, i ≠ j → Sep (B.get (idx i)) (B.get (idx j)) := by
    intro i j h
    apply B_cross
    have d : ∀ i j, i ≠ j → idx i ≠ idx j := by decide +kernel
    exact d i j h
  obtain ⟨f,hf,fill⟩ := build_patterns _ ci m ha
  obtain ⟨v,hv⟩ := h₂
  let g : Fin m₂ → Unit × Tail n × Word := fun i => ((),(v i).2,FB (v i).1.1.1 (v i).1.1.2)
  have hg : good (cross plain (cross apart apart5)) g := by
    intro i j h
    rcases hv i j h with hs|ht
    · exact Or.inr (Or.inr (sep_fills
        (F_transfer _ _ _ _ (v i).1.property (v j).1.property hs)
        (fits_asRow _) (fits_asRow _)))
    · exact Or.inr (Or.inl ht)
  have both : good (cross plain (cross apart apart5)) (Sum.elim f g) := by
    apply good.cases hf hg
    intro i j
    obtain ⟨k,hk⟩ := fill i
    have hh : apart5 (f i).2.2 (g j).2.2 := sep_fills
      (F_cross k _ _ (v j).1.property) hk (fits_asRow _)
    exact ⟨Or.inr (Or.inr hh),Or.inr (Or.inr (flip5 hh))⟩
  let e : Fin (10*m₀ + 3*m₁ + m₂) ≃ (Fin (∑ i, m i) ⊕ Fin m₂) :=
    (Fintype.equivFinOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin,he])).symm
  apply joint (both.reindex e)
  intro i
  simp only [Function.comp_apply]
  cases e i with
  | inl j =>
    obtain ⟨k,hk⟩ := fill j
    exact B_legal _ _ hk
  | inr j => exact F_legal _ _ (v j).1.property

theorem strengthened {n m₀ m₁ m₂ m₃ m₄ m₅ : ℕ}
    (h₀ : Code rs (n+1) m₀) (h₁ : Code rs (n+2) m₁)
    (h₂ : Code rs (n+3) m₂) (h₃ : Code plain n m₃) (h₄ : Code plain (n+1) m₄)
    (h₅ : Code rs n m₅) :
    Code rs (n+6) (13*m₀ + 8*m₁ + m₂ + (10*m₃ + 3*m₄ + m₅)) :=
  composeA h₀ h₁ h₂ (composeF h₃ h₄ h₅)

#print axioms strengthened
end
end CycleCoding


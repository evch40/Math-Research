import Encoders
open ResidualSeven
namespace CycleCoding
noncomputable section

def legal (w : Word) : Prop := R w[0] w[1] ∧ R w[2] w[3]

def lift {n : ℕ} (v : Tail n) (w : Word) (h : legal w) : (S × S) × Tail (n+1) :=
  ((⟨(w[0],w[1]),h.1⟩,⟨(w[2],w[3]),h.2⟩),join v (fun _ : Fin 1 => w[4]))

lemma lift_sep {n : ℕ} {u v : Tail n} {z w : Word} {hz : legal z} {hw : legal w}
    (h : apart u v ∨ apart5 z w) :
    cross (cross rs rs) apart (lift u z hz) (lift v w hw) := by
  rcases h with h|⟨i,h⟩
  · exact Or.inr (apart_join (Or.inl h))
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr h))
  · exact Or.inr (apart_join (Or.inr ⟨0,h⟩))

theorem joint {n m : ℕ} {f : Fin m → Unit × Tail n × Word}
    (hf : good (cross plain (cross apart apart5)) f)
    (hw : ∀ i, legal (f i).2.2) :
    Code (cross rs rs) (n+1) m := by
  refine ⟨fun i => lift (f i).2.1 (f i).2.2 (hw i), ?_⟩
  intro i j h
  rcases hf i j h with hx|hs
  · exact False.elim hx
  · exact lift_sep hs

theorem composeB {n m₀ m₁ : ℕ} (h₀ : Code plain n m₀) (h₁ : Code plain (n+1) m₁) :
    Code (cross rs rs) (n+1) (11*m₀ + 4*m₁) := by
  let m : Fin 15 → ℕ := fun i => if i.val < 4 then m₁ else m₀
  have he : ∑ i, m i = 11*m₀ + 4*m₁ := by
    have e₀ : (Finset.univ.filter (fun i : Fin 15 => i.val < 4)).card = 4 := by decide +kernel
    have e₁ : (Finset.univ.filter (fun i : Fin 15 => ¬ i.val < 4)).card = 11 := by decide +kernel
    unfold m
    simp only [Finset.sum_ite, Finset.sum_const, e₀,e₁, smul_eq_mul]
    omega
  have ha : ∀ i, Code plain (n + size (B.get i)) (m i) := by
    intro i
    rw [sizes_B]
    unfold m
    split
    · exact h₁
    · exact h₀
  obtain ⟨f,hf,fill⟩ := build_patterns (fun i => B.get i) B_cross m ha
  rw [← he]
  apply joint hf
  intro i
  obtain ⟨j,hj⟩ := fill i
  exact B_legal j _ hj

theorem ordinary {n m₀ m₁ m₂ m₃ : ℕ} (h₀ : Code plain n m₀) (h₁ : Code plain (n+1) m₁)
    (h₂ : Code plain (n+2) m₂) (h₃ : Code rs n m₃) :
    Code plain (n+5) (13*m₀ + 8*m₁ + m₂ + m₃) := by
  apply composeA h₀ h₁ h₂
  obtain ⟨f,hf⟩ := h₃
  refine ⟨fun i => (((),(f i).1),(f i).2), ?_⟩
  intro i j hij
  rcases hf i j hij with hs|ht
  · exact Or.inl (Or.inr hs)
  · exact Or.inr ht

theorem carried {n m₀ m₁ m₂ m₃ m₄ : ℕ} (h₀ : Code rs (n+1) m₀)
    (h₁ : Code rs (n+2) m₁) (h₂ : Code rs (n+3) m₂) (h₃ : Code plain n m₃)
    (h₄ : Code plain (n+1) m₄) :
    Code rs (n+6) (13*m₀ + 8*m₁ + m₂ + (11*m₃ + 4*m₄)) :=
  composeA h₀ h₁ h₂ (composeB h₃ h₄)

#print axioms ordinary
#print axioms carried

end
end CycleCoding


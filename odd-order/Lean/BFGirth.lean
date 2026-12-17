import BFLift

/-! ## Odd girth bound for the unsubdivided square grid -/

namespace BFN.Subdivision

variable {h n : ℕ}

def height : MV h → ℕ
  | none => h
  | some (i,_) => i.val

def position : MV h → Res h
  | none => 0
  | some (_,z) => z

theorem height_level (h i : ℕ) (z : Res h) :
    height (level h i z) = min i h := by
  unfold level
  split <;> simp only [height] <;> omega

theorem heights {x y : MV h} (e : ME h x y) :
    height x + 1 = height y ∨ height y + 1 = height x ∨
      (height x = 0 ∧ height y = 0) := by
  obtain ⟨⟨b,i,z⟩,e⟩ := e
  rcases e with (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    cases b <;> simp only [base,tip,height_level,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem ascent {x y : MV h} (w : Walk (ME h) n x y) :
    height x ≤ n+height y ∧ height y ≤ n+height x ∧
      (n%2=(height x+height y)%2 ∨ height x+height y+1≤n) := by
  induction w with
  | nil => omega
  | cons e _ ih => have := heights e; omega

theorem nonapex (e : MS h) (hn : tip e ≠ none) :
    position (tip e) = position (base e) + 1 := by
  have h₀ : position (base e) = e.2.2 := by simp [base,level,position]
  rw [h₀]
  unfold tip at hn ⊢
  generalize (if e.1 then e.2.1.val+1 else e.2.1.val-1) = j at hn ⊢
  unfold level at hn ⊢
  split at hn
  · rename_i guard; rw [dite_eq_left guard]; rfl
  · contradiction

theorem myc_girth (h : ℕ) : OddGirth (ME h) h := by
  intro n x w ho
  have t : ∀ x y, ME h x y → x ≠ none → y ≠ none →
      Turn (2*h+1) (position x) (position y) := by
    rintro x y ⟨e,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ hx hy
    · exact Or.inr (nonapex e hy)
    · exact Or.inl (nonapex e hx)
  rcases recenter (· = none) position t w with u|⟨_,rfl,v⟩
  · exact turn_bound u ho
  · have s := ascent v
    simp only [height] at s
    omega

#print axioms myc_girth
end BFN.Subdivision


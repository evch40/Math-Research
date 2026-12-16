import Std

/-!
# The pivot normalizations at length five, size 29

The input is the frequency vector on one axis in cyclic letter order.
No geometric assumptions beyond the seven upper bounds are needed.
Outputs are exactly the choices used by the heavy-letter and five-letter
searches. The executable extension searches are separate.
-/

namespace WindowProfiles

def Valid (a b c d e f g : Nat) : Prop :=
  a+b+c+d+e+f+g = 29 ∧
  a+c+e ≤ 13 ∧ b+d+f ≤ 13 ∧ c+e+g ≤ 13 ∧ d+f+a ≤ 13 ∧
  e+g+b ≤ 13 ∧ f+a+c ≤ 13 ∧ g+b+d ≤ 13

theorem bounds {a b c d e f g : Nat} (h : Valid a b c d e f g) :
    3 ≤ a ∧ a ≤ 7 ∧ 3 ≤ b ∧ b ≤ 7 ∧ 3 ≤ c ∧ c ≤ 7 ∧ 3 ≤ d ∧ d ≤ 7 ∧
    3 ≤ e ∧ e ≤ 7 ∧ 3 ≤ f ∧ f ≤ 7 ∧ 3 ≤ g ∧ g ≤ 7 := by
  unfold Valid at h
  omega

def Heavy (m a b c d : Nat) : Prop :=
  (m = 7 ∧ a = 3 ∧ b = 3 ∧ c = 3 ∧ d = 3) ∨
  (m = 6 ∧ ((a = 4 ∧ b = 3 ∧ c = 3 ∧ d = 3) ∨
            (a = 4 ∧ b = 4 ∧ c = 3 ∧ d = 3) ∨
            (a = 3 ∧ b = 4 ∧ c = 4 ∧ d = 3)))

theorem heavy_letter {a b c d e f g : Nat}
    (h : Valid a b c d e f g) (ha : a ≥ 6) :
    Heavy a c d e f ∨ Heavy a f e d c := by
  have h' := bounds h
  unfold Valid at h
  by_cases ha7 : a = 7
  · exact Or.inl (Or.inl (by omega))
  have ha6 : a = 6 := by omega
  by_cases hc : c = 4
  · exact Or.inl (Or.inr ⟨ha6, Or.imp_right Or.inl
      (show (c=4 ∧ d=3 ∧ e=3 ∧ f=3) ∨ (c=4 ∧ d=4 ∧ e=3 ∧ f=3) by omega)⟩)
  by_cases hf : f = 4
  · exact Or.inr (Or.inr ⟨ha6, Or.imp_right Or.inl
      (show (f=4 ∧ e=3 ∧ d=3 ∧ c=3) ∨ (f=4 ∧ e=4 ∧ d=3 ∧ c=3) by omega)⟩)
  exact Or.inl (Or.inr ⟨ha6, Or.inr (Or.inr (by omega))⟩)

def light (m a b c d : Nat) : Bool :=
  m == 5 &&
    ((a == 4 && b == 4 && c == 4 && d == 4) ||
     (a == 4 && b == 4 && c == 3 && d == 4) ||
     (a == 4 && b == 5 && c == 4 && d == 3) ||
     (a == 5 && b == 5 && c == 3 && d == 3) ||
     (a == 5 && b == 4 && c == 3 && d == 3))

def fits (m a b c d : Nat) : Bool :=
  light m a b c d || light m d c b a

def available (a b c d e f g : Nat) : Bool :=
  fits a c d e f || fits b d e f g || fits c e f g a ||
  fits d f g a b || fits e g a b c || fits f a b c d || fits g b c d e

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 20000 in
private theorem small :
    ∀ a b c d e f g : Fin 3,
      Valid (a.val+3) (b.val+3) (c.val+3) (d.val+3) (e.val+3) (f.val+3) (g.val+3) →
      available (a.val+3) (b.val+3) (c.val+3) (d.val+3) (e.val+3) (f.val+3) (g.val+3)
      = true := by
  unfold Valid
  decide +kernel

theorem five_letter {a b c d e f g : Nat} (h : Valid a b c d e f g)
    (m : a ≤ 5 ∧ b ≤ 5 ∧ c ≤ 5 ∧ d ≤ 5 ∧ e ≤ 5 ∧ f ≤ 5 ∧ g ≤ 5) :
    available a b c d e f g = true := by
  have hh := bounds h
  have h' := small ⟨a-3, by omega⟩ ⟨b-3, by omega⟩ ⟨c-3, by omega⟩
    ⟨d-3, by omega⟩ ⟨e-3, by omega⟩ ⟨f-3, by omega⟩ ⟨g-3, by omega⟩
  simp only [Nat.sub_add_cancel (show 3 ≤ a by omega),
    Nat.sub_add_cancel (show 3 ≤ b by omega), Nat.sub_add_cancel (show 3 ≤ c by omega),
    Nat.sub_add_cancel (show 3 ≤ d by omega), Nat.sub_add_cancel (show 3 ≤ e by omega),
    Nat.sub_add_cancel (show 3 ≤ f by omega), Nat.sub_add_cancel (show 3 ≤ g by omega)] at h'
  exact h' h

#print axioms heavy_letter
#print axioms five_letter

end WindowProfiles

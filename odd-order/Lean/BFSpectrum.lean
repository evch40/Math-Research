import BFChart
import BFLift

/-! Exact odd-cycle targets of a spanning, possibly chorded, tight odd-K₄
frame. Only three triangular face sums are needed for the obstruction. -/

namespace BFN
variable {V : Type*} {E : V → V → Prop} {a b c k ℓ : ℕ}

private theorem disp {m n : ℕ} {x y : V} (f : V → ZMod m)
    (hf : ∀ ⦃x y⦄, E x y → f x=f y+1 ∨ f y=f x+1) (w : Walk E n x y) :
    ∃ d : ℤ, -(n:ℤ) ≤ d ∧ d ≤ n ∧ d%2=(n:ℤ)%2 ∧ (d:ZMod m)=f y-f x := by
  apply Subdivision.inc
  induction w with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (hf e) ih

private theorem gap {m : ℕ} {d : ℤ} (h : (d:ZMod m)=0) (u : d%2=1) :
    d ≤ -(m:ℤ) ∨ (m:ℤ) ≤ d := by
  have hh := Subdivision.small_mod h (by omega)
  omega

theorem frame_spectrum [Fintype V]
    (sym : ∀ ⦃u v⦄, E u v → E v u) (og : OddGirth E k)
    (hk : Fintype.card V = 4*k) (sum : a+b+c=2*k+1)
    (hℓ : 1≤ℓ) (hba : b≤a) (hac : a≤c) (K : Frame E a b c) :
    Chart E ℓ ↔ b+(2*ℓ+1) ≤ a+b+c := by
  refine ⟨?_,fun h => sorted_chart sym og hk sum hℓ hba hac h K⟩
  rintro ⟨f,hf⟩
  obtain ⟨A,A₁,A₂,A₃,hA⟩ := disp f hf K.A.walk
  obtain ⟨B,B₁,B₂,B₃,hB⟩ := disp f hf K.B.walk
  obtain ⟨C,C₁,C₂,C₃,hC⟩ := disp f hf K.C.walk
  obtain ⟨D,D₁,D₂,D₃,hD⟩ := disp f hf K.D.walk
  obtain ⟨F,F₁,F₂,F₃,hF⟩ := disp f hf K.F.walk
  obtain ⟨G,G₁,G₂,G₃,hG⟩ := disp f hf K.G.walk
  have p := gap (m:=2*ℓ+1) (d:=A+G-B)
    (by rw [Int.cast_sub, Int.cast_add, hA, hG, hB]; ring) (by omega)
  have q := gap (m:=2*ℓ+1) (d:=B+D-C)
    (by rw [Int.cast_sub, Int.cast_add, hB, hD, hC]; ring) (by omega)
  have r := gap (m:=2*ℓ+1) (d:=C-F-A)
    (by rw [Int.cast_sub, Int.cast_sub, hC, hF, hA]; ring) (by omega)
  clear A₃ B₃ C₃ D₃ F₃ G₃
  omega

#print axioms frame_spectrum
end BFN

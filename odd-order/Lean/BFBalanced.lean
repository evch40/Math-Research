import BFBox
import BFOrder

/-!
# Balanced tetrahedra

Each of the three Hamilton squares has an even signed sum of increments.
When every pair of thread lengths sums to at most 2ℓ the square sums
are zero. Adding the first two equations and subtracting the third shows
that the signed sum around a triangular face is zero as well, impossible.
-/

namespace BFN
open Subdivision

variable {a b c k ℓ : ℕ}

namespace Box

private theorem winding (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (odd : (a+b+c)%2=1) (ab : a+b≤2*ℓ) (ac : a+c≤2*ℓ) (bc : b+c≤2*ℓ) :
    ¬Chart (Edge a b c) ℓ := by
  rintro ⟨f,hf⟩
  let q := 2*ℓ+1
  let r (x : Corner) := f (.inl x)
  have lift (e : Slot) (h : 0<len a b c e) :
      ∃ d : ℤ, -(len a b c e : ℤ) ≤ d ∧ d ≤ len a b c e ∧
        d%2=(len a b c e : ℤ)%2 ∧ (d:ZMod q)=r (tip e)-r (base e) := by
    have proj {u v : BoxV a b c} {n : ℕ} (w : Walk (Edge a b c) n u v) :
        Walk (Turn q) n (f u) (f v) := by
      induction w with
      | nil => exact .nil _
      | cons e _ ih => exact .cons (hf e) ih
    exact inc (proj (between a b c e h))
  obtain ⟨A,a₁,a₂,a₃,a₄⟩ := lift (none,false) ha
  obtain ⟨B,b₁,b₂,b₃,b₄⟩ := lift (some false,false) hb
  obtain ⟨C,c₁,c₂,c₃,c₄⟩ := lift (some true,false) hc
  obtain ⟨D,d₁,d₂,d₃,d₄⟩ := lift (none,true) ha
  obtain ⟨F,f₁,f₂,f₃,f₄⟩ := lift (some false,true) hb
  obtain ⟨G,g₁,g₂,g₃,g₄⟩ := lift (some true,true) hc
  simp only [len,base,tip,q] at a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ d₁ d₂ d₃ d₄ f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄
  have s : A+G+D-C=0 := by
    apply even_mod (ℓ:=ℓ) _ (by omega) (by omega) (by omega)
    rw [Int.cast_sub,Int.cast_add,Int.cast_add,a₄,g₄,d₄,c₄]
    ring
  have t : A+F-D-B=0 := by
    apply even_mod (ℓ:=ℓ) _ (by omega) (by omega) (by omega)
    rw [Int.cast_sub,Int.cast_sub,Int.cast_add,a₄,f₄,d₄,b₄]
    ring
  have u : B-G+F-C=0 := by
    apply even_mod (ℓ:=ℓ) _ (by omega) (by omega) (by omega)
    rw [Int.cast_sub,Int.cast_add,Int.cast_sub,b₄,g₄,f₄,c₄]
    ring
  have tri : A+G-B=0 := by linarith only [s,t,u]
  omega

theorem tetrahedron (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (sum : a+b+c=2*k+1) (ab : a+b≤2*ℓ) (ac : a+c≤2*ℓ) (bc : b+c≤2*ℓ) :
    HasOrder k ℓ (4*k) := by
  refine ⟨BoxV a b c,inferInstance,Edge a b c,Box.sym,?_,?_,
    winding ha hb hc (by omega) ab ac bc,?_⟩
  · intro x e
    have := odd_bound (.single e) (by decide)
    omega
  · intro n x w odd
    exact sum.ge.trans (odd_bound w odd)
  · have := card ha hb hc
    omega

end Box

/-- The balanced odd-K₄ construction across the full positive range. -/
theorem balanced (hl : 1≤ℓ) (hlk : ℓ≤k) (hk : 2*k<3*ℓ) : HasOrder k ℓ (4*k) := by
  have hk₁ := hl.trans hlk
  have : 2*k+1=3*((2*k+1)/3) ∨ 2*k+1=3*((2*k+1)/3)+1 ∨
      2*k+1=3*((2*k+1)/3)+2 := by omega
  rcases this with q|q|q
  · apply Box.tetrahedron (a:=(2*k+1)/3) (b:=(2*k+1)/3) (c:=(2*k+1)/3) <;> omega
  · apply Box.tetrahedron (a:=(2*k+1)/3) (b:=(2*k+1)/3) (c:=(2*k+1)/3+1) <;> omega
  · apply Box.tetrahedron (a:=(2*k+1)/3) (b:=(2*k+1)/3+1) (c:=(2*k+1)/3+1) <;> omega

#print axioms Box.tetrahedron
#print axioms balanced
end BFN

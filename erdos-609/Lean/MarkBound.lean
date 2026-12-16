import LiftBase

/-! A short lifted arc cannot exceed the length of an exterior walk plus
its two attachments. Otherwise the complementary arc gives a short odd walk. -/

namespace FourColours
open Finset
variable {E : Graph} {c : Z → V} {S : Finset V} {B : V → Bool}
    {x y : V} {i j : Z} {a b n : ℕ}

private theorem mark_parity
    (hb : ∀ v ∈ S, ∀ w ∈ S, E v w → B v ≠ B w)
    (h : walk (outside E S) n x y) : ((B y).toNat + n)%2 = (B x).toNat := by
  obtain ⟨f,h₀,h₁,hf⟩ := h
  have aux (t : ℕ) (ht : t ≤ n) : ((B (f t)).toNat + t)%2 = (B x).toNat := by
    induction t with
    | zero => rw [h₀];cases B x <;> decide
    | succ t ih =>
      have u := ih (by omega)
      obtain ⟨e,p,q⟩ := hf t (by omega)
      have r := hb _ p _ q e
      change B (f t) ≠ B (f (t+1)) at r
      cases h₂ : B (f t) <;> cases h₃ : B (f (t+1)) <;>
        simp only [h₂,h₃,Bool.toNat_true,Bool.toNat_false] at r u ⊢ <;>
        first | exact False.elim (r rfl) | omega
  simpa only [h₁] using aux n le_rfl

private theorem complementary_arc (hc : Core E c S) (mx : a % 9 = i.val)
    (my : b % 9 = j.val) (near : b ≤ a+9) :
    walk E (a+9-b) (c j) (c i) := by
  let phase (t : ℕ) : Z := ⟨(b+t)%9,by omega⟩
  have p : phase 0 = j := Fin.ext my
  have q : phase (a+9-b) = i := by
    apply Fin.ext
    change (b+(a+9-b))%9 = i.val
    rw [Nat.add_sub_of_le near]
    omega
  refine ⟨fun t => c (phase t),congrArg c p,congrArg c q,?_⟩
  intro t _
  have h : phase (t+1) = phase t + 1 := by
    apply Fin.ext
    rw [Fin.val_add]
    change (b+(t+1))%9 = ((b+t)%9+1)%9
    rw [Nat.mod_add_mod,Nat.add_assoc]
  dsimp only
  rw [h]
  exact hc.edge _

theorem mark_bound (he : large E) (hc : Core E c S)
    (hb : ∀ v ∈ S, ∀ w ∈ S, E v w → B v ≠ B w)
    (mx : Mark E c B x i a) (my : Mark E c B y j b)
    (h : walk (outside E S) n x y) (le : a ≤ b) (near : b ≤ a+9) :
    b ≤ a+2+n := by
  have hp := mark_parity hb h
  obtain ⟨ex,ix,bx⟩ := mx
  obtain ⟨ey,iy,by'⟩ := my
  have arc := complementary_arc hc ix iy near
  obtain ⟨f,h₀,h₁,hf⟩ := h
  have H : walk E n x y := ⟨f,h₀,h₁,fun t ht => (hf t ht).1⟩
  have closed := walk_closed (walk_append (walk_append (walk_append
    (walk_step (he.1 _ _ ex)) H) (walk_step ey)) arc)
  rcases le.eq_or_lt with rfl | lt
  · omega
  by_contra! bad
  apply he.2.2 _ _ closed
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

#print axioms mark_bound
end FourColours


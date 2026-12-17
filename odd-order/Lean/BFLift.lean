import BFWinding

/-!
# Trace or touch, and lifting odd-cycle walks

A closed walk can be re-based at a distinguished vertex unless it
projects into the complement. A walk in an odd cycle has a signed
integer displacement of matching parity. Odd displacements of size
at most ℓ must have sum zero around every square of the base graph.
-/

namespace BFN.Subdivision

variable {V W : Type*} {E : V → V → Prop} {F : W → W → Prop}
  {n m : ℕ} {x y : V}

theorem trace_or (P : V → Prop) (f : V → W)
    (ok : ∀ a b, E a b → ¬ P a → ¬ P b → F (f a) (f b))
    (w : Walk E n x y) :
    Walk F n (f x) (f y) ∨
    ∃ z, P z ∧ ∃ i j, i+j=n ∧ Walk E i x z ∧ Walk E j z y := by
  induction w with
  | nil a => exact Or.inl (.nil _)
  | @cons m a b c e v ih =>
    by_cases ha : P a
    · exact Or.inr ⟨a,ha,0,m+1,by omega,.nil _,.cons e v⟩
    by_cases hb : P b
    · exact Or.inr ⟨b,hb,1,m,by omega,.single e,v⟩
    rcases ih with ht|⟨z,hz,i,j,eq,p,q⟩
    · exact Or.inl (.cons (ok a b e ha hb) ht)
    · exact Or.inr ⟨z,hz,i+1,j,by omega,.cons e p,q⟩

theorem recenter (P : V → Prop) (f : V → W)
    (ok : ∀ a b, E a b → ¬ P a → ¬ P b → F (f a) (f b))
    (w : Walk E n x x) :
    Walk F n (f x) (f x) ∨ ∃ z, P z ∧ Walk E n z z := by
  rcases trace_or P f ok w with ht|⟨z,hz,i,j,eq,p,q⟩
  · exact Or.inl ht
  · refine Or.inr ⟨z,hz,?_⟩
    rw [← eq, Nat.add_comm]
    exact q.append p

def Turn (m : ℕ) (x y : ZMod m) : Prop := x=y+1 ∨ y=x+1

theorem inc {x y : ZMod m} (w : Walk (Turn m) n x y) :
    ∃ d : ℤ, -(n:ℤ) ≤ d ∧ d ≤ n ∧ d%2=(n:ℤ)%2 ∧ (d:ZMod m)=y-x := by
  induction w with
  | nil => exact ⟨0,by simp,by simp,by simp,by simp⟩
  | @cons n x y z e _ ih =>
    obtain ⟨d,hl,hr,hp,hv⟩ := ih
    rcases e with rfl|rfl
    · refine ⟨d-1,by omega,by omega,by omega,?_⟩
      rw [Int.cast_sub,Int.cast_one,hv]
      ring
    · refine ⟨d+1,by omega,by omega,by omega,?_⟩
      rw [Int.cast_add,Int.cast_one,hv]
      ring

theorem small_mod {q : ℤ} (hm : (q:ZMod m) = 0) (hp : q ≠ 0) :
    (m : ℤ) ≤ q.natAbs := by
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd q m).mp hm
  exact Int.le_of_dvd (by have := Int.natAbs_pos.mpr hp; omega) (Int.dvd_natAbs.mpr hd)

theorem turn_bound {x : ZMod m} (w : Walk (Turn m) n x x) (hp : n%2=1) :
    m ≤ n := by
  obtain ⟨d,hl,hr,he,hf⟩ := inc w
  rw [sub_self] at hf
  have := small_mod hf (by omega)
  omega

theorem even_mod {ℓ : ℕ} {q : ℤ} (hc : (q : ZMod (2*ℓ+1))=0)
    (he : q%2=0) (hl : -4*(ℓ:ℤ) ≤ q) (hr : q ≤ 4*(ℓ:ℤ)) :
    q = 0 := by
  obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc
  have ht₂ : t%2=0 := by
    rw [ht,Int.mul_emod,show ((↑(2*ℓ+1:ℕ):ℤ)%2)=1 by omega] at he
    simpa using he
  have hm : 0 < (↑(2*ℓ+1:ℕ):ℤ) := by omega
  rcases lt_trichotomy t 0 with hn|hz|hp
  · have := Int.mul_le_mul_of_nonneg_left (show t ≤ -2 by omega) hm.le
    omega
  · rw [ht,hz,mul_zero]
  · have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ t by omega) hm.le
    omega

theorem no_short_turns {h ℓ r : ℕ} (hh : 0<h) (hr : r%2=1) (hrl : r≤ℓ)
    (f : MV h → ZMod (2*ℓ+1))
    (hf : ∀ x y, ME h x y → Walk (Turn (2*ℓ+1)) r (f x) (f y)) : False := by
  classical
  have disp : ∀ x y, ∃ d : ℤ, ME h x y →
      -(ℓ:ℤ) ≤ d ∧ d ≤ ℓ ∧ d%2=1 ∧ (d:ZMod (2*ℓ+1))=f y-f x := by
    intro x y
    by_cases e : ME h x y
    · obtain ⟨d,hl,hg,hp,hd⟩ := inc (hf x y e)
      exact ⟨d,fun _ => ⟨by omega,by omega,by omega,hd⟩⟩
    exact ⟨0,fun h => (e h).elim⟩
  choose w hw using disp
  refine winding hh w (fun x y e => (hw x y e).2.2.1) ?_ ?_
  · intro x y e
    obtain ⟨a,b,c,d⟩ := hw x y e
    obtain ⟨u,v,g,k⟩ := hw y x (msym e)
    have eq : ((↑(w x y + w y x) : ZMod (2*ℓ+1))) = 0 := by
      rw [Int.cast_add,d,k]
      ring
    have := even_mod eq (by omega) (by omega) (by omega)
    omega
  · intro x y z t xy yz zt tx
    obtain ⟨a,b,c,d⟩ := hw x y xy
    obtain ⟨u,v,g,k⟩ := hw y z yz
    obtain ⟨i,j,l,m⟩ := hw z t zt
    obtain ⟨o,p,q,s⟩ := hw t x tx
    apply even_mod (ℓ:=ℓ) _ (by omega) (by omega) (by omega)
    simp only [Int.cast_add,d,k,m,s]
    ring

end BFN.Subdivision


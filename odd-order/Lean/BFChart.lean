import BFRungs
import BFDiagonal
import BFPaint

/-!
# The sharp-order frame maps to a shorter target

With b ≤ a ≤ c, place the four branch points at 0, a, v, a+v where
v = b mod 2. The two length-c threads are coupled so that the map
also handles all additional edges compatible with the odd girth.
-/

namespace BFN

variable {V : Type*} {E : V → V → Prop}
variable {k ℓ a b c : ℕ}

private theorem on_path {x y : V} {T : Thread E x y a}
    {f : V → ZMod (2*ℓ+1)} {P : ℕ → ZMod (2*ℓ+1)}
    (h : ∀ i ≤ a, f (T.f i) = P i) (s : Steps a P) : T.Good f := by
  intro i hi
  rw [h i hi.le, h (i+1) hi]
  exact s i hi

private theorem aligned_chart [Fintype V]
    (sym : ∀ ⦃u v⦄, E u v → E v u) (og : OddGirth E k)
    (hk : Fintype.card V = 4*k) (sum : a+b+c=2*k+1)
    (hℓ : 1≤ℓ) (hba : b≤a) (hac : a≤c)
    (threshold : b+(2*ℓ+1)≤a+b+c)
    (K : Frame E a b c) (al : K.Aligned) : Chart E ℓ := by
  have hb := K.B.pos
  have big : 1 < c := by omega
  let v := ((b%2 : ℕ) : ZMod (2*ℓ+1))
  let I : ℕ → ZMod (2*ℓ+1) := fun i => i
  let J : ℕ → ZMod (2*ℓ+1) := fun i => ((i%2 : ℕ) : ZMod (2*ℓ+1))
  have si : Steps a I := fun _ _ => Or.inr (by simp [I])
  have sj : Steps b J := Steps.parity _ _
  obtain ⟨P,Q,p0,pc,q0,qc,sp,sq,rung⟩ := diagonal hba hac hb threshold (by omega)
  obtain ⟨f,A,B,C,D,F,G⟩ := K.paint hk sum (0 : ZMod (2*ℓ+1)) a v (a+v)
    I J P (fun i => v+I i) (fun i => a + J i) Q
    (by simp [I]) (by simp [J,v]) ⟨p0,pc⟩
    (by simp [I,add_comm]) (by simp [J,v]) ⟨q0,qc⟩
  have ga := on_path A si
  have gb := on_path B sj
  have gc := on_path C sp
  have gd := on_path D (si.shift v)
  have gf := on_path F (sj.shift a)
  have gg := on_path G sq
  refine K.sufficient sym og sum ga gb gc gd gf gg ?_ ?_ ?_
  · intro i hi j hj e
    rcases Thread.rungs sym og K.A K.D K.B K.F K.C K.G sum hi hj e with h | h
    · rw [A i hi,D j hj,h.2]
      right
      simp [v,h.1,add_comm]
    · omega
  · intro i hi j hj e
    rcases Thread.rungs sym og K.B K.F K.A K.D K.C (K.G.rev sym)
      (by omega) hi hj e with h | h
    · rw [B i hi,F j hj,h.2]
      right
      simp [h.1,add_comm]
    · omega
  · intro i hi j hj e
    rcases Thread.rungs sym og K.C K.G K.A (K.D.rev sym) K.B (K.F.rev sym)
      (by omega) hi hj e with h | h
    · rcases h with ⟨ha,rfl⟩
      by_cases u : i=0
      · subst i
        rw [K.C.start,K.G.start]
        exact ga.ends ha
      by_cases w : i=c
      · subst i
        rw [K.C.finish,K.G.finish]
        exact (gd.ends ha).symm
      exact (al ha i (by omega) (by omega) e).elim
    · rw [C i hi,G j hj,show j=c-i by omega]
      exact rung h.1 i hi

theorem sorted_chart [Fintype V]
    (sym : ∀ ⦃u v⦄, E u v → E v u) (og : OddGirth E k)
    (hk : Fintype.card V = 4*k) (sum : a+b+c=2*k+1)
    (hℓ : 1≤ℓ) (hba : b≤a) (hac : a≤c)
    (threshold : b+(2*ℓ+1)≤a+b+c) (K : Frame E a b c) : Chart E ℓ := by
  rcases K.align sym og sum hba with h | ⟨u,v,h⟩
  · exact aligned_chart sym og hk sum hℓ hba hac threshold K h
  · exact aligned_chart sym og hk (by omega) hℓ (by omega) (by omega) (by omega)
      (K.swapAB sym) h

theorem frame_chart [Fintype V]
    (sym : ∀ ⦃u v⦄, E u v → E v u) (og : OddGirth E k)
    (hk : Fintype.card V = 4*k) (sum : a+b+c=2*k+1)
    (hℓ : 1≤ℓ) (threshold : 3*ℓ≤2*k)
    (K : Frame E a b c) : Chart E ℓ := by
  have go {r s t : ℕ} (P : Frame E r s t)
      (h : r+s+t=2*k+1) (u : s≤r) (v : r≤t) : Chart E ℓ :=
    sorted_chart sym og hk h hℓ u v (by omega) P
  rcases le_total a b with x|x
  · rcases le_total b c with y|y
    · exact go (K.swapAB sym) (by omega) x y
    rcases le_total a c with z|z
    · exact go ((K.swapBC sym).swapAB sym) (by omega) z y
    · exact go (K.swapBC sym) (by omega) z x
  · rcases le_total a c with y|y
    · exact go K sum x y
    rcases le_total b c with z|z
    · exact go (((K.swapAB sym).swapBC sym).swapAB sym) (by omega) z y
    · exact go ((K.swapAB sym).swapBC sym) (by omega) z x

#print axioms frame_chart
end BFN

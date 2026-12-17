import BFEdges

namespace BFN

variable {V : Type*} {E : V → V → Prop} {a b c k ℓ : ℕ}

/-- Given a map of the skeleton, only the three opposite pairs have to be checked. -/
theorem Frame.sufficient (K : Frame E a b c) (sym : ∀ ⦃u v⦄, E u v → E v u)
    (og : OddGirth E k) (sum : a+b+c=2*k+1) {f : V → ZMod (2*ℓ+1)}
    (gA : K.A.Good f)
    (gB : K.B.Good f)
    (gC : K.C.Good f)
    (gD : K.D.Good f)
    (gF : K.F.Good f)
    (gG : K.G.Good f)
    (pAD : K.A.Pair K.D f) (pBF : K.B.Pair K.F f) (pCG : K.C.Pair K.G f) :
    Chart E ℓ := by
  have pa := K.A.pos
  have pb := K.B.pos
  have pc := K.C.pos
  have pAA := Thread.same sym og gA (K.B.walk.append (K.G.rev sym).walk)
    (by omega) (by omega)
  have pAB : K.A.Pair K.B f :=
    Thread.near sym og gA gB gG (by omega)
  have pAC : K.A.Pair K.C f :=
    Thread.near sym og gA gC gF (by omega)
  have pAF : K.A.Pair K.F f :=
    Thread.unrev_left sym (Thread.near sym og (gA.rev sym) gF gC (by omega))
  have pAG : K.A.Pair K.G f :=
    Thread.unrev_left sym (Thread.near sym og (gA.rev sym) gG gB (by omega))
  have pBB := Thread.same sym og gB (K.A.walk.append K.G.walk)
    (by omega) (by omega)
  have pBC : K.B.Pair K.C f :=
    Thread.near sym og gB gC gD (by omega)
  have pBD : K.B.Pair K.D f :=
    Thread.unrev_left sym (Thread.near sym og (gB.rev sym) gD gC (by omega))
  have pBG : K.B.Pair K.G f :=
    Thread.unrev_right sym (Thread.unrev_left sym (Thread.near sym og (gB.rev sym) (gG.rev sym) gA (by omega)))
  have pCC := Thread.same sym og gC (K.A.walk.append K.F.walk)
    (by omega) (by omega)
  have pCD : K.C.Pair K.D f :=
    Thread.unrev_right sym (Thread.unrev_left sym (Thread.near sym og (gC.rev sym) (gD.rev sym) gB (by omega)))
  have pCF : K.C.Pair K.F f :=
    Thread.unrev_right sym (Thread.unrev_left sym (Thread.near sym og (gC.rev sym) (gF.rev sym) gA (by omega)))
  have pDD := Thread.same sym og gD ((K.B.rev sym).walk.append K.C.walk)
    (by omega) (by omega)
  have pDF : K.D.Pair K.F f :=
    Thread.unrev_right sym (Thread.unrev_left sym (Thread.near sym og (gD.rev sym) (gF.rev sym) (gG.rev sym) (by omega)))
  have pDG : K.D.Pair K.G f :=
    Thread.unrev_right sym (Thread.near sym og gD (gG.rev sym) (gF.rev sym) (by omega))
  have pFF := Thread.same sym og gF ((K.A.rev sym).walk.append K.C.walk)
    (by omega) (by omega)
  have pFG : K.F.Pair K.G f :=
    Thread.near sym og gF gG (gD.rev sym) (by omega)
  have pGG := Thread.same sym og gG ((K.A.rev sym).walk.append K.B.walk)
    (by omega) (by omega)
  refine ⟨f,?_⟩
  intro u v e
  rcases K.cover u with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩ <;>
    rcases K.cover v with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
  · exact pAA i hi j hj e
  · exact pAB i hi j hj e
  · exact pAC i hi j hj e
  · exact pAD i hi j hj e
  · exact pAF i hi j hj e
  · exact pAG i hi j hj e
  · exact (pAB.symm sym) i hi j hj e
  · exact pBB i hi j hj e
  · exact pBC i hi j hj e
  · exact pBD i hi j hj e
  · exact pBF i hi j hj e
  · exact pBG i hi j hj e
  · exact (pAC.symm sym) i hi j hj e
  · exact (pBC.symm sym) i hi j hj e
  · exact pCC i hi j hj e
  · exact pCD i hi j hj e
  · exact pCF i hi j hj e
  · exact pCG i hi j hj e
  · exact (pAD.symm sym) i hi j hj e
  · exact (pBD.symm sym) i hi j hj e
  · exact (pCD.symm sym) i hi j hj e
  · exact pDD i hi j hj e
  · exact pDF i hi j hj e
  · exact pDG i hi j hj e
  · exact (pAF.symm sym) i hi j hj e
  · exact (pBF.symm sym) i hi j hj e
  · exact (pCF.symm sym) i hi j hj e
  · exact (pDF.symm sym) i hi j hj e
  · exact pFF i hi j hj e
  · exact pFG i hi j hj e
  · exact (pAG.symm sym) i hi j hj e
  · exact (pBG.symm sym) i hi j hj e
  · exact (pCG.symm sym) i hi j hj e
  · exact (pDG.symm sym) i hi j hj e
  · exact (pFG.symm sym) i hi j hj e
  · exact pGG i hi j hj e


theorem Thread.dist {u v : V} (T : Thread E u v c)
    (sym : ∀ ⦃u v⦄, E u v → E v u) {i j : ℕ} (hi : i≤c) (hj : j≤c) :
    Walk E (i-j+(j-i)) (T.f i) (T.f j) := by
  rcases le_total i j with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add]
    exact T.seg h hj
  · rw [Nat.sub_eq_zero_of_le h,add_zero]
    exact (T.seg h hi).reverse sym

/-- In the case of two unit labels choose the ordering to exclude
the parallel type of rung on the remaining pair. -/
def Frame.Aligned (K : Frame E a b c) : Prop :=
  a=1 → ∀ i, 0 < i → i < c → ¬ E (K.C.f i) (K.G.f i)

theorem Frame.align (K : Frame E a b c) (sym : ∀ ⦃u v⦄, E u v → E v u)
    (og : OddGirth E k) (sum : a+b+c=2*k+1) (hab : b≤a) :
    K.Aligned ∨ (a=1 ∧ b=1 ∧ (K.swapAB sym).Aligned) := by
  by_cases h : K.Aligned
  · exact .inl h
  right
  have pa := K.A.pos
  have pb := K.B.pos
  have u : a=1 := by
    by_contra ha
    exact h (fun ha' => (ha ha').elim)
  have v : b=1 := by omega
  have h' : ¬ ∀ i, 0 < i → i < c → ¬ E (K.C.f i) (K.G.f i) := fun hh => h (fun _ => hh)
  push Not at h'
  obtain ⟨i,hi,ic,e⟩ := h'
  refine ⟨u,v,?_⟩
  intro _ j hj jc d
  change E (K.C.f j) (K.G.f (c-j)) at d
  have p := (K.C.dist sym ic.le jc.le).snoc d
  have q := (p.append (K.G.dist sym (by omega : c-j ≤ c) ic.le)).snoc (sym e)
  have m := og q (by omega)
  omega

end BFN

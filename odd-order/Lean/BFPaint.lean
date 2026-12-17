import BFFrame

/-! At the minimum possible order a spanning frame has no accidental
identifications. Count proposed pairs (vertex, colour) rather than
choosing an explicit inverse to a numbering of the vertices. -/
namespace BFN
open Finset
variable {V W : Type*} {E : V → V → Prop} {a b c k : ℕ}

private noncomputable def ink {p q : V} (A : Thread E p q a) (f : ℕ → W) :
    Finset (V × W) := by
  classical
  exact (range (a-1)).image (fun i => (A.f (i+1), f (i+1)))

private theorem ink_size {p q : V} (A : Thread E p q a) (f : ℕ → W) :
    #(ink A f) ≤ a-1 := by
  classical
  exact (card_image_le).trans (card_range _).le

private theorem ink_all {p q : V} (A : Thread E p q a) (f : ℕ → W)
    {u v : W} {M : Finset (V × W)}
    (s : f 0 = u) (e : f a = v)
    (h : ink A f ⊆ M) (l : (p,u) ∈ M) (r : (q,v) ∈ M) :
    ∀ i ≤ a, (A.f i,f i) ∈ M := by
  classical
  intro i hi
  by_cases t : i=a
  · simpa only [t,A.finish,e] using r
  cases i with
  | zero => simpa only [A.start,s] using l
  | succ i => exact h (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)

private theorem ink_has {p q : V} {A : Thread E p q a} {M : Finset (V × W)}
    {f : ℕ → W} (h : ∀ i ≤ a, (A.f i,f i) ∈ M)
    {v : V} (hv : A.Hit v) : ∃ u, (v,u) ∈ M := by
  obtain ⟨i,hi,rfl⟩ := hv
  exact ⟨f i,h i hi⟩

theorem Frame.paint [Fintype V] (K : Frame E a b c)
    (hk : Fintype.card V = 4*k) (sum : a+b+c=2*k+1)
    (u x y z : W) (P Q R S T U : ℕ → W)
    (hA : P 0 = u ∧ P a = x)
    (hB : Q 0 = u ∧ Q b = y)
    (hC : R 0 = u ∧ R c = z)
    (hD : S 0 = y ∧ S a = z)
    (hF : T 0 = x ∧ T b = z)
    (hG : U 0 = x ∧ U c = y) :
    ∃ f : V → W,
      (∀ i ≤ a, f (K.A.f i) = P i) ∧
      (∀ i ≤ b, f (K.B.f i) = Q i) ∧
      (∀ i ≤ c, f (K.C.f i) = R i) ∧
      (∀ i ≤ a, f (K.D.f i) = S i) ∧
      (∀ i ≤ b, f (K.F.f i) = T i) ∧
      (∀ i ≤ c, f (K.G.f i) = U i) := by
  classical
  let Y : Finset (V × W) := {(K.o,u),(K.x,x),(K.y,y),(K.z,z)}
  have sy : #Y ≤ 4 := by
    have a₁ := card_insert_le (K.o,u) {(K.x,x),(K.y,y),(K.z,z)}
    have a₂ := card_insert_le (K.x,x) {(K.y,y),(K.z,z)}
    have a₃ := card_insert_le (K.y,y) {(K.z,z)}
    rw [card_singleton] at a₃
    unfold Y
    omega
  let Y1 := Y ∪ ink K.A P
  have t1 := card_union_le Y (ink K.A P)
  have l1 := ink_size K.A P
  let Y2 := Y1 ∪ ink K.B Q
  have t2 := card_union_le Y1 (ink K.B Q)
  have l2 := ink_size K.B Q
  let Y3 := Y2 ∪ ink K.C R
  have t3 := card_union_le Y2 (ink K.C R)
  have l3 := ink_size K.C R
  let Y4 := Y3 ∪ ink K.D S
  have t4 := card_union_le Y3 (ink K.D S)
  have l4 := ink_size K.D S
  let Y5 := Y4 ∪ ink K.F T
  have t5 := card_union_le Y4 (ink K.F T)
  have l5 := ink_size K.F T
  let Y6 := Y5 ∪ ink K.G U
  have t6 := card_union_le Y5 (ink K.G U)
  have l6 := ink_size K.G U
  have small : #Y6 ≤ 4*k := by
    have pa := K.A.pos
    have pb := K.B.pos
    have pc := K.C.pos
    dsimp only [Y6,Y5,Y4,Y3,Y2,Y1] at t2 t3 t4 t5 t6 ⊢
    omega
  have mA : ink K.A P ⊆ Y6 := by
    intro p hp
    simp only [Y6,Y5,Y4,Y3,Y2,Y1,mem_union]
    exact .inl (.inl (.inl (.inl (.inl (.inr hp)))))
  have mB : ink K.B Q ⊆ Y6 := by
    intro p hp
    simp only [Y6,Y5,Y4,Y3,Y2,Y1,mem_union]
    exact .inl (.inl (.inl (.inl (.inr hp))))
  have mC : ink K.C R ⊆ Y6 := by
    intro p hp
    simp only [Y6,Y5,Y4,Y3,Y2,Y1,mem_union]
    exact .inl (.inl (.inl (.inr hp)))
  have mD : ink K.D S ⊆ Y6 := by
    intro p hp
    simp only [Y6,Y5,Y4,Y3,Y2,Y1,mem_union]
    exact .inl (.inl (.inr hp))
  have mF : ink K.F T ⊆ Y6 := by
    intro p hp
    simp only [Y6,Y5,Y4,Y3,Y2,Y1,mem_union]
    exact .inl (.inr hp)
  have mG : ink K.G U ⊆ Y6 := by
    intro p hp
    simp only [Y6,Y5,Y4,Y3,Y2,Y1,mem_union]
    exact .inr hp
  have ys : Y ⊆ Y6 := fun _ h => mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (h))))))
  have qu : (K.o,u) ∈ Y6 := ys (by simp [Y])
  have qx : (K.x,x) ∈ Y6 := ys (by simp [Y])
  have qy : (K.y,y) ∈ Y6 := ys (by simp [Y])
  have qz : (K.z,z) ∈ Y6 := ys (by simp [Y])
  have pA := ink_all K.A P hA.1 hA.2 mA qu qx
  have pB := ink_all K.B Q hB.1 hB.2 mB qu qy
  have pC := ink_all K.C R hC.1 hC.2 mC qu qz
  have pD := ink_all K.D S hD.1 hD.2 mD qy qz
  have pF := ink_all K.F T hF.1 hF.2 mF qx qz
  have pG := ink_all K.G U hG.1 hG.2 mG qx qy
  have all (v : V) : ∃ t, (v,t) ∈ Y6 := by
    rcases K.cover v with h|h|h|h|h|h
    · exact ink_has pA h
    · exact ink_has pB h
    · exact ink_has pC h
    · exact ink_has pD h
    · exact ink_has pF h
    · exact ink_has pG h
  choose f hf using all
  have full : Y6.image Prod.fst = univ := eq_univ_of_forall
    (fun v => mem_image.mpr ⟨_,hf v,rfl⟩)
  have inj : Set.InjOn Prod.fst (Y6 : Set (V × W)) := card_image_iff.mp
    (le_antisymm card_image_le (by rw [full,card_univ,hk]; exact small))
  have agree {v : V} {t : W} (h : (v,t) ∈ Y6) : f v=t :=
    congrArg Prod.snd (inj (hf v) h rfl)
  exact ⟨f,fun i hi => agree (pA i hi),
    fun i hi => agree (pB i hi),
    fun i hi => agree (pC i hi),
    fun i hi => agree (pD i hi),
    fun i hi => agree (pF i hi),
    fun i hi => agree (pG i hi)⟩

end BFN

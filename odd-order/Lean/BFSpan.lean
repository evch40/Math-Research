import BFBand

/-! The sharp-order spanning statement, without invoking Gerards' theorem. -/
namespace BFN

variable {V : Type*} {E : V → V → Prop} {k ℓ : ℕ}

theorem winding_marks {H : Finset V} {c : ZMod (2*k+1) → V}
    (sym : ∀ ⦃x y⦄, E x y → E y x)
    (og : OddGirth E k) (hn : ¬Chart E k)
    (inj : Function.Injective c) (step : ∀ i, E (c i) (c (i+1)))
    (chord : ∀ i j, E (c i) (c j) → i=j+1 ∨ j=i+1)
    (out : ∀ v, v ∈ H ↔ ¬∃ i,c i=v) (size : H.card≤2*k+1-2) :
    Nonempty (WindingMarks E H (2*k+1) c) := by
  classical
  by_contra h
  have si : ∀ ⦃x y⦄, Inside E H x y → Inside E H y x := fun _ _ e => sym e
  have sub {x y : {v // v ∈ H}} {n : ℕ} (w : Walk (Inside E H) n x y) : Walk E n x.val y.val := by
    induction w with
    | nil => exact .nil _
    | cons e _ ih => exact .cons e ih
  have io : OddGirth (Inside E H) k := fun _ _ w => og (sub w)
  obtain ⟨b,bits⟩ := Pin.bits si (by rw [Fintype.card_coe]; omega) io
  obtain ⟨f,fi,fo⟩ := Pin.lifts sym og step bits size h
  let F (v : V) := if a : v ∈ H then f ⟨v,a⟩ else Function.invFun c v
  have inside (x : V) (hx : x ∈ H) : F x = f ⟨x,hx⟩ := dite_eq_left hx
  have cyc (i) : F (c i) = i := by
    have a : c i ∉ H := fun p => (out _).mp p ⟨i,rfl⟩
    exact (dite_eq_right a).trans (Function.leftInverse_invFun inj i)
  have cover {v} (q : v ∉ H) : ∃ i, c i=v := by
    by_contra u
    exact q ((out v).mpr u)
  apply hn
  refine ⟨F,?_⟩
  intro x y e
  by_cases p : x ∈ H
  · rw [inside x p]
    by_cases q : y ∈ H
    · rw [inside y q]
      exact fi (x:=⟨x,p⟩) (y:=⟨y,q⟩) e
    obtain ⟨j,rfl⟩ := cover q
    rw [cyc]
    exact fo ⟨x,p⟩ j e
  obtain ⟨i,rfl⟩ := cover p
  rw [cyc]
  by_cases q : y ∈ H
  · rw [inside y q]
    exact (fo ⟨y,q⟩ i (sym e)).symm
  obtain ⟨j,rfl⟩ := cover q
  rw [cyc]
  exact chord i j e

theorem small_frame [Fintype V] (sym : ∀ ⦃x y⦄, E x y → E y x)
    (hk : 1 ≤ k) (hlk : ℓ≤k)
    (og : OddGirth E k) (hn : ¬ Chart E ℓ) (size : Fintype.card V ≤ 4*k) :
    Fintype.card V = 4*k ∧ ∃ a b c, a+b+c=2*k+1 ∧ Nonempty (Frame E a b c) := by
  classical
  obtain ⟨l,hkl,g,n,c,i,e,d⟩ := shortest sym hk og (fun h => hn (shorten hlk h))
  let S := Finset.univ.image c
  let H := Finset.univ \ S
  have out (v : V) : v∈H ↔ ¬∃ j,c j=v := by simp [H,S]
  have nS : S.card = 2*l+1 := by
    unfold S
    rw [Finset.card_image_of_injective _ i,Finset.card_univ,ZMod.card]
  have total : H.card + (2*l+1) = Fintype.card V := by
    rw [← nS]
    exact (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)).trans Finset.card_univ
  have h : H.card≤2*l+1-2 := by omega
  obtain ⟨u⟩ := winding_marks sym g n i e d out h
  obtain ⟨a,b⟩ := frame_of_marks sym (by omega) e out h u
  have eq : l=k := by omega
  subst l
  exact ⟨by omega,b⟩

#print axioms winding_marks
#print axioms small_frame
end BFN

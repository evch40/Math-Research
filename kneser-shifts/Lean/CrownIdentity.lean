import CrownBalanced
import CrownSymm

/-!
# The local crown identity

We only use the adjacency constraints missing the four diagonal edges,
and the triple conditions on the two full families of extensions.
-/

open Finset
namespace Crown
noncomputable section
variable {α : Type*} [DecidableEq α] {T P Q : Finset α}
  {i j k l : α} {x y h g : α → ℕ}

theorem G_zero_of_F (edge : Adj T x h y g) (hp : T ⊆ P)
    (hf : F T x y = 0) : G T P x h = 0 := by
  by_contra ng
  obtain ⟨bl,hc⟩ := G_balanced hp ng
  exact ng ((G_eq_F bl hp hc edge).trans hf)

theorem identity_nonzero (bl : Balanced T x)
    (hp : T ⊆ P) (hq : T ⊆ Q) (ht : Twins P x h)
    (edge : Adj T x h y g) (nf : F T x y ≠ 0) :
    F T x y = G T P x h + G T Q y g := by
  obtain ⟨i,j,k,l,q,a,b,c⟩ := bl
  have hc : (P.image x).card = 2 :=
    rect_palette q hp ht a b c (fun z => nf ((F_eq_hrect q edge a b c).trans z))
  have nd : (Q.image y).card ≠ 2 :=
    rect_not_palette (a := x i) (c := x k) q hq (fun z => nf ((F_rect q a b).trans z))
  rw [G_zero_of_palette nd, add_zero]
  exact (G_eq_F ⟨_,_,_,_,q,a,b,c⟩ hp hc edge).symm

theorem identity (hc : T.card = 4) (hp : T ⊆ P) (hq : T ⊆ Q)
    (hx : ∀ i ∈ T, x i ≠ h i) (hy : ∀ j ∈ T, y j ≠ g j)
    (ht : Twins P x h) (hu : Twins Q y g)
    (edge : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → h i = y j ∨ g j = x i) :
    F T x y = G T P x h + G T Q y g := by
  obtain ⟨i,j,k,l,ij,ik,il,jk,jl,kl,eq⟩ := card_eq_four.mp hc
  have q : Four T i j k l := ⟨ij,ik,il,jk,jl,kl,eq⟩
  have e : Adj T x h y g := edge
  have fs : F T x y = F T y x := by
    apply F_symm q
    intro u mu v mv ne
    have a := edge u mu v mv ne
    have b := hx u mu
    have c := hy v mv
    grind
  by_cases z : F T x y = 0
  · rw [G_zero_of_F e hp z, G_zero_of_F e.rev hq (fs.symm.trans z), add_zero, z]
  rcases binary_either q e with b|b
  · exact identity_nonzero (F_balanced q e z b) hp hq ht e z
  · have nz : F T y x ≠ 0 := fun t => z (fs.trans t)
    rw [fs, add_comm]
    exact identity_nonzero (F_balanced q e.rev nz b) hq hp hu e.rev nz

#print axioms identity

end
end Crown

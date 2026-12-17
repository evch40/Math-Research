import BFLower
import BFUpper

/-!
# Minimum order of an odd-cycle obstruction

For k ≥ ℓ ≥ 1 the parameter eta minimizes the number of vertices over
finite simple undirected graphs of odd girth at least 2k+1 with no
homomorphism to the cycle of length 2ℓ+1. The minimum is attained by a
critical graph: every proper subgraph admits the homomorphism.
-/

namespace BFN

/-- An obstruction of prescribed order. Graphs have no extra structure. -/
def HasOrder (k ℓ n : ℕ) : Prop :=
  ∃ (V : Type) (inst : Fintype V) (E : V → V → Prop),
    (∀ ⦃x y⦄, E x y → E y x) ∧ (∀ x, ¬ E x x) ∧
    OddGirth E k ∧ ¬ Chart E ℓ ∧ @Fintype.card V inst = n

noncomputable def eta (k ℓ : ℕ) : ℕ := by
  classical
  exact if h : ∃ n, HasOrder k ℓ n then Nat.find h else 0

variable {k ℓ n : ℕ}

theorem eta_le (h : HasOrder k ℓ n) : eta k ℓ ≤ n := by
  classical
  rw [eta,dite_eq_left (show ∃ m, HasOrder k ℓ m from ⟨_,h⟩)]
  exact Nat.find_min' _ h

theorem attained (hl : 1 ≤ ℓ) (hlk : ℓ ≤ k) : HasOrder k ℓ (eta k ℓ) := by
  classical
  obtain ⟨V,I,E,a,b,c,d,_⟩ := upper hl hlk
  have h : ∃ m, HasOrder k ℓ m := ⟨_,V,I,E,a,b,c,d,rfl⟩
  rw [eta,dite_eq_left h]
  exact Nat.find_spec h

/-- The order grows quadratically in k for every fixed ℓ, with a
uniform two-parameter estimate throughout 1 ≤ ℓ ≤ k. -/
theorem quadratic (hl : 1 ≤ ℓ) (hlk : ℓ ≤ k) :
    k^2 + k + 1 ≤ eta k ℓ * ℓ ∧ eta k ℓ * ℓ ≤ 9*k^2 := by
  classical
  constructor
  · obtain ⟨V,I,E,sym,_,hg,hn,he⟩ := attained hl hlk
    have lo := lower sym hl hg hn
    rw [← he, pow_two]
    rw [show Fintype.card V * (2*ℓ) = 2*(Fintype.card V * ℓ) by ring] at lo
    rw [show 2*k*k=2*(k*k) by ring] at lo
    omega
  · obtain ⟨V,I,E,a,b,c,d,h⟩ := upper hl hlk
    have e : HasOrder k ℓ (Fintype.card V) := ⟨_,I,E,a,b,c,d,rfl⟩
    exact (Nat.mul_le_mul_right ℓ (eta_le e)).trans h

/-- The comparison with arbitrary proper subgraphs allows both vertex and
edge deletion. Each injective map preserving adjacency is tested. -/
def Critical {V : Type} (E : V → V → Prop) (ℓ : ℕ) : Prop :=
  ¬ Chart E ℓ ∧ ∀ (W : Type) (_ : Fintype W) (R : W → W → Prop),
    (∀ ⦃x y⦄, R x y → R y x) → ∀ f : W → V, Function.Injective f →
    (∀ ⦃x y⦄, R x y → E (f x) (f y)) →
    (¬Function.Surjective f ∨ ∃ x y, E (f x) (f y) ∧ ¬R x y) → Chart R ℓ

private theorem walk_map {V W : Type} {E : V → V → Prop} {R : W → W → Prop}
    (f : W → V) (a : ∀ ⦃x y⦄, R x y → E (f x) (f y)) {n : ℕ} {x y : W}
    (p : Walk R n x y) : Walk E n (f x) (f y) := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (a h) ih

private abbrev Arcs {V : Type} (E : V → V → Prop) :=
  {p : V × V // E p.1 p.2}

private noncomputable def arcs {V : Type} [Fintype V] (E : V → V → Prop) : ℕ := by
  classical
  exact Fintype.card (Arcs E)

private theorem fewer {V W : Type} [Fintype V] [Fintype W]
    {E : V → V → Prop} {R : W → W → Prop}
    (f : W → V) (i : Function.Injective f)
    (a : ∀ ⦃x y⦄, R x y → E (f x) (f y))
    (lose : ∃ x y, E (f x) (f y) ∧ ¬R x y) : arcs R < arcs E := by
  classical
  let g : Arcs R → Arcs E := fun p => ⟨(f p.val.1,f p.val.2), a p.property⟩
  have gi : Function.Injective g := by
    rintro ⟨⟨x,y⟩,p⟩ ⟨⟨u,v⟩,q⟩ eq
    have k := Prod.mk.inj (congrArg Subtype.val eq)
    exact Subtype.ext (Prod.ext (i k.1) (i k.2))
  apply Fintype.card_lt_of_injective_not_surjective g gi
  intro sur
  obtain ⟨x,y,e,ne⟩ := lose
  obtain ⟨⟨⟨u,v⟩,q⟩,eq⟩ := sur ⟨(f x,f y),e⟩
  have k := Prod.mk.inj (congrArg Subtype.val eq)
  have xu : u=x := i k.1
  have yv : v=y := i k.2
  subst u
  subst v
  exact ne q

theorem critical_attained (hl : 1 ≤ ℓ) (hlk : ℓ ≤ k) :
    ∃ (V : Type) (I : Fintype V) (E : V → V → Prop),
      (∀ ⦃x y⦄, E x y → E y x) ∧ (∀ x, ¬ E x x) ∧
      OddGirth E k ∧ Critical E ℓ ∧ @Fintype.card V I = eta k ℓ := by
  classical
  let P (m : ℕ) := ∃ (V : Type) (I : Fintype V) (E : V → V → Prop),
    (∀ ⦃x y⦄, E x y → E y x) ∧ (∀ x, ¬ E x x) ∧
    OddGirth E k ∧ ¬ Chart E ℓ ∧ @Fintype.card V I = eta k ℓ ∧ @arcs V I E = m
  have ex : ∃ m, P m := by
    obtain ⟨V,I,E,a,b,c,d,h⟩ := attained hl hlk
    exact ⟨_,V,I,E,a,b,c,d,h,rfl⟩
  obtain ⟨V,I,E,a,b,c,d,h,e⟩ := Nat.find_spec ex
  refine ⟨V,I,E,a,b,c,⟨d,?_⟩,h⟩
  intro W J R s f i r bad
  by_contra nr
  have ir (x : W) : ¬R x x := fun u => b _ (r u)
  have hg : OddGirth R k := fun _ _ w => c (walk_map f r w)
  have eq : Fintype.card W = eta k ℓ :=
    le_antisymm ((Fintype.card_le_of_injective f i).trans h.le)
      (eta_le ⟨W,J,R,s,ir,hg,nr,rfl⟩)
  rcases bad with ns | ne
  · exact ns ((Fintype.bijective_iff_injective_and_card f).mpr ⟨i,eq.trans h.symm⟩).2
  · exact Nat.find_min ex ((fewer f i r ne).trans_eq e) ⟨W,J,R,s,ir,hg,nr,eq,rfl⟩

#print axioms quadratic
#print axioms critical_attained
end BFN

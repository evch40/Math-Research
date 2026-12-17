import BFBase

/-! A split into a bipartite complement and parity-coherent vertices yields
a homomorphism to an odd cycle. -/
namespace BFN
variable {V : Type*} {E : V → V → Prop} {ℓ : ℕ}

private theorem pos_inc (x y p : Bool) (h : x ≠ y) : (y == !p) = (x == p) := by
  revert x y p
  decide

private theorem pos_tie (x y p : Bool) (h : x ≠ y) : (y == p) = !(x == p) := by
  revert x y p
  decide

private theorem opposite (d : ℕ) :
    - (d : ZMod (2*d+1)) = d + 1 := by
  have h : (((2*d+1) : ℕ) : ZMod (2*d+1)) = 0 := ZMod.natCast_self _
  push_cast at h
  calc
    _ = ↑d + 1 - ((2 : ZMod (2*d+1)) * ↑d + 1) := by ring
    _ = _ := by rw [h, sub_zero]

/-- A special fibre and a bipartite complement suffice. -/
theorem colour_of_fibre (sym : ∀ ⦃x y⦄, E x y → E y x)
    (hℓ : 0 < ℓ) (T : V → Prop) (b : V → Bool)
    (hb : ∀ ⦃x y⦄, ¬ T x → ¬ T y → E x y → b x ≠ b y)
    (ht : ∀ ⦃n x y⦄, T x → T y → Walk E n x y → n % 2 = 1 → 2*ℓ+1 ≤ n) :
    Chart E ℓ := by
  classical
  let R (x : V) (n : ℕ) := n = ℓ ∨ ∃ t, T t ∧ Walk E n t x
  have ex (x : V) : ∃ n, R x n := ⟨ℓ, Or.inl rfl⟩
  let d (x : V) := Nat.find (ex x)
  have dr (x : V) : R x (d x) := Nat.find_spec (ex x)
  have dm (x : V) {n : ℕ} (p : R x n) : d x ≤ n := Nat.find_min' (ex x) p
  have dc (x : V) : d x ≤ ℓ := dm x (n := ℓ) (Or.inl rfl)
  have nt (x : V) (hx : 0 < d x) : ¬ T x := by
    intro h
    exact (Nat.not_le_of_lt hx) (dm x (.inr ⟨x,h,.nil _⟩))
  have step {x y : V} (h : E x y) : d y ≤ d x + 1 := by
    rcases dr x with e|⟨t,htx,w⟩
    · have := dc y
      omega
    · exact dm y (.inr ⟨t,htx,w.snoc h⟩)
  have equal {x y : V} (h : E x y) (he : d x = d y) : d x = ℓ := by
    rcases dr x with ex'|⟨s,hs,u⟩
    · exact ex'
    rcases dr y with ey'|⟨t,ht',v⟩
    · exact he.trans ey'
    have hw := ht hs ht' ((u.snoc h).append (v.reverse sym)) (by omega)
    have := dc x
    omega
  let pos (x : V) : Bool := b x == decide (d x % 2 = 0)
  let f (x : V) : ZMod (2*ℓ+1) := if pos x then d x else - ↑(d x)
  have inc {x y : V} (h : E x y) (e : d y = d x + 1) :
      f x = f y + 1 ∨ f y = f x + 1 := by
    by_cases hz : d x = 0
    · cases hpy : pos y <;> simp [f, hpy, e, hz]
    have hc := hb (nt x (by omega)) (nt y (by omega)) h
    have hp : pos y = pos x := by
      unfold pos
      have he : (d y % 2 = 0) ↔ ¬d x % 2 = 0 := by omega
      have hd : decide (d y % 2 = 0) = !(decide (d x % 2 = 0)) := by
        by_cases h0 : d x % 2 = 0
        · have hy0 : ¬ d y % 2 = 0 := by omega
          simp [hy0,h0]
        · have hy0 := he.mpr h0
          simp [hy0,h0]
      rw [hd]
      exact pos_inc _ _ _ hc
    cases hpx : pos x
    · left
      simp only [f, hp, hpx, Bool.false_eq_true, ite_false, e, Nat.cast_add, Nat.cast_one]
      ring
    · right
      simp [f, hp, hpx, e]
  refine ⟨f, ?_⟩
  intro x y h
  have hs := step h
  have hs' := step (sym h)
  rcases lt_trichotomy (d x) (d y) with hxy|he|hyx
  · exact inc h (by omega)
  · have hx := equal h he
    have hy : d y = ℓ := he.symm.trans hx
    have hc := hb (nt x (by omega)) (nt y (by omega)) h
    have hp : pos y = !pos x := by
      unfold pos
      rw [he]
      exact pos_tie _ _ _ hc
    cases hpx : pos x
    · left
      simp [f, hp, hpx, hx, hy, opposite]
    · right
      simp [f, hp, hpx, hx, hy, opposite]
  · exact (inc (sym h) (by omega)).symm

/-- A walk observes the bipartition of an induced subgraph
unless it meets its complement. -/
private theorem split_or_parity {b : V → Bool} {S : V → Prop}
    (hb : ∀ ⦃x y⦄, ¬ S x → ¬ S y → E x y → b x ≠ b y)
    {n : ℕ} {x y : V} (p : Walk E n x y) :
    (∃ z, S z ∧ ∃ i j, i+j=n ∧ Walk E i x z ∧ Walk E j z y) ∨
      (b x = b y ↔ n % 2 = 0) := by
  induction p with
  | nil x => right; simp
  | @cons n x y z e w ih =>
    by_cases hx : S x
    · exact .inl ⟨x,hx,0,n+1,by omega,.nil _,.cons e w⟩
    by_cases hy : S y
    · exact .inl ⟨y,hy,1,n,by omega,.single e,w⟩
    rcases ih with ⟨u,hu,i,j,hij,h1,h2⟩|hp
    · exact .inl ⟨u,hu,i+1,j,by omega,.cons e h1,h2⟩
    right
    have h := hb hx hy e
    have hn : b x = b z ↔ b y ≠ b z := by
      generalize b x = a, b y = c, b z = d at h ⊢
      revert a c d
      decide
    rw [hn, ne_eq, hp]
    omega

/-- Parity-consistent short walks on the complement of a bipartite induced graph
give a homomorphism to the required odd cycle. -/
theorem extend (sym : ∀ ⦃x y⦄, E x y → E y x) (hℓ : 0 < ℓ)
    (S : V → Prop) (b c : V → Bool)
    (hb : ∀ ⦃x y⦄, ¬ S x → ¬ S y → E x y → b x ≠ b y)
    (hc : ∀ ⦃n x y⦄, S x → S y → Walk E n x y → n ≤ 2*ℓ → (c x = c y ↔ n % 2 = 0)) :
    Chart E ℓ := by
  classical
  let T (x : V) : Prop :=
    (S x ∧ c x = false) ∨ (¬ S x ∧ b x = false ∧ ∃ u, S u ∧ c u = true ∧ E u x)
  let f (x : V) := if S x then false else b x
  have colour {x : V} (hx : ¬ T x) (hs : S x) : c x = true := by
    cases h : c x
    · exact (hx (.inl ⟨hs,h⟩)).elim
    · rfl
  have mixed {x y : V} (hx : ¬ T x) (hy : ¬ T y) (xs : S x) (ys : ¬ S y)
      (h : E x y) : f x ≠ f y := by
    simp only [f, ite_eq_left xs, ite_eq_right ys]
    exact fun e => hy (.inr ⟨ys,e.symm,x,xs,colour hx xs,h⟩)
  refine colour_of_fibre sym hℓ T f ?_ ?_
  · intro x y hx hy h
    by_cases xs : S x
    · by_cases ys : S y
      · have h1 := (hc xs ys (.single h) (by omega)).mp ((colour hx xs).trans
          (colour hy ys).symm)
        omega
      · exact mixed hx hy xs ys h
    · by_cases ys : S y
      · exact (mixed hy hx ys xs (sym h)).symm
      · simpa [f, xs, ys] using hb xs ys h
  · intro n x y hx hy w hn
    by_contra! hlt
    rcases hx with ⟨xs,cx⟩|⟨_,bx,u,su,cu,ux⟩ <;>
      rcases hy with ⟨ys,cy⟩|⟨_,by',v,sv,cv,vy⟩
    · have h := (hc xs ys w (by omega)).mp (cx.trans cy.symm)
      omega
    · have h := (hc xs sv (w.snoc (sym vy)) (by omega)).mpr (by omega)
      simp [cx, cv] at h
    · have h := (hc su ys (.cons ux w) (by omega)).mpr (by omega)
      simp [cu, cy] at h
    · rcases split_or_parity hb w with ⟨z,sz,i,j,eq,p,q⟩|hp
      · have h1 := hc su sz (.cons ux p) (by omega)
        have h2 := hc sz sv (q.snoc (sym vy)) (by omega)
        rw [cu] at h1
        rw [cv] at h2
        have h3 : (i+1)%2 = 0 ↔ (j+1)%2 = 0 := h1.symm.trans (eq_comm.trans h2)
        omega
      · have := hp.mp (bx.trans by'.symm)
        omega

#print axioms extend
end BFN

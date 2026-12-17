import BFExtend

/-! A shortest inconsistent chain in the signed neighbourhood of a
complementary vertex set supplies a two-sided lower bound in every ball. -/
namespace BFN
variable {V : Type*} {E : V → V → Prop} {S : Finset V}
variable {k ℓ r : ℕ}

/-- A sequence of m walks, each of length at most r. The total
length n separately records the parity seen by the signed constraints. -/
inductive Route (E : V → V → Prop) (S : Finset V) (r : ℕ) :
    ℕ → ℕ → V → V → Prop where
  | nil (x : V) : Route E S r 0 0 x x
  | cons {x y z : V} {d m n : ℕ} (hx : x ∈ S) (hy : y ∈ S)
      (w : Walk E d x y) (hd : d ≤ r) (p : Route E S r m n y z) :
      Route E S r (m+1) (d+n) x z

namespace Route
variable {x y z : V} {d m n i j : ℕ}

theorem single (hx : x ∈ S) (hy : y ∈ S) (w : Walk E d x y) (hd : d ≤ r) :
    Route E S r 1 d x y := by
  simpa only [Nat.add_zero] using (Route.cons hx hy w hd (.nil y))

theorem append (p : Route E S r m n x y) (q : Route E S r i j y z) :
    Route E S r (m+i) (n+j) x z := by
  induction p with
  | nil => simpa using q
  | cons hx hy w hd _ ih =>
    rw [Nat.succ_add, Nat.add_assoc]
    exact .cons hx hy w hd (ih q)

theorem reverse (p : Route E S r m n x y) (sym : ∀ ⦃u v⦄, E u v → E v u) :
    Route E S r m n y x := by
  induction p with
  | nil => exact .nil _
  | @cons x y z d m n hx hy w hd _ ih =>
    rw [Nat.add_comm d n]
    exact ih.append (.single hy hx (w.reverse sym) hd)

theorem bound (p : Route E S r m n x y) : n ≤ m*r := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons hx hy w hd _ ih =>
    rw [Nat.succ_mul]
    omega

theorem walk (p : Route E S r m n x y) : Walk E n x y := by
  induction p with
  | nil => exact .nil _
  | cons _ _ w _ _ ih => exact w.append ih

theorem starts (p : Route E S r m n x y) (hm : 0 < m) : x ∈ S := by
  cases p with
  | nil => omega
  | cons hx => exact hx

private theorem pick_equal {p q : V → Prop} (hp : ∃ x, p x) (hq : ∃ x, q x)
    (eq : p = q) : Classical.choose hp = Classical.choose hq := by
  subst q
  rfl

/-- Vertex parities are well-defined unless there is a closed chain
with odd total length. -/
theorem labels (sym : ∀ ⦃x y⦄, E x y → E y x)
    (he : ∀ ⦃m n x⦄, Route E S r m n x x → n%2 = 0) :
    ∃ c : V → Bool, ∀ ⦃d x y⦄, x ∈ S → y ∈ S → Walk E d x y →
      d ≤ r → (c x = c y ↔ d%2 = 0) := by
  classical
  let rel (x y : V) := ∃ m n, Route E S r m n x y
  have ex (x : V) : ∃ y, rel x y := ⟨x,0,0,.nil _⟩
  let a (x : V) := Classical.choose (ex x)
  have reach (x : V) : ∃ m n, Route E S r m n x (a x) := Classical.choose_spec (ex x)
  let M (x : V) := Classical.choose (reach x)
  have re (x : V) : ∃ n, Route E S r (M x) n x (a x) := Classical.choose_spec (reach x)
  let N (x : V) := Classical.choose (re x)
  have R (x : V) : Route E S r (M x) (N x) x (a x) := Classical.choose_spec (re x)
  refine ⟨fun x => decide (N x % 2 = 0), ?_⟩
  intro d x y hx hy w hd
  have p := single hx hy w hd
  have eq : a x = a y := by
    apply pick_equal (ex x) (ex y)
    funext z
    apply propext
    constructor
    · rintro ⟨m,n,h⟩
      exact ⟨_,_,(p.reverse sym).append h⟩
    · rintro ⟨m,n,h⟩
      exact ⟨_,_,p.append h⟩
  have h := R y
  rw [← eq] at h
  have hn := he ((p.append h).append ((R x).reverse sym))
  simp only [decide_eq_decide]
  omega

/-- Keep a common sequence of break points so that every contiguous
subchain has a known length. -/
theorem sequence (p : Route E S r m n x y) :
    ∃ f : ℕ → V, ∃ D : ℕ → ℕ, f 0 = x ∧ f m = y ∧ D 0 = 0 ∧ D m = n ∧
      ∀ i j, i ≤ j → j ≤ m →
        ∃ s, Route E S r (j-i) s (f i) (f j) ∧ D i + s = D j := by
  induction p with
  | nil x =>
    refine ⟨fun _ => x, fun _ => 0,rfl,rfl,rfl,rfl,?_⟩
    intro i j h1 h2
    have hm : j-i = 0 := by omega
    rw [hm]
    exact ⟨0,.nil _,rfl⟩
  | @cons x y z d m n hx hy w hd _ ih =>
    obtain ⟨f,D,fx,fy,d0,dm,g⟩ := ih
    let f' : ℕ → V := fun i => match i with
      | 0 => x
      | i+1 => f i
    let D' : ℕ → ℕ := fun i => match i with
      | 0 => 0
      | i+1 => d+D i
    refine ⟨f',D',rfl,fy,rfl,congrArg (d+·) dm,?_⟩
    intro i j h1 h2
    cases j with
    | zero =>
      have : i = 0 := by omega
      subst i
      exact ⟨0,.nil _,rfl⟩
    | succ j =>
      cases i with
      | zero =>
        obtain ⟨s,q,hs⟩ := g 0 j (by omega) (by omega)
        rw [fx,Nat.sub_zero] at q
        refine ⟨d+s,.cons hx hy w hd q,?_⟩
        change 0 + (d+s) = d+D j
        omega
      | succ i =>
        obtain ⟨s,q,hs⟩ := g i j (by omega) (by omega)
        rw [Nat.succ_sub_succ_eq_sub]
        refine ⟨s,q,?_⟩
        change d+D i+s=d+D j
        omega

end Route

/-- The complement of any induced bipartite subgraph contains a long
inconsistent chain. In a ball about one of its vertices, use both directions
of the chain; the two portions do not yet overlap at radius less than k. -/
theorem chain [Fintype V] [DecidableEq V]
    (sym : ∀ ⦃x y⦄, E x y → E y x) (hℓ : 0 < ℓ) (S : Finset V) (b : V → Bool)
    (hb : ∀ ⦃x y⦄, x ∉ S → y ∉ S → E x y → b x ≠ b y)
    (hg : OddGirth E k) (hn : ¬ Chart E ℓ) :
    2*k+1 ≤ S.card * (2*ℓ) ∧
      ∃ x : V, ∀ j : ℕ, j < k → ∃ U : Finset V, U ⊆ S ∧
        2*(j/(2*ℓ))+1 ≤ U.card ∧ ∀ v ∈ U, ∃ n ≤ j, Walk E n x v := by
  classical
  let r := 2*ℓ
  have hr : 0 < r := by dsimp [r]; omega
  let P (m : ℕ) := ∃ n x, Route E S r m n x x ∧ n%2 = 1
  have ex : ∃ m, P m := by
    by_contra h
    have he : ∀ ⦃m n x⦄, Route E S r m n x x → n%2 = 0 := by
      intro m n x p
      by_contra hp
      exact h ⟨m,n,x,p,by omega⟩
    obtain ⟨c,hc⟩ := Route.labels sym he
    exact hn (extend sym hℓ (fun x => x ∈ S) b c hb hc)
  let m := Nat.find ex
  obtain ⟨n,x,w,hw⟩ : P m := Nat.find_spec ex
  have hp : 2*k+1 ≤ m*r := (hg w.walk hw).trans w.bound
  have min {q s : ℕ} {v : V} (a : Route E S r q s v v) (hlt : q < m) : s%2 = 0 := by
    by_contra hs
    exact Nat.find_min ex hlt ⟨s,v,a,by omega⟩
  obtain ⟨f,D,h0,hm,d0,dm,g⟩ := w.sequence
  have mem {i : ℕ} (hi : i < m) : f i ∈ S := by
    obtain ⟨s,p,_⟩ := g i (i+1) (by omega) hi
    exact p.starts (by omega)
  have distinct {i j : ℕ} (hij : i < j) (hj : j < m) (eq : f i = f j) : False := by
    obtain ⟨s,p,hs⟩ := g 0 i (by omega) (by omega)
    obtain ⟨u,q,hu⟩ := g i j (by omega) (by omega)
    obtain ⟨v,t,hv⟩ := g j m (by omega) (by omega)
    rw [eq] at p q
    rw [h0] at p
    rw [hm] at t
    have a := min q (by omega)
    have a' := min (p.append t) (by omega)
    omega
  have inj {i j : ℕ} (hi : i < m) (hj : j < m) (eq : f i = f j) : i = j := by
    rcases lt_trichotomy i j with lt|e|gt
    · exact (distinct lt hj eq).elim
    · exact e
    · exact (distinct gt hi eq.symm).elim
  have card : m ≤ S.card := by
    have hsub : (Finset.range m).image f ⊆ S := by
      intro v hv
      obtain ⟨i,h,i'⟩ := Finset.mem_image.mp hv
      exact i' ▸ mem (Finset.mem_range.mp h)
    have h := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn,Finset.card_range] at h
    · exact h
    · exact fun i hi j hj eq => inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) eq
  refine ⟨hp.trans (Nat.mul_le_mul_right r card),x,?_⟩
  intro j hj
  let q := j/r
  have hq : q*r ≤ j := Nat.div_mul_le_self j r
  have hmq : 2*q < m := by
    by_contra! h
    have h' := Nat.mul_le_mul_right r h
    rw [Nat.mul_assoc] at h'
    omega
  let a (i : ℕ) := if i ≤ q then i else i+m-(2*q+1)
  have lt {i : ℕ} (hi : i < 2*q+1) : a i < m := by
    unfold a
    split <;> omega
  let U := (Finset.range (2*q+1)).image (fun i => f (a i))
  refine ⟨U,?_,?_,?_⟩
  · intro v hv
    obtain ⟨i,h,i'⟩ := Finset.mem_image.mp hv
    exact i' ▸ mem (lt (Finset.mem_range.mp h))
  · have he : U.card = 2*q+1 := by
      unfold U
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j' hj' eq
      have ei := Finset.mem_range.mp hi
      have ej := Finset.mem_range.mp hj'
      have e := inj (lt ei) (lt ej) eq
      unfold a at e
      split at e <;> split at e <;> omega
    exact le_of_eq he.symm
  · intro v hv
    obtain ⟨i,h,i'⟩ := Finset.mem_image.mp hv
    subst v
    have hi := Finset.mem_range.mp h
    have hm' := lt hi
    by_cases hq' : a i ≤ q
    · obtain ⟨s,p,_⟩ := g 0 (a i) (by omega) (by omega)
      rw [h0,Nat.sub_zero] at p
      exact ⟨s,p.bound.trans ((Nat.mul_le_mul_right r hq').trans hq),p.walk⟩
    · obtain ⟨s,p,_⟩ := g (a i) m (by omega) (by omega)
      rw [hm] at p
      have hq'' : m - a i ≤ q := by
        unfold a at *
        split at hq' <;> split <;> omega
      exact ⟨s,p.bound.trans ((Nat.mul_le_mul_right r hq'').trans hq),p.walk.reverse sym⟩

#print axioms chain
end BFN

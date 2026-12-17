import BFCycle
import BFTree

/-! Lifting attachment data from an odd cycle to its two-fold cover. -/
namespace BFN.Pin

variable {V : Type*} {E : V → V → Prop} {H : Finset V} {k : ℕ}

private theorem outside_walk {x y : {v // v ∈ H}} {n : ℕ}
    (w : Walk (Inside E H) n x y) : Walk E n x.val y.val := by
  induction w with
  | nil => exact .nil _
  | cons h _ ih => exact .cons h ih

/-- On fewer vertices than the odd girth every connected pair has
a prescribed distance parity. -/
theorem bits {W : Type*} [Fintype W] {R : W → W → Prop}
    (sym : ∀ ⦃x y⦄, R x y → R y x)
    (size : Fintype.card W < 2*k+1) (og : OddGirth R k) :
    ∃ b : W → Bool, ∀ ⦃n x y⦄, Walk R n x y → (b x = b y ↔ n%2=0) := by
  classical
  have he : ∀ ⦃m n x⦄, Route R Finset.univ 1 m n x x → n%2 = 0 := by
    intro m n x w
    by_contra bad
    let P (t : ℕ) := ∃ u y, Route R Finset.univ 1 t u y y ∧ u%2=1
    have ex : ∃ t, P t := ⟨m,n,x,w,by omega⟩
    let q := Nat.find ex
    obtain ⟨u,y,v,odd⟩ : P q := Nat.find_spec ex
    have l : 2*k+1 ≤ q*1 := (og v.walk odd).trans v.bound
    have min {a b : ℕ} {z : W} (p : Route R Finset.univ 1 a b z z)
        (hlt : a < q) : b%2=0 := by
      by_contra hs
      exact Nat.find_min ex hlt ⟨b,z,p,by omega⟩
    obtain ⟨f,D,h0,hm,d0,dm,g⟩ := v.sequence
    have distinct {i j : ℕ} (hij : i < j) (hj : j < q) (eq : f i = f j) : False := by
      obtain ⟨s,p,hs⟩ := g 0 i (by omega) (by omega)
      obtain ⟨t,r,ht⟩ := g i j (by omega) (by omega)
      obtain ⟨e,a,ha⟩ := g j q (by omega) (by omega)
      rw [eq] at p r
      rw [h0] at p
      rw [hm] at a
      have h := min r (by omega)
      have h' := min (p.append a) (by omega)
      omega
    have inj : Function.Injective (fun i : Fin q => f i.val) := by
      intro i j eq
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with lt|e|gt
      · exact (distinct lt j.isLt eq).elim
      · exact e
      · exact (distinct gt i.isLt eq.symm).elim
    have card := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_fin] at card
    omega
  obtain ⟨b,c⟩ := Route.labels sym he
  refine ⟨b,?_⟩
  intro n x y w
  induction w with
  | nil => simp
  | @cons n x y z e _ ih =>
    have h := c (Finset.mem_univ x) (Finset.mem_univ y) (Walk.single e) le_rfl
    have ne : b x ≠ b y := fun eq => (by decide : ¬1%2=0) (h.mp eq)
    have h' : b x = b z ↔ b y ≠ b z := by
      cases a : b x <;> cases d : b y <;> cases e' : b z <;> simp_all
    rw [h',Ne,ih]
    omega

variable {g : ℕ} {c : ZMod g → V}
abbrev U (H : Finset V) := {v // v ∈ H}

def Tag (E : V → V → Prop) (c : ZMod g → V) (b : U H → Bool) (x : U H) (i : ℕ) :=
  E x.val (c i) ∧ (b x = true ↔ i%2=1)

theorem tag_shift {b : U H → Bool} {x : U H} {i : ℕ}
    (t : Tag E c b x i) : Tag E c b x (i+2*g) := by
  constructor
  · simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero] using t.1
  · rw [t.2]
    omega

theorem span {c : ZMod (2*k+1) → V} {b : U H → Bool}
    (sym : ∀ ⦃x y⦄, E x y → E y x)
    (og : OddGirth E k) (step : ∀ i, E (c i) (c (i+1)))
    (bits : ∀ ⦃n x y⦄, Walk (Inside E H) n x y → (b x = b y ↔ n%2=0))
    {x y : U H} {i j n : ℕ} (p : Walk (Inside E H) n x y)
    (tx : Tag E c b x i) (ty : Tag E c b y j)
    (a : i ≤ j) (l : j-i ≤ 2*k+1) : j-i ≤ n+2 := by
  let t := 2*k+1-(j-i)
  have eq : j+t = i+(2*k+1) := by unfold t; omega
  have cast : (j : ZMod (2*k+1)) + t = ↑i := by
    rw [← Nat.cast_add,eq,Nat.cast_add,ZMod.natCast_self,add_zero]
  have w := around c step (j:ZMod (2*k+1)) t
  rw [cast] at w
  have w' := ((outside_walk p).snoc ty.1).append (w.snoc (sym tx.1))
  have hp : (n+1+(t+1))%2 = 1 := by
    have u := bits p
    have e := tx.2
    have f := ty.2
    cases s : b x <;> cases d : b y <;> simp [s,d] at u e f <;> omega
  have := og w' hp
  omega

theorem no_antipode {c : ZMod (2*k+1) → V} {b : U H → Bool}
    (sym : ∀ ⦃x y⦄, E x y → E y x)
    (og : OddGirth E k) (step : ∀ i, E (c i) (c (i+1)))
    (bits : ∀ ⦃n x y⦄, Walk (Inside E H) n x y → (b x = b y ↔ n%2=0))
    (size : H.card≤2*k+1-2)
    {x y : U H} {i j : ℕ} (p : ∃ n, Walk (Inside E H) n x y)
    (tx : Tag E c b x i) (ty : Tag E c b y j) : j ≠ i+(2*k+1) := by
  intro e
  obtain ⟨z,a,d,f,u,v,_,h⟩ :=
    tripod (R:=Inside E H) (fun _ _ e => sym e) x y y p p
  rw [Fintype.card_coe] at h
  have := span sym og step bits ((u.reverse (fun _ _ r => sym r)).append v) tx ty
    (by omega) (by omega)
  omega

def Seen (E : V → V → Prop) (c : ZMod g → V) (b : U H → Bool) (w : U H) (i : ℕ) :=
  i<2*g ∧ ∃ x : U H, Tag E c b x i ∧ ∃ n, Walk (Inside E H) n w x

def band (j i g : ℕ) := if i ≤ j then i+2*g else i

theorem band_tag {b : U H → Bool} {x : U H} {i : ℕ} (j : ℕ)
    (tx : Tag E c b x i) : Tag E c b x (band j i g) := by
  unfold band
  split
  · exact tag_shift tx
  · exact tx

/-- A non-winding set fits one interval of width at most g. The cut is
placed just after the last mark below the antipode of the least mark. -/
theorem cut {P : ℕ → Prop} (hg : 0<g) (cap : ∀ i, P i → i<2*g)
    (anti : ∀ i j, P i → P j → j ≠ i+g)
    (tri : ∀ i j d, P i → P j → P d → i<j → j<d →
      j-i<g → d-j<g → 2*g+i-d<g → False) :
    ∃ j, ∀ u v, P u → P v → band j u g ≤ band j v g + g := by
  classical
  by_cases h : ∃ i, P i
  · let i := Nat.find h
    have ip : P i := Nat.find_spec h
    have low {u} (p : P u) : i≤u := Nat.find_min' h p
    let S := (Finset.range (i+g)).filter P
    have mem {u} (p : P u) (l : u < i+g) : u∈S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l,p⟩
    have nz : S.Nonempty := ⟨i,mem ip (by omega)⟩
    let j := S.max' nz
    have jp : P j := (Finset.mem_filter.mp (S.max'_mem nz)).2
    have jl : j < i+g := Finset.mem_range.mp (Finset.mem_filter.mp (S.max'_mem nz)).1
    have gap {d} (p : P d) (t : j<d) : j+g≤d := by
      have q : i+g≤d := by
        by_contra! l
        exact (not_le.mpr t) (S.le_max' _ (mem p l))
      have a := anti i d ip p
      have z := low jp
      by_contra! e
      exact tri i j d ip jp p (by omega) t (by omega) (by omega) (by omega)
    refine ⟨j, fun u v hu hv => ?_⟩
    have l := low hu
    have r := low hv
    have t := cap u hu
    have t' := cap v hv
    unfold band
    split
    · split
      · omega
      · have := gap hv (by omega)
        omega
    · split
      · omega
      · have := gap hv (by omega)
        omega
  · exact ⟨0, fun i _ p => (h ⟨i,p⟩).elim⟩

end BFN.Pin

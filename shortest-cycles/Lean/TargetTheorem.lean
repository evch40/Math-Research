import Profile
import KWalk
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Nat

/-! The bounded-degree target, and the passage from walks to simple cycles. -/

open Shortest Finset
namespace Targets
variable {V : Type*} {E R : V → V → Prop} {m r n d : ℕ}

private theorem first_step {x y : V} (p : Walk E (n+1) x y) :
    ∃ z, E x z ∧ Walk E n z y := by
  obtain ⟨w,rfl,rfl,h⟩ := p
  exact ⟨w 1,h 0 (by omega),fun i => w (i+1),rfl,rfl,fun i hi => h (i+1) (by omega)⟩

private theorem concat {x y z : V} (p : Walk E n x y) (q : Walk E m y z) :
    Walk E (n+m) x z := by
  obtain ⟨f,rfl,rfl,hf⟩ := p
  obtain ⟨g,start,rfl,hg⟩ := q
  let u := fun i => if i ≤ n then f i else g (i-n)
  have l (i) (h : i ≤ n) : u i = f i := ite_eq_left h
  have t (i) (h : n ≤ i) : u i = g (i-n) := by
    rcases eq_or_lt_of_le h with rfl|b
    · rw [l _ le_rfl,Nat.sub_self,start]
    · exact ite_eq_right (not_le.mpr b)
  refine ⟨u,l 0 (by omega),?_,?_⟩
  · rw [t _ (by omega),Nat.add_sub_cancel_left]
  · intro i hi
    by_cases h : i < n
    · rw [l _ h.le,l _ h]
      exact hf i h
    · rw [t _ (by omega),t _ (by omega),show i+1-n = (i-n)+1 by omega]
      exact hg _ (by omega)

private theorem single {x y : V} (h : E x y) : Walk E 1 x y := by
  refine ⟨fun i => if i=0 then x else y,rfl,rfl,?_⟩
  intro i hi
  rw [show i = 0 by omega]
  exact h

private theorem reverse_walk {x y : V} (es : ∀ x y, E x y → E y x)
    (p : Walk E n x y) : Walk E n y x := by
  obtain ⟨f,rfl,rfl,hf⟩ := p
  refine ⟨fun i => f (n-i), by simp, by simp, ?_⟩
  intro i hi
  have e := es _ _ (hf (n-(i+1)) (by omega))
  rw [show n-(i+1)+1 = n-i by omega] at e
  exact e

private theorem length_bad (hr : 1 ≤ r) (o : Orientation E R) {x y : V}
    (p : Bad E R r x y) : Walk E (2*r+1) x y := by
  obtain ⟨q,s,t,z,a,b,h,xq,qs,st,tz,zy⟩ := p
  have arc : ∀ {u v}, R u v → Walk E 1 u v := fun {_ _} e =>
    single ((o.cover _ _).mpr (.inl e))
  rw [show 2*r+1 = 1+2*a+1+1+2*b by omega]
  exact concat (concat (concat (concat (arc xq) qs) (arc st)) (arc tz)) zy

def DegreeLE (E : V → V → Prop) (d : ℕ) : Prop :=
  ∀ x, ∃ N : Finset V, N.card ≤ d ∧ ∀ y, E x y → y ∈ N

private theorem level_count (deg : DegreeLE E d) (n : ℕ) (x : V) :
    ∃ N : Finset V, N.card ≤ d^n ∧ ∀ y, Walk E n x y → y ∈ N := by
  classical
  induction n generalizing x with
  | zero =>
    refine ⟨{x},by simp,?_⟩
    rintro y ⟨_,rfl,rfl,_⟩
    exact mem_singleton_self _
  | succ n ih =>
    obtain ⟨N,size,joins⟩ := deg x
    choose A k h using ih
    refine ⟨N.biUnion A,?_,?_⟩
    · calc
        _ ≤ ∑ a ∈ N, (A a).card := card_biUnion_le
        _ ≤ ∑ _a ∈ N, d^n := sum_le_sum fun a _ => k a
        _ = N.card * d^n := by rw [sum_const]; rfl
        _ ≤ d * d^n := Nat.mul_le_mul_right _ size
        _ = _ := by rw [pow_succ']
    · intro y p
      obtain ⟨u,e,q⟩ := first_step p
      exact mem_biUnion.mpr ⟨u,joins u e,h u y q⟩

def radiusSize (d g : ℕ) := ∑ i ∈ range g, d^(i+1)

def Nearby (E : V → V → Prop) (g : ℕ) (x y : V) :=
  ∃ i < g, Walk E (i+1) x y

theorem nearby_count (deg : DegreeLE E d) (g : ℕ) :
    DegreeLE (Nearby E g) (radiusSize d g) := by
  classical
  intro x
  choose A k h using (fun i => level_count deg (i+1) x)
  refine ⟨(range g).biUnion A,card_biUnion_le.trans (sum_le_sum (fun i _ => k i)),?_⟩
  rintro y ⟨i,hi,p⟩
  exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,h i y p⟩

private theorem greedy [Fintype V] (deg : DegreeLE E d)
    (es : ∀ x y, E x y → E y x) :
    ∃ c : V → Fin (d+1), ∀ x y, E x y → x ≠ y → c x ≠ c y := by
  classical
  have build (U : Finset V) :
      ∃ c : V → Fin (d+1), ∀ x ∈ U, ∀ y ∈ U, E x y → x ≠ y → c x ≠ c y := by
    induction U using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,by simp⟩
    | @insert a U ha ih =>
      obtain ⟨c,p⟩ := ih
      obtain ⟨N,k,h⟩ := deg a
      have hcard : (N.image c).card < (univ : Finset (Fin (d+1))).card := by
        rw [card_univ,Fintype.card_fin]
        exact Nat.lt_succ_of_le (card_image_le.trans k)
      obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card hcard
      have fresh : ∀ y, E a y → b ≠ c y := by
        intro y e eq
        exact hb (mem_image.mpr ⟨y,h y e,eq.symm⟩)
      refine ⟨fun x => if x=a then b else c x,?_⟩
      intro x hx y hy e ne
      rcases mem_insert.mp hx with rfl|x'
      · simpa only [ite_true,ite_eq_right (Ne.symm ne)] using fresh y e
      · have nx : x ≠ a := fun eq => ha (eq ▸ x')
        rcases mem_insert.mp hy with rfl|y'
        · simpa only [ite_true,ite_eq_right nx] using (fresh x (es _ _ e)).symm
        · have ny : y ≠ a := fun eq => ha (eq ▸ y')
          simpa only [ite_eq_right nx,ite_eq_right ny] using p _ x' _ y' e ne
  obtain ⟨c,hc⟩ := build univ
  exact ⟨c,fun x y => hc x (mem_univ x) y (mem_univ y)⟩

/-- A single finite target for every fixed odd girth and maximum degree. -/
theorem bounded [Fintype V] (hr : 1 ≤ r) (he : ∀ x, ¬ E x x)
    (es : ∀ x y, E x y → E y x) (deg : DegreeLE E d) :
    Admits E r ↔ Maps E r (radiusSize d (2*r+1) + 1) := by
  constructor
  · rintro ⟨short,R,o,alt⟩
    have sym : ∀ x y, Nearby E (2*r+1) x y → Nearby E (2*r+1) y x := by
      rintro x y ⟨i,h,p⟩
      exact ⟨i,h,reverse_walk es p⟩
    obtain ⟨c,p⟩ := greedy (nearby_count deg (2*r+1)) sym
    refine maps_of_colors hr o c ⟨?_,?_⟩
    · intro x y w
      apply p x y ⟨2*r-2,by omega,by rwa [show 2*r-2+1 = 2*r-1 by omega]⟩
      exact fun e => short y (e ▸ w)
    · intro x y w
      apply p x y ⟨2*r,by omega,length_bad hr o w⟩
      exact fun e => (no_bad_iff o hr).mpr alt y (e ▸ w)
  · intro h
    obtain ⟨R,o,c,hc⟩ := (profile_iff hr he es).mp h
    exact ⟨fun x p => hc.1 x x p rfl,R,o,(no_bad_iff o hr).mp
      (fun x p => hc.2 x x p rfl)⟩

/-- A closed traversal with distinct vertices before the last step. -/
def Cycle (E : V → V → Prop) (n : ℕ) (f : ℕ → V) : Prop :=
  Closed E n f ∧ ∀ i < n, ∀ j < n, f i = f j → i = j

/-- Odd girth at least g and one orientation making every simple
g-cycle alternating, with g = 2r+1. -/
def Orientable (E : V → V → Prop) (r : ℕ) : Prop :=
  (∀ n, n%2 = 1 → ∀ f, Cycle E n f → 2*r+1 ≤ n) ∧
    ∃ R, Orientation E R ∧ ∀ f, Cycle E (2*r+1) f → Alternates R (2*r+1) f

private theorem extend_closed (es : ∀ x y, E x y → E y x)
    {f : ℕ → V} (h : Closed E n f) (pos : 0 < n) (k : ℕ) :
    Walk E (n+2*k) (f 0) (f 0) := by
  have e := h.1 0 pos
  induction k with
  | zero => exact ⟨f,rfl,h.2,h.1⟩
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact concat ih (concat (single e) (single (es _ _ e)))

private theorem least_simple
    (girth : ∀ n, n%2 = 1 → ∀ f, Cycle E n f → 2*r+1 ≤ n)
    (odd : n%2 = 1) {f : ℕ → V} (h : Closed E n f) :
    2*r+1 ≤ n := by
  classical
  have has : ∃ m, m%2 = 1 ∧ ∃ u, Closed E m u := ⟨n,odd,f,h⟩
  obtain ⟨a,u,b⟩ := Nat.find_spec has
  have m : MinimumOdd E (Nat.find has) u :=
    ⟨a,b,fun i e w c => Nat.find_min' has ⟨e,w,c⟩⟩
  exact le_trans (girth _ a u ⟨b,m.injective⟩) (m.2.2 _ odd f h)

theorem cycles_iff (hr : 1 ≤ r) (es : ∀ x y, E x y → E y x) :
    Orientable E r ↔ Admits E r := by
  constructor
  · rintro ⟨girth,R,o,h⟩
    constructor
    · rintro x ⟨f,a,b,p⟩
      have := least_simple girth (n:=2*r-1) (f:=f) (by omega) ⟨p,b.trans a.symm⟩
      omega
    · refine ⟨R,o,?_⟩
      intro f hf p
      have m : MinimumOdd E (2*r+1) f :=
        ⟨by omega,⟨p,hf⟩,fun _ odd _ c => least_simple girth odd c⟩
      exact h f ⟨⟨p,hf⟩,m.injective⟩
  · rintro ⟨short,R,o,h⟩
    refine ⟨?_,R,o,fun f hf => h f hf.1.2 hf.1.1⟩
    intro i odd f p
    by_contra b
    have w := extend_closed es p.1 (by omega) ((2*r-1-i)/2)
    rw [show i+2*((2*r-1-i)/2)=2*r-1 by omega] at w
    exact short _ w

/-- Universal target theorem for finite simple graphs, without an
a priori girth hypothesis. -/
theorem graph_theorem [Fintype V] (hr : 1 ≤ r) (he : ∀ x, ¬ E x x)
    (es : ∀ x y, E x y → E y x) :
    Orientable E r ↔ ∃ m, 1 ≤ m ∧ Maps E r m := by
  rw [cycles_iff hr es]
  constructor
  · intro h
    obtain ⟨m,p,_,f⟩ := (universal hr he es).mp h
    exact ⟨m,p,f⟩
  · rintro ⟨m,_,h⟩
    obtain ⟨R,o,c,hc⟩ := (profile_iff hr he es).mp h
    exact ⟨fun x p => hc.1 x x p rfl,R,o,(no_bad_iff o hr).mp
      (fun x p => hc.2 x x p rfl)⟩

theorem degree_theorem [Fintype V] (hr : 1 ≤ r) (he : ∀ x, ¬ E x x)
    (es : ∀ x y, E x y → E y x) (deg : DegreeLE E d) :
    Orientable E r ↔ Maps E r (radiusSize d (2*r+1) + 1) :=
  (cycles_iff hr es).trans (bounded hr he es deg)

#print axioms graph_theorem
#print axioms degree_theorem
end Targets

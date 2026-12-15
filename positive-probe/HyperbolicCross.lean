import Std

/-!
# Finite determination from a three-dimensional hyperbolic cross

A matrix has factor rank at most L if it is the sum of L outer products.
We prove a finite determination result for sequences on N^3 whose
multivariate Hankel matrix has factor rank at most L. In particular,
two exponential sums of at most M terms that agree on the hyperbolic
cross with parameter 2M agree everywhere.

This file is self-contained over Lean's standard library. The scalar
type is any field in the sense of Lean.Grind.Field. No analytic Fourier
or node-identification theorem is assumed or claimed here.
-/

open Lean.Grind

namespace HyperbolicCross

structure Index where
  x : Nat
  y : Nat
  z : Nat
deriving DecidableEq, Repr

def plus (a b : Index) : Index := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩

def gap (a b : Index) : Index := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩

def earlier (a b : Index) : Prop :=
  a.x < b.x ∨ (a.x = b.x ∧ (a.y < b.y ∨ (a.y = b.y ∧ a.z < b.z)))

def volume (a : Index) : Nat := (a.x + 1) * (a.y + 1) * (a.z + 1)

private theorem leastNat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n,pn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ m, m < n ∧ P m
    · obtain ⟨m,lt,pm⟩ := h
      exact ih m lt pm
    · exact ⟨n,pn, fun m pm => Nat.le_of_not_lt fun lt => h ⟨m,lt,pm⟩⟩

private theorem firstIndex (P : Index → Prop) (h : ∃ i, P i) :
    ∃ a, P a ∧ ∀ i, earlier i a → ¬ P i := by
  obtain ⟨⟨x₀,y₀,z₀⟩, h₀⟩ := h
  obtain ⟨x,hx,lx⟩ := leastNat (fun x => ∃ y z, P ⟨x,y,z⟩)
    ⟨x₀,y₀,z₀,h₀⟩
  obtain ⟨y,hy,ly⟩ := leastNat (fun y => ∃ z, P ⟨x,y,z⟩) hx
  obtain ⟨z,hz,lz⟩ := leastNat (fun z => P ⟨x,y,z⟩) hy
  refine ⟨⟨x,y,z⟩,hz,?_⟩
  rintro ⟨i,j,k⟩ hlt hp
  simp only [earlier] at hlt
  rcases hlt with hi | ⟨rfl, hj | ⟨rfl,hk⟩⟩
  · exact Nat.not_le_of_lt hi (lx i ⟨j,k,hp⟩)
  · exact Nat.not_le_of_lt hj (ly j ⟨k,hp⟩)
  · exact Nat.not_le_of_lt hk (lz k hp)

private theorem dichotomy {a b : Index} (hne : a ≠ b) :
    earlier a b ∨ earlier b a := by
  cases a; cases b
  simp only [Ne, Index.mk.injEq, earlier] at *
  omega

def box (a : Index) : List Index :=
  (List.range (a.x+1)).flatMap fun i =>
    (List.range (a.y+1)).flatMap fun j =>
      (List.range (a.z+1)).map fun k => ⟨i,j,k⟩

private theorem box_volume (a : Index) : (box a).length = volume a := by
  simp only [box, List.length_flatMap, List.length_map, List.length_range]
  change (List.map (Function.const Nat
    ((List.map (Function.const Nat (a.z+1)) (List.range (a.y+1))).sum))
    (List.range (a.x+1))).sum = _
  simp only [List.map_const, List.sum_replicate_nat, List.length_range,
    volume, Nat.mul_assoc]

private theorem box_nodup (a : Index) : (box a).Nodup := by
  unfold box List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_flatMap]
    constructor
    · intro j _
      rw [List.pairwise_map]
      apply List.Pairwise.imp _ List.nodup_range
      intro k l h e
      exact h (Index.mk.inj e).2.2
    · apply List.Pairwise.imp _ List.nodup_range
      intro j k h v hv w hw e
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw
      exact h (Index.mk.inj e).2.1
  · apply List.Pairwise.imp _ List.nodup_range
    intro i j h v hv w hw e
    obtain ⟨_,_,hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨_,_,hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw
    exact h (Index.mk.inj e).1

private theorem box_bound {i a : Index} (hi : i ∈ box a) :
    i.x ≤ a.x ∧ i.y ≤ a.y ∧ i.z ≤ a.z := by
  obtain ⟨x,hx,hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨y,hy,hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
  simp only [List.mem_range] at hx hy hz
  exact ⟨Nat.le_of_lt_succ hx, Nat.le_of_lt_succ hy, Nat.le_of_lt_succ hz⟩

variable {K : Type} [Field K]

/-- Factor rank at most n: the matrix is a sum of n outer products.
Zero factors are permitted. Both axes are indexed by triples of naturals. -/
def FactorRank : Nat → (Index → Index → K) → Prop
  | 0, H => ∀ i j, H i j = 0
  | n+1, H => ∃ (f g : Index → K) (R : Index → Index → K),
      (∀ i j, H i j = f i * g j + R i j) ∧ FactorRank n R

def hankel (u : Index → K) (i j : Index) := u (plus i j)

/-- Row subtraction does not increase factor rank. -/
private theorem rowSubtract {n : Nat} {H : Index → Index → K} (hr : FactorRank n H)
    (p : Index) (c : Index → K) :
    FactorRank n (fun i j => H i j - c i * H p j) := by
  induction n generalizing H with
  | zero =>
    rw [FactorRank] at hr ⊢
    intro i j
    rw [hr i j,hr p j]
    grind
  | succ n ih =>
    rw [FactorRank] at hr ⊢
    obtain ⟨f,g,R,h,hr⟩ := hr
    refine ⟨fun i => f i - c i * f p, g, _, ?_, ih hr⟩
    intro i j
    rw [h i j,h p j]
    grind

/-- A triangular minor with a nonzero diagonal bounds the rank below.
Eliminate the first rank-one term using its earliest nonzero row. -/
private theorem triangular {n : Nat} {H : Index → Index → K}
    (hr : FactorRank n H) (s : List Index) (col : Index → Index)
    (nd : s.Nodup)
    (diag : ∀ i ∈ s, H i (col i) ≠ 0)
    (tri : ∀ i ∈ s, ∀ j ∈ s, earlier i j → H i (col j) = 0) :
    s.length ≤ n := by
  induction n generalizing H s with
  | zero =>
    rw [FactorRank] at hr
    cases s with
    | nil => exact Nat.le_refl _
    | cons i rest => exact False.elim (diag i (by simp) (hr i _))
  | succ n ih =>
    rw [FactorRank] at hr
    obtain ⟨f,g,R,h,hr⟩ := hr
    by_cases hp : ∃ p, p ∈ s ∧ f p ≠ 0
    · obtain ⟨p,⟨pm,pn⟩,first⟩ := firstIndex _ hp
      let c : Index → K := fun i => f i * (f p)⁻¹
      let T : Index → Index → K := fun i j => H i j - c i * H p j
      have rt : FactorRank n T := by
        have eq : T = (fun i j => R i j - c i * R p j) := by
          funext i j
          unfold T c
          rw [h i j,h p j]
          have hinv := Field.mul_inv_cancel pn
          grind
        rw [eq]
        exact rowSubtract hr p c
      have reduced : (s.erase p).length ≤ n := by
        refine ih rt (s.erase p) (nd.erase p) ?_ ?_
        · intro i im
          have ins : i ∈ s := List.mem_of_mem_erase im
          have ip : i ≠ p := fun eq => nd.not_mem_erase (eq ▸ im)
          have eq : T i (col i) = H i (col i) := by
            unfold T
            rcases dichotomy ip with lt | lt
            · have fi : f i = 0 := Classical.byContradiction fun nz => first i lt ⟨ins,nz⟩
              unfold c
              rw [fi]
              grind
            · rw [tri p pm i ins lt]
              grind
          rw [eq]
          exact diag i ins
        · intro i im j jm ij
          have ins : i ∈ s := List.mem_of_mem_erase im
          have jns : j ∈ s := List.mem_of_mem_erase jm
          unfold T
          rw [tri i ins j jns ij]
          by_cases ip : earlier i p
          · have fi : f i = 0 := Classical.byContradiction fun nz => first i ip ⟨ins,nz⟩
            unfold c
            rw [fi]
            grind
          · have pj : earlier p j := by unfold earlier at *; omega
            rw [tri p pm j jns pj]
            grind
      rw [List.length_erase_of_mem pm] at reduced
      omega
    · have eq : ∀ i ∈ s, ∀ j, H i j = R i j := by
        intro i im j
        have fi : f i = 0 := Classical.byContradiction fun nz => hp ⟨i,im,nz⟩
        rw [h i j,fi]
        grind
      exact Nat.le.step (ih hr s nd
        (fun i im => by rw [← eq i im]; exact diag i im)
        (fun i im j jm lt => by rw [← eq i im]; exact tri i im j jm lt))

/-- The dimension-three instance of finite determination in the paper.
The matrix bound concerns u(i+j) on the whole nonnegative octant. -/
theorem finiteDetermination {L : Nat} {u : Index → K}
    (hr : FactorRank L (hankel u))
    (zeros : ∀ i, volume i ≤ L → u i = 0) :
    ∀ i, u i = 0 := by
  intro i
  apply Classical.byContradiction
  intro nz
  obtain ⟨a,ha,earliest⟩ := firstIndex (fun x => u x ≠ 0) ⟨i,nz⟩
  have bound : (box a).length ≤ L := by
    refine triangular hr (box a) (gap a) (box_nodup a) ?_ ?_
    · intro j hj
      have b := box_bound hj
      have eq : plus j (gap a j) = a := by
        cases a
        simp only [plus, gap, Index.mk.injEq]
        simp only at b
        omega
      unfold hankel
      rw [eq]
      exact ha
    · intro j _ k hk lt
      have b := box_bound hk
      have le : earlier (plus j (gap a k)) a := by
        simp only [earlier, plus, gap] at lt ⊢
        omega
      exact Classical.byContradiction (earliest _ le)
  rw [box_volume] at bound
  exact ha (zeros a bound)

private theorem rankDifference {m n : Nat} {A B : Index → Index → K}
    (ha : FactorRank m A) (hb : FactorRank n B) :
    FactorRank (m+n) (fun i j => A i j - B i j) := by
  induction n generalizing B with
  | zero =>
    rw [FactorRank] at hb
    have eq : (fun i j => A i j - B i j) = A := by
      funext i j
      rw [hb i j]
      grind
    rw [eq]
    exact ha
  | succ n ih =>
    rw [FactorRank] at hb
    obtain ⟨f,g,T,h,ht⟩ := hb
    rw [Nat.add_succ,FactorRank]
    refine ⟨fun i => -f i, g, _, ?_, ih ht⟩
    intro i j
    rw [h i j]
    grind

/-- Two finite-rank sequences are determined by samples on a cross
whose volume cutoff is the sum of the two rank bounds. -/
theorem agreement {m n : Nat} {u v : Index → K}
    (hu : FactorRank m (hankel u)) (hv : FactorRank n (hankel v))
    (samples : ∀ a, volume a ≤ m+n → u a = v a) : u = v := by
  have hr : FactorRank (m+n) (hankel (fun i => u i - v i)) := rankDifference hu hv
  have hz : ∀ a, volume a ≤ m+n → u a - v a = 0 := by
    intro a h
    rw [samples a h]
    grind
  funext a
  have he : u a - v a = 0 := finiteDetermination hr hz a
  grind

/-- A node and its scalar coefficient in a three-variable moment sum. -/
structure Atom (K : Type) where
  a : K
  x : K
  y : K
  z : K

def monomial (b : Atom K) (i : Index) : K := b.x^i.x * b.y^i.y * b.z^i.z

private theorem monomial_plus (b : Atom K) (i j : Index) :
    monomial b (plus i j) = monomial b i * monomial b j := by
  simp only [monomial,plus,Semiring.pow_add]
  grind

def moments (s : List (Atom K)) (i : Index) :=
  (s.map fun b => b.a * monomial b i).sum

theorem rankOfMoments (s : List (Atom K)) :
    FactorRank s.length (hankel (moments s)) := by
  induction s with
  | nil =>
    rw [List.length_nil,FactorRank]
    intro i j
    rfl
  | cons b s ih =>
    rw [List.length_cons,FactorRank]
    refine ⟨fun i => b.a * monomial b i,monomial b, _, ?_, ih⟩
    intro i j
    simp only [hankel,moments,List.map_cons,List.sum_cons,monomial_plus]
    grind

/-- The moment-sequence step used in the explicit three-axis sampling proof.
Distinctness of nodes and nonzero coefficients are not needed here. -/
theorem exponentialAgreement (s t : List (Atom K)) {M : Nat}
    (hs : s.length ≤ M) (ht : t.length ≤ M)
    (samples : ∀ i, volume i ≤ 2*M → moments s i = moments t i) :
    moments s = moments t := by
  apply agreement (rankOfMoments s) (rankOfMoments t)
  intro i h
  exact samples i (by omega)

/-- Combine coefficients at coincident nodes. -/
def node (b : Atom K) : K × K × K := (b.x,b.y,b.z)

noncomputable def weight (z : K × K × K) (s : List (Atom K)) : K := by
  classical
  exact (s.map fun b => if node b = z then b.a else 0).sum

open scoped Classical

private theorem weight_cons (z : K × K × K) (b : Atom K) (s : List (Atom K)) :
    weight z (b :: s) = (if node b = z then b.a else 0) + weight z s := by
  classical
  simp only [weight,List.map_cons,List.sum_cons]

private theorem onlyNode (z : K × K × K) (s : List (Atom K))
    (h : ∀ b ∈ s, b.a ≠ 0 → node b = z) :
    moments s ⟨0,0,0⟩ = weight z s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    have htail : ∀ x ∈ s, x.a ≠ 0 → node x = z :=
      fun x xm => h x (List.mem_cons_of_mem b xm)
    have mt : moments (b::s) ⟨0,0,0⟩ = b.a + moments s ⟨0,0,0⟩ := by
      simp only [moments,List.map_cons,List.sum_cons,monomial,Semiring.pow_zero]
      grind
    rw [mt,weight_cons,ih htail]
    by_cases hb : b.a = 0
    · simp [hb]
    · simp [h b (by simp) hb]

private theorem separate (b t : Atom K) (hn : node b ≠ node t) :
    ∃ e, monomial b e ≠ monomial t e := by
  by_cases hx : b.x = t.x
  · by_cases hy : b.y = t.y
    · have hz : b.z ≠ t.z := by
        intro eq
        exact hn (by simp [node,hx,hy,eq])
      refine ⟨⟨0,0,1⟩,?_⟩
      simp only [monomial,Semiring.pow_zero,Semiring.pow_succ]
      grind
    · refine ⟨⟨0,1,0⟩,?_⟩
      simp only [monomial,Semiring.pow_zero,Semiring.pow_succ]
      grind
  · refine ⟨⟨1,0,0⟩,?_⟩
    simp only [monomial,Semiring.pow_zero,Semiring.pow_succ]
    grind

private theorem monomial_node {b t : Atom K} (eq : node b = node t) (e : Index) :
    monomial b e = monomial t e := by
  simp only [node,Prod.mk.injEq] at eq
  simp [monomial,eq.1,eq.2.1,eq.2.2]

def kill (e : Index) (v : K) (s : List (Atom K)) : List (Atom K) :=
  s.map fun b => { b with a := (monomial b e - v) * b.a }

private theorem kill_moments (e : Index) (v : K) (s : List (Atom K)) (i : Index) :
    moments (kill e v s) i = moments s (plus e i) - v * moments s i := by
  induction s with
  | nil =>
    simp only [moments,kill,List.map_nil,List.sum_nil]
    grind
  | cons b s ih =>
    change (moments ({ b with a := (monomial b e - v) * b.a } :: kill e v s) i) = _
    have cons (a : Atom K) (l : List (Atom K)) (j : Index) :
        moments (a::l) j = a.a * monomial a j + moments l j := by
      simp only [moments,List.map_cons,List.sum_cons]
    rw [cons,cons,cons,ih,monomial_plus]
    have eq : monomial { b with a := (monomial b e - v) * b.a } i = monomial b i := rfl
    rw [eq]
    dsimp
    grind

private theorem kill_weight (t : Atom K) (e : Index) (v : K) (s : List (Atom K)) :
    weight (node t) (kill e v s) = (monomial t e - v) * weight (node t) s := by
  induction s with
  | nil =>
    change 0 = _ * 0
    grind
  | cons b s ih =>
    change weight (node t) ({b with a := (monomial b e - v) * b.a} :: kill e v s) = _
    rw [weight_cons,weight_cons,ih]
    have ne : node { b with a := (monomial b e - v) * b.a } = node b := rfl
    rw [ne]
    by_cases h : node b = node t
    · rw [ite_eq_left h, ite_eq_left h,monomial_node h]
      dsimp
      grind
    · rw [ite_eq_right h,ite_eq_right h]
      grind

private def supported (target : Atom K) (others s : List (Atom K)) : Prop :=
  ∀ b ∈ s, b.a ≠ 0 → node b = node target ∨ ∃ t ∈ others, node b = node t

private theorem removeSame {target a : Atom K} {rest s : List (Atom K)}
    (eq : node a = node target) (hs : supported target (a::rest) s) :
    supported target rest s := by
  intro b hm hn
  rcases hs b hm hn with h | ⟨t,tm,eq'⟩
  · exact Or.inl h
  · rcases List.mem_cons.mp tm with rfl | tr
    · exact Or.inl (eq'.trans eq)
    · exact Or.inr ⟨t,tr,eq'⟩

private theorem kill_supported {target a : Atom K} {rest s : List (Atom K)}
    (e : Index) (hs : supported target (a::rest) s) :
    supported target rest (kill e (monomial a e) s) := by
  intro b hm
  obtain ⟨v,vm,rfl⟩ := List.mem_map.mp hm
  intro hn
  change (monomial v e - monomial a e) * v.a ≠ 0 at hn
  have vn : v.a ≠ 0 := by intro eq; rw [eq] at hn; grind
  change node v = node target ∨ ∃ t ∈ rest, node v = node t
  rcases hs v vm vn with h | ⟨t,tm,eq⟩
  · exact Or.inl h
  · rcases List.mem_cons.mp tm with rfl | tr
    · rw [monomial_node eq e] at hn
      grind
    · exact Or.inr ⟨t,tr,eq⟩

/-- Remove each competing node by applying a scalar first difference
in a coordinate on which that node differs from the target. -/
private theorem weight_from_moments (target : Atom K) (others s t : List (Atom K))
    (hs : supported target others s) (ht : supported target others t)
    (eq : moments s = moments t) :
    weight (node target) s = weight (node target) t := by
  induction others generalizing s t with
  | nil =>
    have only (l : List (Atom K)) (hl : supported target [] l) :
        moments l ⟨0,0,0⟩ = weight (node target) l := by
      apply onlyNode
      intro b bm bn
      simpa using hl b bm bn
    rw [← only s hs,← only t ht,eq]
  | cons a rest ih =>
    by_cases same : node a = node target
    · exact ih s t (removeSame same hs) (removeSame same ht) eq
    · obtain ⟨e,ne⟩ := separate target a (Ne.symm same)
      have eq' : moments (kill e (monomial a e) s) = moments (kill e (monomial a e) t) := by
        funext i
        rw [kill_moments,kill_moments,eq]
      have cut := ih _ _ (kill_supported e hs) (kill_supported e ht) eq'
      rw [kill_weight,kill_weight] at cut
      have nz : monomial target e - monomial a e ≠ 0 := by grind
      have inv := Field.mul_inv_cancel nz
      grind

/-- Exact coefficient identification, including collisions and cancellations.
For every scalar triple z, the aggregate weights at z agree if the
measurements agree for (i.x+1)(i.y+1)(i.z+1) ≤ 2M. -/
theorem finiteMomentIdentification (s t : List (Atom K)) {M : Nat}
    (hs : s.length ≤ M) (ht : t.length ≤ M)
    (samples : ∀ i, volume i ≤ 2*M → moments s i = moments t i) :
    ∀ z : K × K × K, weight z s = weight z t := by
  intro z
  let target : Atom K := ⟨0,z.1,z.2.1,z.2.2⟩
  have ls : supported target (s++t) s := by
    intro b hm _
    exact Or.inr ⟨b,List.mem_append.mpr (Or.inl hm),rfl⟩
  have lt : supported target (s++t) t := by
    intro b hm _
    exact Or.inr ⟨b,List.mem_append.mpr (Or.inr hm),rfl⟩
  exact weight_from_moments target (s++t) s t ls lt (exponentialAgreement s t hs ht samples)

end HyperbolicCross

#print axioms HyperbolicCross.finiteDetermination
#print axioms HyperbolicCross.finiteMomentIdentification


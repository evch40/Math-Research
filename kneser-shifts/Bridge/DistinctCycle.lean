import KneserBridge

/-!
# Extracting an actual alternating odd cycle

The shortest common-predecessor path whose endpoints form an arc
has neither repeated vertices, repeated sources nor overlap between
the two. Thus the obstruction gives an injective (not just
homomorphic) alternating cycle. No finiteness is needed for this step.
-/

open Finset
namespace DirectedThreshold
variable {V : Type*} {R : V → V → Prop}

/-- A copy as a subgraph, not necessarily induced. -/
def ContainsCycle (R : V → V → Prop) : Prop :=
  ∃ (m : ℕ) (_ : 0 < m) (f : ℕ → V),
    (∀ a b, a ≤ 2*m → b ≤ 2*m → f a = f b → a = b) ∧
    ∀ a b, a ≤ 2*m → b ≤ 2*m → OddCycle.Arc m a b → R (f a) (f b)

private def Path (R : V → V → Prop) (n : ℕ) (x p : ℕ → V) : Prop :=
  ∀ i, i < n → R (p i) (x i) ∧ R (p i) (x (i+1))

private def ClosedPath (R : V → V → Prop) (n : ℕ) : Prop :=
  ∃ x p, Path R n x p ∧ R (x n) (x 0)

private theorem reach_path {v u : V} (h : Reach R v u) :
    ∃ (n : ℕ) (x p : ℕ → V), x 0 = v ∧ x n = u ∧ Path R n x p := by
  induction h with
  | refl => exact ⟨0, fun _ => v, fun _ => v, rfl, rfl, by intro i hi; omega⟩
  | @tail y z _ hy ih =>
    obtain ⟨n,x,p,hx,he,step⟩ := ih
    obtain ⟨w,hw,hz⟩ := hy
    refine ⟨n+1, fun i => if i ≤ n then x i else z, fun i => if i < n then p i else w,
      by simpa, by simp, ?_⟩
    intro i hi
    by_cases h : i < n
    · simpa only [ite_eq_left h, ite_eq_left h.le, ite_eq_left (show i+1 ≤ n from h)] using step i h
    · have : i = n := by omega
      subst i
      simp [he, hw, hz]

private theorem closed_of_obstruction (h : Obstruction R) : ∃ n, ClosedPath R n := by
  obtain ⟨u,v,huv,walk⟩ := h
  obtain ⟨n,x,p,hx,he,hp⟩ := reach_path walk
  exact ⟨n,x,p,hp,by rwa [hx,he]⟩

variable {n : ℕ} {x p : ℕ → V}

private theorem no_splice (hp : Path R n x p) (hx : R (x n) (x 0))
    (hmin : ∀ j < n, ¬ ClosedPath R j) {i j : ℕ} (hi : i < j) (hj : j ≤ n)
    (mid : j < n → R (p j) (x i)) (last : j = n → x i = x j) : False := by
  let d := j-i
  have hd : i+d = j := by unfold d; omega
  let y (l : ℕ) := if l ≤ i then x l else x (l+d)
  let q (l : ℕ) := if l < i then p l else p (l+d)
  apply hmin (n-d) (by omega)
  refine ⟨y,q,?_,?_⟩
  · intro l hl
    rcases lt_trichotomy l i with lt | eq | gt
    · simp only [q,y,ite_eq_left lt,ite_eq_left lt.le,ite_eq_left (show l+1 ≤ i by omega)]
      exact hp l (by omega)
    · subst l
      simp only [q,y,lt_self_iff_false,ite_false,le_refl,ite_true,
        ite_eq_right (show ¬i+1 ≤ i by omega),hd]
      rw [show i+1+d = j+1 by omega]
      exact ⟨mid (by omega), (hp j (by omega)).2⟩
    · simp only [q,y,ite_eq_right (not_lt.mpr gt.le),ite_eq_right (not_le.mpr gt),
        ite_eq_right (show ¬l+1 ≤ i by omega)]
      rw [show l+1+d = l+d+1 by omega]
      exact hp _ (by omega)
  · have e : y (n-d) = x n := by
      unfold y
      split
      · have hn : j = n := by omega
        rw [show n-d=i by omega, last hn, hn]
      · rw [show n-d+d=n by omega]
    rw [e]
    simpa [y] using hx

private theorem disjoint_sources (hp : Path R n x p)
    (hmin : ∀ j < n, ¬ ClosedPath R j) (i j : ℕ) (hi : i < n) (hj : j ≤ n) :
    p i ≠ x j := by
  intro e
  rcases le_or_gt j i with le | gt
  · apply hmin (i-j) (by omega)
    refine ⟨fun l => x (i-l),fun l => p (i-(l+1)),?_,?_⟩
    · intro l hl
      dsimp
      have h := hp (i-(l+1)) (by omega)
      rw [show i-(l+1)+1=i-l by omega] at h
      exact h.symm
    · dsimp
      rw [show i-(i-j)=j by omega, ← e]
      exact (hp i hi).1
  · apply hmin (j-(i+1)) (by omega)
    refine ⟨fun l => x (i+1+l), fun l => p (i+1+l),?_,?_⟩
    · intro l hl
      dsimp
      rw [← Nat.add_assoc]
      exact hp _ (by omega)
    · dsimp
      rw [show i+1+(j-(i+1))=j by omega, ← e]
      exact (hp i hi).2

/-- Extract an alternating odd cycle without repeated vertices. -/
theorem contains_of_obstruction (hl : ∀ u, ¬ R u u) (h : Obstruction R) :
    ContainsCycle R := by
  classical
  have hex := closed_of_obstruction h
  let m := Nat.find hex
  have hmin : ∀ j < m, ¬ ClosedPath R j := fun _ hj => Nat.find_min hex hj
  obtain ⟨x,p,hp,hx⟩ := Nat.find_spec hex
  change Path R m x p at hp
  change R (x m) (x 0) at hx
  have hm : 0 < m := by
    by_contra! he
    rw [show m = 0 by omega] at hx
    exact hl _ hx
  have no_x (i j : ℕ) (hi : i<j) (hj : j ≤ m) (e : x i = x j) : False :=
    no_splice hp hx hmin hi hj (fun h => e.symm ▸ (hp _ h).1) (fun _ => e)
  have no_p (i j : ℕ) (hi : i<j) (hj : j < m) (e : p i = p j) : False :=
    no_splice hp hx hmin hi hj.le (fun _ => e ▸ (hp i (by omega)).1) (by omega)
  have ix {i j : ℕ} (e : x i = x j) (hi : i ≤ m) (hj : j ≤ m) : i=j := by
    rcases lt_trichotomy i j with lt|eq|gt
    · exact False.elim (no_x _ _ lt hj e)
    · exact eq
    · exact False.elim (no_x _ _ gt hi e.symm)
  have ip {i j : ℕ} (e : p i = p j) (hi : i < m) (hj : j < m) : i=j := by
    rcases lt_trichotomy i j with lt|eq|gt
    · exact False.elim (no_p _ _ lt hj e)
    · exact eq
    · exact False.elim (no_p _ _ gt hi e.symm)
  have sep {i j : ℕ} (e : p i = x j) (hi : i < m) (hj : j ≤ m) : False :=
    disjoint_sources hp hmin i j hi hj e
  let f (a : ℕ) :=
    if a = 0 then p (m-1) else if a = 1 then x m
    else if a % 2 = 1 then p (a/2-1) else x (a/2-1)
  refine ⟨m,hm,f,?_,?_⟩
  · intro a b ha hb
    unfold f
    split_ifs <;> intro e <;> first
      | omega
      | exact False.elim (sep e (by omega) (by omega))
      | exact False.elim (sep e.symm (by omega) (by omega))
      | (have eq := ix e (by omega) (by omega); omega)
      | (have eq := ip e (by omega) (by omega); omega)
  · have zero : f 0 = p (m-1) := by simp [f]
    have one : f 1 = x m := by simp [f]
    have ev : ∀ i, 0 < i → i%2 = 0 → f i = x (i/2-1) := by
      intro i hi h'
      simp [f, hi.ne', show i ≠ 1 by omega,h']
    have od : ∀ i, 1 < i → i%2 = 1 → f i = p (i/2-1) := by
      intro i hi h'
      simp [f, show i ≠ 0 by omega,show i ≠ 1 by omega,h']
    intro a b ha hb hab
    rcases hab with ⟨rfl,rfl|rfl⟩|⟨ho,hn,hb'⟩
    · rw [zero,one]
      have t := (hp (m-1) (by omega)).2
      rwa [show m-1+1=m by omega] at t
    · rw [zero,ev _ (by omega) (by omega),show (2*m)/2=m by omega]
      exact (hp _ (by omega)).1
    · by_cases e : a = 1
      · subst a
        rw [one,show b=2 by omega,ev 2 (by decide) (by decide)]
        exact hx
      rw [od _ (by omega) ho, ev _ hb' (by omega)]
      have t := hp (a/2-1) (by omega)
      rcases hn with e'|e'
      · rw [show b/2-1 = a/2-1+1 by omega]
        exact t.2
      · rw [show b/2-1 = a/2-1 by omega]
        exact t.1

theorem contains_iff [Fintype V] (hl : ∀ u, ¬ R u u) :
    ContainsCycle R ↔ 2 < capacity R := by
  rw [capacity_gt_two_iff_obstruction hl]
  refine ⟨?_,contains_of_obstruction hl⟩
  rintro ⟨m,hm,f,_,hf⟩
  exact (beats_iff_obstruction hl).mp (beats_of_receives ⟨m,hm,f,hf⟩)

end DirectedThreshold

namespace KneserShift
open DirectedThreshold

theorem kg_cycle_iff (n k : ℕ) (hk : 1 ≤ k) :
    (∀ R, Orientation (kg (univ : Finset (Fin n)) k) R → ContainsCycle R) ↔
      2*k+2 ≤ n := by
  rw [← kg_capacity_iff n k hk]
  exact forall_congr' (fun _ => forall_congr' fun hr => contains_iff hr.loopless)

end KneserShift

#print axioms DirectedThreshold.contains_of_obstruction
#print axioms DirectedThreshold.contains_iff
#print axioms KneserShift.kg_cycle_iff


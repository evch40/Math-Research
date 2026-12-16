import KWalk
import TargetWalk

/-! Odd return walks and the obstruction to three consecutive equal labels. -/

open Finset Targets
namespace Shortest

variable {α : Type*} [LinearOrder α] {U : Finset α} {k d t : ℕ}
  {R : Vertex U k → Vertex U k → Prop}

/-- An odd walk of length 2t+1 joins X to Y exactly up to this overlap. -/
theorem close_odd (hu : U.card = 2*k+d) (X Y : Vertex U k)
    (h : (X.val ∩ Y.val).card ≤ t*d) :
    Walk (kg U k) (2*t+1) X Y := by
  obtain ⟨sx,cx⟩ := mem_powersetCard.mp X.property
  obtain ⟨sy,cy⟩ := mem_powersetCard.mp Y.property
  have room : k ≤ (U \ Y.val).card := by rw [card_sdiff_of_subset sy,cy,hu]; omega
  obtain ⟨D,l,r,hD⟩ := exists_subsuperset_card_eq
    (sdiff_subset_sdiff sx (Subset.refl Y.val))
    (show (X.val \ Y.val).card ≤ k from (card_le_card sdiff_subset).trans cx.le) room
  let Z : Vertex U k := ⟨D,mem_powersetCard.mpr ⟨r.trans sdiff_subset,hD⟩⟩
  have e : kg U k Z Y := (subset_sdiff.mp r).2
  have near : k - (X.val ∩ Z.val).card ≤ t*d := by
    have p := card_le_card (show X.val \ Y.val ⊆ X.val ∩ Z.val from subset_inter sdiff_subset l)
    have q := card_sdiff_add_card_inter X.val Y.val
    omega
  obtain ⟨f,h0,hf,steps⟩ := close_even hu X Z near
  refine ⟨fun i => if i ≤ 2*t then f i else Y,by simpa using h0,by simp,?_⟩
  intro i hi
  simp only [ite_eq_left (by omega : i ≤ 2*t)]
  split
  · exact steps _ (by omega)
  · rwa [show i = 2*t by omega,hf]

theorem odd_overlap (hu : U.card = 2*k+d) (f : ℕ → Vertex U k) {X : Vertex U k}
    (h : ∀ i < 2*t, kg U k (f i) (f (i+1))) (e : kg U k (f (2*t)) X) :
    ((f 0).val ∩ X.val).card ≤ t*d := by
  have S : (f 0).val ∩ X.val ⊆ (f 0).val \ (f (2*t)).val := by
    intro a ha
    obtain ⟨x,y⟩ := mem_inter.mp ha
    exact mem_sdiff.mpr ⟨x,disjoint_left.mp (Disjoint.symm e) y⟩
  exact (card_le_card S).trans (even_bound hu f h)

/-- At each vertex W the chosen label works on at least one incidence
of every two-edge passage through W which can close in 2t+1 steps. -/
def LocalSigns (R : Vertex U k → Vertex U k → Prop) (t d : ℕ)
    (s : Vertex U k → Prop) : Prop :=
  ∀ W A B, kg U k A W → kg U k B W → (A.val ∩ B.val).card ≤ t*d →
    (R A W ↔ s W) ∨ (R B W ↔ s W)

omit [LinearOrder α] in
private theorem reverse_arc (o : Orientation (kg U k) R) {A B : Vertex U k}
    (e : kg U k A B) : R B A ↔ ¬ R A B :=
  ⟨fun b a => o.asymm _ _ a b, fun h => ((o.cover _ _).mp e).resolve_left h⟩

private theorem sign_obstruction (a b c d s : Prop) (i t : ℕ)
    (l : (¬ b ↔ s) ∨ (a ↔ s)) (m : (¬ c ↔ s) ∨ (b ↔ s))
    (n : (¬ d ↔ s) ∨ (c ↔ s)) (k0 : (b ↔ c) → 0 = i)
    (k1 : (c ↔ d) → 1 = i) (k2 : (a ↔ b) → 2*t+2 = i) : False := by
  by_cases hb : b <;> by_cases hc : c <;> by_cases hs : s <;> simp_all <;> omega

private theorem local_window (hu : U.card = 2*k+d) (ht : 1 ≤ t)
    (o : Orientation (kg U k) R) {s : Vertex U k → Prop}
    (loc : LocalSigns R t d s) {f : ℕ → Vertex U k}
    (walk : Closed (kg U k) (2*t+3) f) (one : Alternates R (2*t+3) f)
    (same : s (f 0) ↔ s (f 1)) (same' : s (f 2) ↔ s (f 1)) : False := by
  obtain ⟨h,hf⟩ := walk
  have a := h 0 (by omega)
  have b := h 1 (by omega)
  have j := h 2 (by omega)
  have p := h (2*t+2) (by omega)
  rw [hf] at p
  have α0 := odd_overlap (t:=t) hu (fun i => f (i+1)) (X:=f (2*t+2))
    (fun i hi => h (i+1) (by omega)) (h (2*t+1) (by omega))
  have α1 := odd_overlap (t:=t) hu (fun i => f (i+2)) (X:=f 0)
    (fun i hi => by simpa only [Nat.add_right_comm i 1 2] using h (i+2) (by omega)) p
  have α2 := odd_overlap (t:=t) hu (fun i => f (i+3)) (X:=f 1)
    (fun i hi => by simpa only [Nat.add_right_comm i 1 3] using h (i+3) (by omega))
    (by simpa only [hf] using (show kg U k (f (2*t+3)) (f 1) by rwa [hf]))
  have l := loc _ _ _ (Disjoint.symm (show Disjoint _ _ from a)) p α0
  have m := loc _ _ _ (Disjoint.symm (show Disjoint _ _ from b)) a α1
  have n := loc _ _ _ (Disjoint.symm (show Disjoint _ _ from j)) b α2
  rw [reverse_arc o a,same] at l
  rw [reverse_arc o b] at m
  rw [reverse_arc o j,same'] at n
  obtain ⟨i,_,uniq⟩ := one
  have k0 (h : R (f 0) (f 1) ↔ R (f 1) (f 2)) : 0 = i := by
    apply uniq
    simp [h, Nat.mod_eq_of_lt (show 1 < 2*t+3 by omega),
      Nat.mod_eq_of_lt (show 2 < 2*t+3 by omega)]
  have k1 (h : R (f 1) (f 2) ↔ R (f 2) (f 3)) : 1 = i := by
    apply uniq
    simp [h, Nat.mod_eq_of_lt (show 2 < 2*t+3 by omega),
      Nat.mod_eq_of_lt (show 3 < 2*t+3 by omega)]
  have k2 (h : R (f (2*t+2)) (f 0) ↔ R (f 0) (f 1)) : 2*t+2 = i := by
    apply uniq
    refine ⟨by omega,?_⟩
    rw [show 2*t+2+1 = 2*t+3 by omega, Nat.mod_self,
      show 2*t+2+2 = 2*t+3+1 by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (show 1 < 2*t+3 by omega)]
    exact h
  exact sign_obstruction (R (f (2*t+2)) (f 0)) (R (f 0) (f 1))
    (R (f 1) (f 2)) (R (f 2) (f 3)) (s (f 1)) i t l m n k0 k1 k2

theorem no_triple (hu : U.card = 2*k+d) (ht : 1 ≤ t)
    (o : Orientation (kg U k) R) (hn : ∀ p, ¬ Bad (kg U k) R (t+1) p p)
    {s : Vertex U k → Prop} (loc : LocalSigns R t d s)
    {A W B : Vertex U k} (aw : kg U k A W) (bw : kg U k B W)
    (small : (A.val ∩ B.val).card ≤ t*d)
    (same : s A ↔ s W) (same' : s B ↔ s W) : False := by
  rw [inter_comm] at small
  obtain ⟨g,h0,hg,steps⟩ := close_odd hu B A small
  let f : ℕ → Vertex U k
    | 0 => A
    | 1 => W
    | i+2 => g i
  have walk : Closed (kg U k) (2*t+3) f := by
    refine ⟨?_,hg⟩
    intro i hi
    match i with
    | 0 => exact aw
    | 1 => exact (show kg U k W (g 0) by rw [h0]; exact Disjoint.symm bw)
    | j+2 => exact steps j (by omega)
  have alt : Alternates R (2*t+3) f := by
    rw [show 2*t+3 = 2*(t+1)+1 by omega] at walk ⊢
    exact (no_bad_iff o (by omega : 1 ≤ t+1)).mp hn f walk.2 walk.1
  exact local_window hu ht o loc walk alt same (show s (g 0) ↔ s W by rwa [h0])

#print axioms no_triple
end Shortest

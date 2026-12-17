import CFTheorem

/-! Literal abstract triangulations and graph-distance isometry.
Edges are exactly the pairs occurring in a triangle, so isolated vertices
are harmless. Boundary edges have face degree one, all others zero or two. -/
open Finset
open scoped Classical
namespace CycleFill
variable {n : ℕ} [NeZero n] {V : Type*}

inductive Walk (cell : V → V → V → Prop) : ℕ → V → V → Prop
  | nil (x) : Walk cell 0 x x
  | cons {x y z w k} (h : cell x y z) (p : Walk cell k y w) : Walk cell (k+1) x w

theorem Walk.append {cell : V → V → V → Prop} {x y z : V} {a b : ℕ}
    (p : Walk cell a x y) (q : Walk cell b y z) : Walk cell (a+b) x z := by
  induction p with
  | nil => simpa using q
  | cons h _ ih => rw [Nat.succ_add]; exact Walk.cons h (ih q)

def OnCycle (c : ZMod n → V) (x y : V) : Prop :=
  ∃ t, (c t=x ∧ c (t+1)=y) ∨ (c t=y ∧ c (t+1)=x)

structure Filling (n : ℕ) [NeZero n] (V : Type*) [Fintype V] where
  c : ZMod n → V
  cell : V → V → V → Prop
  right : ∀ {x y z}, cell x y z → cell x z y
  left : ∀ {x y z}, cell x y z → cell z y x
  distinct : ∀ {x y z}, cell x y z → x ≠ y
  atMost : ∀ x y, #(univ.filter (cell x y)) ≤ 2
  boundary : ∀ x y, #(univ.filter (cell x y)) = 1 ↔ OnCycle c x y
  no_shortcut : ∀ t, ∀ r ≤ n, ∀ k, Walk cell k (c t) (c (t+r)) → min r (n-r) ≤ k

variable [Fintype V]
namespace Filling
variable (F : Filling n V)

private theorem backwards {a : ℕ} {x y : V} (p : Walk F.cell a x y) :
    Walk F.cell a y x := by
  induction p with
  | nil => exact Walk.nil _
  | cons h _ ih =>
    exact ih.append (Walk.cons (F.right (F.left (F.right h))) (Walk.nil _))

private theorem cap (x y : V) : ∃ k, k=n ∨ Walk F.cell k x y :=
  ⟨n, Or.inl rfl⟩

noncomputable def dist (x y : V) := Nat.find (F.cap x y)

private theorem opt (x y : V) : F.dist x y = n ∨ Walk F.cell (F.dist x y) x y :=
  Nat.find_spec (F.cap x y)

private theorem bound {x y : V} {k : ℕ} (p : Walk F.cell k x y) : F.dist x y ≤ k :=
  Nat.find_min' (F.cap x y) (Or.inr p)

private theorem bound_n (x y : V) : F.dist x y ≤ n :=
  Nat.find_min' (F.cap x y) (Or.inl rfl)

private theorem sym (x y : V) : F.dist x y = F.dist y x := by
  have h : ∀ a b, F.dist a b ≤ F.dist b a := by
    intro a b
    rcases F.opt b a with e | p
    · rw [e]; exact F.bound_n _ _
    · exact F.bound (F.backwards p)
  exact le_antisymm (h x y) (h y x)

private theorem tri (x y z : V) : F.dist x z ≤ F.dist x y + F.dist y z := by
  have := F.bound_n x z
  rcases F.opt x y with e | p
  · omega
  rcases F.opt y z with e | q
  · omega
  exact F.bound (p.append q)

private theorem along (t : ZMod n) (r : ℕ) : F.dist (F.c t) (F.c (t+r)) ≤ r := by
  induction r generalizing t with
  | zero => simpa using F.bound (Walk.nil (F.c t))
  | succ r ih =>
    have b := (F.boundary (F.c t) (F.c (t+1))).mpr ⟨t,Or.inl ⟨rfl,rfl⟩⟩
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #(univ.filter (F.cell (F.c t) (F.c (t+1)))) by omega)
    have h := F.bound (Walk.cons (mem_filter.mp hz).2 (Walk.nil _))
    rw [show t+(↑(r+1) : ZMod n)=t+1+r by push_cast; ring]
    exact (F.tri _ (F.c (t+1)) _).trans ((Nat.add_le_add h (ih _)).trans (by omega))

noncomputable def metric : Metric n V where
  d := F.dist
  c := F.c
  diag x := Nat.eq_zero_of_le_zero (F.bound (Walk.nil x))
  sym := F.sym
  tri := F.tri
  iso t r hr := by
    apply le_antisymm
    · apply le_min (F.along _ _)
      have h := F.along (t+r) (n-r)
      rw [show t+r+↑(n-r) = t by rw [Nat.cast_sub hr,ZMod.natCast_self]; ring,
        F.sym] at h
      exact h
    · rcases F.opt (F.c t) (F.c (t+r)) with e|p
      · omega
      exact F.no_shortcut t r hr _ p

private theorem cycle_inj : Function.Injective F.c := by
  intro s t e
  let j := (t-s).val
  have h : j < n := ZMod.val_lt _
  have e' : s+↑j=t := by dsimp [j]; rw [ZMod.natCast_zmod_val,add_sub_cancel]
  have a := F.metric.iso s j h.le
  change F.dist (F.c s) (F.c (s+j)) = _ at a
  rw [e', ←e, show F.dist (F.c s) (F.c s)=0 from F.metric.diag _] at a
  have : j=0 := by omega
  simpa [this] using e'

private theorem one (hn : 3 ≤ n) (t : ZMod n) :
    (∑ i : ZMod n, ((if F.c i = F.c t ∧ F.c (i+1) = F.c (t+1) then (1 : ZMod 2) else 0) +
                    (if F.c i = F.c (t+1) ∧ F.c (i+1) = F.c t then (1 : ZMod 2) else 0)))=1 := by
  have back : ∀ i, ¬(F.c i = F.c (t+1) ∧ F.c (i+1) = F.c t) := by
    rintro i ⟨a,b⟩
    have e := F.cycle_inj b
    rw [F.cycle_inj a,add_assoc] at e
    have e2 : ((2:ℕ) : ZMod n)=0 := by
      apply add_left_cancel (a:=t)
      simpa [one_add_one_eq_two] using e
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp e2)
    omega
  have fwd : ∀ i, (F.c i = F.c t ∧ F.c (i+1) = F.c (t+1)) ↔ i=t := by
    intro i
    exact ⟨fun h => F.cycle_inj h.1,fun h => by rw [h]; exact ⟨rfl,rfl⟩⟩
  simp [back,fwd]

noncomputable def faces (hn : 3 ≤ n) : Faces F.metric where
  cell := F.cell
  right := F.right
  left := F.left
  edge := by
    intro x y z h
    change F.dist x y=1
    have := F.bound (Walk.cons h (Walk.nil y))
    by_contra e
    have z : F.dist x y=0 := by omega
    have p := F.opt x y
    rw [z] at p
    rcases p with e|p
    · omega
    · cases p; exact F.distinct h rfl
  boundary := by
    intro x y
    have rep : (∑ z, if F.cell x y z then (1:ZMod 2) else 0) =
        (#(univ.filter (F.cell x y)):ZMod 2) := by
      rw [card_filter, Nat.cast_sum]
      apply sum_congr rfl
      intro i _; split <;> simp
    rw [rep]
    by_cases h : OnCycle F.c x y
    · rw [(F.boundary x y).mpr h,Nat.cast_one]
      obtain ⟨t,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
      · exact (F.one hn t).symm
      · apply (F.one hn t).symm.trans
        exact sum_congr rfl (fun i _ => add_comm _ _)
    · have z := F.atMost x y
      have z' := mt (F.boundary x y).mp h
      have m : (#(univ.filter (F.cell x y)):ZMod 2)=0 := by
        rcases (show #(univ.filter (F.cell x y)) = 0 ∨ #(univ.filter (F.cell x y))=2 by omega)
           with m|m <;> rw [m] <;> decide
      rw [m]
      symm
      apply sum_eq_zero
      intro i _
      have l : ¬ (F.metric.c i=x ∧ F.metric.c (i+1)=y) := fun e=>h ⟨i,Or.inl e⟩
      have r : ¬ (F.metric.c i=y ∧ F.metric.c (i+1)=x) := fun e=>h ⟨i,Or.inr e⟩
      simp [l,r]

/-- The finite vertex bound for isometric fillings, with no surface condition. -/
theorem vertices (hn : 3 ≤ n) (F : Filling n V) :
    (14*(n*n) - 96*Fintype.card V)^2 ≤ 2*(n*n)^2 :=
  isometric_vertices hn F.metric (F.faces hn)

#print axioms vertices
end Filling
end CycleFill

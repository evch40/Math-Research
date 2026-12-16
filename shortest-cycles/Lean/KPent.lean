import TargetBase

/-! Two direction rules for the five-cycle transport argument. -/
open Targets
namespace Shortest
variable {α : Type*} [LinearOrder α] {U : Finset α} {k : ℕ}
  {R : Vertex U k → Vertex U k → Prop} {W A X X' Z B : Vertex U k}
omit [LinearOrder α] in
private theorem no_consecutive_three (hn : ∀ p, ¬ Bad (kg U k) R 2 p p)
    {A B C D E : Vertex U k}
    (ab : R A B) (bc : R B C) (cd : R C D) (de : kg U k D E) (ea : kg U k E A) :
    False := by
  let g : ℕ → Vertex U k
    | 0 => D
    | 1 => E
    | _+2 => A
  refine hn A ⟨B,B,C,D,0,1,rfl,ab,⟨fun _ => B,rfl,rfl,fun _ h => by omega⟩,
    bc,cd,g,rfl,rfl,?_⟩
  intro i hi
  match i with
  | 0 => exact de
  | 1 => exact ea
  | _+2 => omega


omit [LinearOrder α] in
private theorem from_defect (ho : Orientation (kg U k) R)
    (hn : ∀ p, ¬ Bad (kg U k) R 2 p p)
    (ax : kg U k A X) (xz : kg U k X Z) (zb : kg U k Z B)
    (aw : R A W) (wb : R W B) : R A X ∧ R Z X ∧ R Z B := by
  have a := ((ho.cover _ _).mp ax).resolve_right fun h =>
    no_consecutive_three hn h aw wb (Disjoint.symm zb) (Disjoint.symm xz)
  have b := ((ho.cover _ _).mp zb).resolve_right fun h =>
    no_consecutive_three hn aw wb h (Disjoint.symm xz) (Disjoint.symm ax)
  exact ⟨a,((ho.cover _ _).mp xz).resolve_left fun h =>
    no_consecutive_three hn a h b ((ho.cover _ _).mpr (.inr wb)) ((ho.cover _ _).mpr (.inr aw)),b⟩

omit [LinearOrder α] in
/-- The direction at the defect fixes both incident edges at X. -/
theorem pentagon_edge (ho : Orientation (kg U k) R)
    (hn : ∀ p, ¬ Bad (kg U k) R 2 p p)
    (wa : kg U k W A) (ax : kg U k A X) (xz : kg U k X Z)
    (zb : kg U k Z B) (bw : kg U k B W) (mix : R A W ↔ ¬ R B W) :
    (R A X ↔ R A W) ∧ (R Z X ↔ R A W) := by
  by_cases aw : R A W
  · have wb := ((ho.cover _ _).mp bw).resolve_left (mix.mp aw)
    obtain ⟨a,b,_⟩ := from_defect ho hn ax xz zb aw wb
    exact ⟨iff_of_true a aw, iff_of_true b aw⟩
  · have wb := ((ho.cover _ _).mp wa).resolve_right aw
    have h : R B W := Classical.byContradiction fun n => aw (mix.mpr n)
    obtain ⟨_,a,b⟩ := from_defect ho hn (Disjoint.symm zb) (Disjoint.symm xz)
      (Disjoint.symm ax) h wb
    exact ⟨iff_of_false (ho.asymm _ _ b) aw, iff_of_false (ho.asymm _ _ a) aw⟩

omit [LinearOrder α] in
/-- If X is a source and its alternative X' a sink, three common
incidences are forced to agree. -/
theorem pentagon_pair (ho : Orientation (kg U k) R)
    (hn : ∀ p, ¬ Bad (kg U k) R 2 p p)
    (wa : kg U k W A) (zb : kg U k Z B) (bw : kg U k B W)
    (xa : R X A) (xz : R X Z) (ax' : R A X') (zx' : R Z X') :
    (R W A ↔ R W B) ∧ (R Z B ↔ R W B) := by
  rcases (ho.cover _ _).mp bw with h|h
  · have a : ¬ R W A := fun p =>
      no_consecutive_three hn h p ax' ((ho.cover _ _).mpr (.inr zx')) zb
    have b : ¬ R Z B := fun p =>
      no_consecutive_three hn xz p h wa ((ho.cover _ _).mpr (.inr xa))
    exact ⟨iff_of_false a (ho.asymm _ _ h),iff_of_false b (ho.asymm _ _ h)⟩
  · have a := ((ho.cover _ _).mp wa).resolve_right fun p =>
      no_consecutive_three hn xa p h (Disjoint.symm zb) ((ho.cover _ _).mpr (.inr xz))
    have b := ((ho.cover _ _).mp zb).resolve_right fun p =>
      no_consecutive_three hn h p zx' ((ho.cover _ _).mpr (.inr ax')) (Disjoint.symm wa)
    exact ⟨iff_of_true a h,iff_of_true b h⟩

#print axioms pentagon_edge
#print axioms pentagon_pair
end Shortest

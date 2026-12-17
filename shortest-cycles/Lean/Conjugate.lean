import TelMoves

/-!
# A local test for equal periodic wedge scores

An equality after sliding the two seams need not have a prescribed common
starting point. Conjugacy by a finite word suffices for cyclic invariance.
-/

namespace Shortest.Tel.Master

variable {g : ℕ} {D : Wedge → ZMod g}

theorem conjugate (H : Inv D) {w z a : Wedge} (ha : w ++ a = a ++ z) :
    D w = D z := by
  induction a generalizing w with
  | nil => simpa using congrArg D ha
  | cons c a ih =>
    cases w with
    | nil =>
      have hs := congrArg List.length ha
      simp at hs
      rw [hs]
    | cons b w =>
      simp only [List.cons_append,List.cons.injEq] at ha
      obtain ⟨rfl,e⟩ := ha
      rw [show b :: w = [b] ++ w by rfl,H.rot]
      apply ih
      simpa using e

theorem rep_conjugate {x y u : Wedge} (hu : x ++ u = u ++ y) (m : ℕ) :
    rep x m ++ u = u ++ rep y m := by
  induction m with
  | zero => simp [rep]
  | succ m ih =>
    rw [rep,rep,List.append_assoc,ih,← List.append_assoc,hu,List.append_assoc]

def Conj (x X u v : Wedge) : Prop :=
  (v = [] ∧ x ++ u = u ++ X) ∨ (u = [] ∧ X ++ v = v ++ x)

variable {x a y c X b Y d u v m n : Wedge}

theorem conj_one (H : Inv D) (N : ℕ) (hx : Conj x X u v)
    (ha : v ++ a ++ u = u ++ b ++ v) :
    val D N (.one x a) = val D N (.one X b) := by
  rcases hx with ⟨rfl,hx⟩ | ⟨rfl,hx⟩
  · simp only [List.nil_append,List.append_nil] at ha
    apply conjugate H (a := u)
    rw [List.append_assoc,ha,← List.append_assoc,rep_conjugate hx,List.append_assoc]
  · simp only [List.nil_append,List.append_nil] at ha
    symm
    apply conjugate H (a := v)
    rw [List.append_assoc,← ha,← List.append_assoc,rep_conjugate hx,List.append_assoc]

private theorem across (j : ℕ) (hy : Conj y Y m n)
    (ha : a ++ m = u ++ b ++ n) (hc : n ++ c ++ u = m ++ d) :
    a ++ rep y j ++ c ++ u = u ++ b ++ rep Y j ++ d := by
  rcases hy with ⟨rfl,hy⟩ | ⟨rfl,hy⟩
  · simp only [List.nil_append,List.append_nil] at ha hc
    rw [List.append_assoc,hc,← List.append_assoc, List.append_assoc a (rep y j),
      rep_conjugate hy,← List.append_assoc a m,ha]
  · simp only [List.nil_append,List.append_nil] at ha hc
    rw [ha,← hc]
    simp only [List.append_assoc]
    rw [← List.append_assoc (rep Y j) n,rep_conjugate hy,List.append_assoc]

private theorem forward (H : Inv D) (i j : ℕ) (hx : x ++ u = u ++ X) (hy : Conj y Y m n)
    (ha : a ++ m = u ++ b ++ n) (hc : n ++ c ++ u = m ++ d) :
    D (word x a y c i j) = D (word X b Y d i j) := by
  apply conjugate H (a := u)
  simp only [word,List.append_assoc]
  have e := across j hy ha hc
  simp only [List.append_assoc] at e
  rw [e,← List.append_assoc,rep_conjugate hx,List.append_assoc]

theorem conj_two (H : Inv D) (N : ℕ) (hx : Conj x X u v) (hy : Conj y Y m n)
    (ha : v ++ a ++ m = u ++ b ++ n) (hc : n ++ c ++ u = m ++ d ++ v) :
    val D N (.two x a y c) = val D N (.two X b Y d) := by
  simp only [val]
  apply Finset.sum_congr rfl
  intro i _
  rcases hx with ⟨rfl,hx⟩ | ⟨rfl,hx⟩
  · simp only [List.nil_append,List.append_nil] at ha hc
    exact forward H _ _ hx hy ha hc
  · simp only [List.nil_append,List.append_nil] at ha hc
    exact (forward H _ _ hx (show Conj Y y n m from Or.symm hy) ha.symm hc.symm).symm

#print axioms conj_one
#print axioms conj_two

end Shortest.Tel.Master

import Mathlib.Data.Finset.Powerset

/-!
# A local test for alternating orientations of an odd cycle

Read a Boolean sign on each edge in order. There is a unique pair of
consecutive equal signs exactly when there are no equal signs at three
cyclic positions i, i+1, i+2j with 1 ≤ j ≤ r, on 2r+1 positions.
-/

namespace CycleWord
variable {r n i : ℕ}

private theorem two (a b c : Bool) (h : a ≠ b) (k : b ≠ c) : a = c :=
  (Bool.eq_not_of_ne h).trans (Bool.eq_not_of_ne (Ne.symm k)).symm

private theorem equal_step (s : ℕ → Bool) :
    ∃ i < 2*r+1, s i = s ((i+1) % (2*r+1)) := by
  by_contra bad
  have ne : ∀ i < 2*r+1, s i ≠ s ((i+1) % (2*r+1)) := fun i hi e => bad ⟨i,hi,e⟩
  have aux (j : ℕ) (hj : j ≤ r) : s (2*j) = s 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have h := ne (2*j) (by omega)
      have k := ne (2*j+1) (by omega)
      rw [Nat.mod_eq_of_lt (by omega : 2*j+1 < 2*r+1)] at h
      rw [Nat.mod_eq_of_lt (by omega : 2*j+1+1 < 2*r+1)] at k
      rw [show 2*(j+1) = 2*j+1+1 by omega]
      exact (two _ _ _ h k).symm.trans (ih (by omega))
  exact ne (2*r) (by omega) (by rw [Nat.mod_self]; exact aux r le_rfl)

private theorem shifted {a : ℕ} (hi : i < n) (ha : 0 < a) (h : a < n) :
    (i+a)%n ≠ i := by
  by_cases e : i+a < n
  · rw [Nat.mod_eq_of_lt e]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : i+a ≥ n), Nat.mod_eq_of_lt (by omega : i+a-n < n)]
    omega

private theorem unique_even (s : ℕ → Bool) (hi : i < 2*r+1)
    (e : s i = s ((i+1) % (2*r+1)))
    (u : ∀ k < 2*r+1, s k = s ((k+1) % (2*r+1)) → k = i)
    {j : ℕ} (lo : 1 ≤ j) (hj : j ≤ r) : s i ≠ s ((i+2*j) % (2*r+1)) := by
  let n := 2*r+1
  let w (a : ℕ) := s ((i+a)%n)
  have neq (a : ℕ) (ha : 0 < a) (hb : a < n) : w a ≠ w (a+1) := by
    intro bad
    apply shifted hi ha hb
    apply u _ (Nat.mod_lt _ (by omega))
    rw [Nat.mod_add_mod, Nat.add_assoc]
    exact bad
  have odd (l : ℕ) (hl : l < r) : w (2*l+1) = s i := by
    induction l with
    | zero => exact e.symm
    | succ l ih =>
      have a := neq (2*l+1) (by omega) (by omega)
      have b := neq (2*l+1+1) (by omega) (by omega)
      rw [show 2*(l+1)+1 = 2*l+1+1+1 by omega]
      exact (two _ _ _ a b).symm.trans (ih (by omega))
  have h := neq (2*(j-1)+1) (by omega) (by omega)
  rw [odd (j-1) (by omega), show 2*(j-1)+1+1 = 2*j by omega] at h
  exact h

private theorem offset {k : ℕ} (hi : i < n) (hk : k < n) (h : k ≠ i) :
    ∃ a, 0 < a ∧ a < n ∧ (i+a)%n = k := by
  rcases lt_or_gt_of_ne h with lt|gt
  · refine ⟨n+k-i,by omega,by omega,?_⟩
    rw [show i+(n+k-i) = k+n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · refine ⟨k-i,by omega,by omega,?_⟩
    rw [show i+(k-i) = k by omega, Nat.mod_eq_of_lt hk]

/-- The directed triple test, with indices taken modulo the cycle length. -/
theorem alternating_iff (hr : 1 ≤ r) (s : ℕ → Bool) :
    (∃! i, i < 2*r+1 ∧ s i = s ((i+1) % (2*r+1))) ↔
    ¬ ∃ i j : ℕ, i < 2*r+1 ∧ 1 ≤ j ∧ j ≤ r ∧
      s i = s ((i+1) % (2*r+1)) ∧ s i = s ((i+2*j) % (2*r+1)) := by
  constructor
  · rintro ⟨k,_,u⟩ ⟨i,j,hi,lo,hj,e,h⟩
    apply unique_even s hi e _ lo hj h
    intro l hl el
    exact (u l ⟨hl,el⟩).trans (u i ⟨hi,e⟩).symm
  · intro no
    obtain ⟨i,hi,e⟩ := equal_step (r := r) s
    refine ⟨i,⟨hi,e⟩,?_⟩
    let n := 2*r+1
    let w (a : ℕ) := s ((i+a)%n)
    have ev (l : ℕ) (hl : 1 ≤ l) (hu : l ≤ r) : s i ≠ w (2*l) :=
      fun h => no ⟨i,l,hi,hl,hu,e,h⟩
    have od (l : ℕ) (hl : l ≤ r) : s i = w (2*l+1) := by
      by_cases z : l = 0
      · subst l; exact e
      by_cases top : l = r
      · subst l
        simp only [w,n,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
      by_contra bad
      have a := two _ _ _ (Ne.symm (ev l (by omega) hl)) bad
      have b := two _ _ _ (Ne.symm (ev l (by omega) hl)) (ev (l+1) (by omega) (by omega))
      apply no
      refine ⟨(i+2*l)%n,1,Nat.mod_lt _ (by omega),le_rfl,hr,?_,?_⟩
      · change s ((i+2*l)%n) = s (((i+2*l)%n+1)%n)
        rw [Nat.mod_add_mod, Nat.add_assoc]
        exact a
      · change s ((i+2*l)%n) = s (((i+2*l)%n+2)%n)
        rw [Nat.mod_add_mod, show i+2*l+2 = i+2*(l+1) by omega]
        exact b
    rintro k ⟨hk,ek⟩
    by_contra ne
    obtain ⟨a,ha,hn,he⟩ := offset hi hk ne
    have ef : w a = w (a+1) := by
      unfold w
      rw [← Nat.add_assoc, ← Nat.mod_add_mod (i+a) n 1, he]
      exact ek
    let l := a/2
    rcases (show a = 2*l ∨ a = 2*l+1 by unfold l; omega) with h|h
    · rw [h] at ef
      exact ev l (by omega) (by omega) ((od l (by omega)).trans ef.symm)
    · rw [h,show 2*l+1+1 = 2*(l+1) by omega] at ef
      exact ev (l+1) (by omega) (by omega) ((od l (by omega)).trans ef)

#print axioms alternating_iff

end CycleWord

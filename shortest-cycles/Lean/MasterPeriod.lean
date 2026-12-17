import MasterCompress

/-! ## Inserting arbitrary numbers of full periods -/

namespace Shortest.Tel.Master.Legal

open scoped Classical

variable {h : ℕ} {A B : Word} {l r l' r' n n' : ℤ} {u u' : ℕ → ℤ}

def Fits (h t : ℕ) (W : Word) : Prop :=
  Valid (gir h) (gir h*(t+2)-4) (h*(t+2)-2) W

theorem Frame.seal (hh : 3 ≤ h) {t : ℕ} (F : Frame h A l r n u) (s : Step h r l)
    (hn : n = (t:ℤ)*G h + (2*G h-4))
    (hw : ∀ j < gir h, u j = (t:ℤ)*h + (2*(h:ℤ)-2)) : Fits h t A := by
  refine F.finish s ?_ ?_
  · have a := Nat.le_mul_of_pos_right (gir h) (show 0<t+2 by omega)
    have b : 4 ≤ gir h := by unfold gir; omega
    rw [Int.natCast_sub (by omega),Nat.mul_comm,Int.natCast_mul,Int.natCast_add,add_mul]
    unfold G at hn
    omega
  · intro j hj
    have a := Nat.le_mul_of_pos_right h (show 0<t+2 by omega)
    have w := hw j hj
    rw [Int.natCast_sub (by omega),Nat.mul_comm,Int.natCast_mul,Int.natCast_add,add_mul]
    omega

abbrev P (h : ℕ) := runF h 0 (G h-1)
abbrev Q (h : ℕ) (q : ℤ) := runB h q (q-G h+1)

theorem pframe (h m : ℕ) : Frame h (rep (P h) (m+1)) 0 (G h-1)
    ((m+1)*G h) (fun _ => (m+1)*(h:ℤ)) :=
  (regular h).repeat (by unfold Step same; omega) m

theorem qframe (h m : ℕ) (q : ℤ) : Frame h (rep (Q h q) (m+1)) q (q-G h+1)
    ((m+1)*G h) (fun _ => (m+1)*(h:ℤ)) :=
  (reversePeriod h q).repeat (by unfold Step same; omega) m

theorem single_frame (hh : 3 ≤ h) (a : Frame h A l r n u)
    (s₀ : Step h r l) (s₁ : Step h r 0) (s₂ : Step h (G h-1) l)
    (hn : n = 2*G h-4) (hw : ∀ j < gir h, u j = 2*(h:ℤ)-2) :
    ∀ m, Fits h m (rep (P h) m ++ A) := by
  intro m
  cases m with
  | zero =>
    rw [rep,List.nil_append]
    exact a.seal hh s₀ (by simpa using hn) (by simpa using hw)
  | succ m =>
    exact ((pframe h m).cat a s₂).seal hh s₁ (by simp only [Int.natCast_succ,hn])
      (fun j hj => by simp only [Int.natCast_succ,hw j hj])

theorem two_frame (hh : 3 ≤ h) (q : ℤ) (a : Frame h A l r n u) (b : Frame h B l' r' n' u')
    (s₀ : Step h r' l) (s₁ : Step h r' 0) (s₂ : Step h (G h-1) l)
    (s₃ : Step h r l') (s₄ : Step h r q) (s₅ : Step h (q-G h+1) l')
    (hn : n+n' = 2*G h-4) (hw : ∀ j < gir h, u j + u' j = 2*(h:ℤ)-2) :
    ∀ m t, Fits h (m+t) (word (P h) A (Q h q) B m t) := by
  intro m t
  unfold word
  cases m with
  | zero =>
    rw [rep,List.nil_append]
    cases t with
    | zero =>
      rw [rep,List.append_nil]
      exact (a.cat b s₃).seal hh s₀ (by simpa using hn) (by simpa using hw)
    | succ t =>
      refine ((a.cat (qframe h t q) s₄).cat b s₅).seal hh s₀ ?_ ?_
      · simp only [zero_add,Int.natCast_succ]; omega
      · intro j hj
        have w := hw j hj
        simp only [zero_add,Int.natCast_succ]; omega
  | succ m =>
    cases t with
    | zero =>
      rw [show rep (Q h q) 0=[] by rfl,List.append_nil]
      refine (((pframe h m).cat a s₂).cat b s₃).seal hh s₁ ?_ ?_
      · simp only [add_zero,Int.natCast_succ]; omega
      · intro j hj
        have w := hw j hj
        simp only [add_zero,Int.natCast_succ]; omega
    | succ t =>
      refine ((((pframe h m).cat a s₂).cat (qframe h t q) s₄).cat b s₅).seal hh s₁ ?_ ?_
      · simp only [Int.natCast_add,Int.natCast_succ,add_mul,one_mul]; omega
      · intro j hj
        have w := hw j hj
        simp only [Int.natCast_add,Int.natCast_succ,add_mul,one_mul]; omega

def Good (h r : ℕ) : Prop :=
  let (X,A,Y,B) := terms h r
  if single r then ∀ m, Fits h m (rep X m ++ A)
  else ∀ m t, Fits h (m+t) (word X A Y B m t)

end Shortest.Tel.Master.Legal

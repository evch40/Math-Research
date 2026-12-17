import FiveBase

/-! ## Legality of the uniform odd-girth-five words

Changing a nonempty power of a cyclic block to a single copy preserves
its two seams. Thus the required checks reduce to the four placements
of the two periods, allowing zero copies of either.
-/

namespace Shortest.Tel

private abbrev bit (j : ℕ) (a : ℕ) := a.testBit j
private abbrev apart (x y : Bool) := x = true → y = false

private structure Stretch (a b : List Bool) : Prop where
  first : a.head? = b.head?
  last : a.getLast? = b.getLast?
  adj : b.IsChain apart → a.IsChain apart

private theorem Stretch.same (a : List Bool) : Stretch a a := ⟨rfl,rfl,id⟩

private theorem Stretch.append {a b c d : List Bool} (u : Stretch a b) (v : Stretch c d) :
    Stretch (a ++ c) (b ++ d) := by
  refine ⟨?_,?_,?_⟩
  · rw [List.head?_append,List.head?_append,u.first,v.first]
  · rw [List.getLast?_append,List.getLast?_append,u.last,v.last]
  · rw [List.isChain_append,List.isChain_append]
    rintro ⟨hb, hd, hbd⟩
    exact ⟨u.adj hb,v.adj hd,by rw [u.last,v.first]; exact hbd⟩

private theorem Stretch.cyclic {a b : List Bool} (u : Stretch a b)
    (h : (b ++ b.take 1).IsChain apart) : (a ++ a.take 1).IsChain apart := by
  rw [List.take_one,u.first,← List.take_one]
  exact (u.append (.same (b.take 1))).adj h

private theorem stretch_rep (X : Word) (m j : ℕ)
    (h : ((X ++ X).map (bit j)).IsChain apart) :
    Stretch ((rep X (m+1)).map (bit j)) (X.map (bit j)) := by
  induction m with
  | zero => simp only [rep,List.append_nil]; apply Stretch.same
  | succ m ih =>
    rw [rep, List.map_append]
    have a := (Stretch.same (X.map (bit j))).append ih
    rw [List.map_append] at h
    refine ⟨?_,?_,fun _ => a.adj h⟩
    · rw [a.first,List.head?_append,Option.or_self]
    · rw [a.last,List.getLast?_append,Option.or_self]

private theorem map_pow (X : Word) (m j : ℕ)
    (h : ((X ++ X).map (bit j)).IsChain apart) :
    Stretch ((rep X m).map (bit j)) ((rep X (min 1 m)).map (bit j)) := by
  cases m with
  | zero => exact .same _
  | succ m =>
    rw [Nat.min_eq_left (by omega : 1 ≤ m+1)]
    simpa only [show rep X 1 = X by simp [rep]] using stretch_rep X m j h

private theorem rep_len (W : Word) (m : ℕ) : (rep W m).length = m*W.length := by
  induction m with
  | zero => simp [rep]
  | succ m ih => rw [rep,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

private theorem rep_cnt (W : Word) (m j : ℕ) :
    (rep W m).countP (bit j) = m*W.countP (bit j) := by
  induction m with
  | zero => simp [rep]
  | succ m ih => rw [rep,List.countP_append,ih,Nat.succ_mul,Nat.add_comm]

private theorem mem_pow {W : Word} {m a : ℕ} (h : a ∈ rep W m) : a ∈ W := by
  induction m with
  | zero => simp [rep] at h
  | succ m ih =>
    rw [rep,List.mem_append] at h
    exact h.elim id ih

private def Test (X A Y B : Word) : Prop :=
  X.length = 5 ∧ Y.length = 5 ∧ A.length + B.length = 6 ∧
  (∀ a ∈ (X ++ A ++ Y ++ B), ∀ j < 5,
    a.testBit j = true → a.testBit ((j+1)%5) = false) ∧
  ∀ j < 5, X.countP (bit j) = 2 ∧ Y.countP (bit j) = 2 ∧
    A.countP (bit j) + B.countP (bit j) = 2 ∧
    ((X ++ X).map (bit j)).IsChain apart ∧
    ((Y ++ Y).map (bit j)).IsChain apart ∧
    ∀ m < 2, ∀ t < 2, let l := (word X A Y B m t).map (bit j); (l ++ l.take 1).IsChain apart

local instance (X A Y B : Word) : Decidable (Test X A Y B) := by
  unfold Test
  infer_instance

private theorem test_valid {X A Y B : Word} (h : Test X A Y B) (m t : ℕ) :
    Valid 5 (5*(m+t)+6) (2*(m+t)+2) (word X A Y B m t) := by
  obtain ⟨hx,hy,hab,hi,hc⟩ := h
  constructor
  · simp only [word,List.length_append,rep_len,hx,hy]
    omega
  · intro j hj
    obtain ⟨p,q,r,_⟩ := hc j hj
    change (word X A Y B m t).countP (bit j) = _
    simp only [word,List.countP_append,rep_cnt,p,q]
    omega
  · intro a ha
    apply hi a
    simp only [word,List.mem_append] at ha ⊢
    exact ha.imp_left fun g => g.imp (fun u => u.imp_left mem_pow) mem_pow
  · intro j hj
    obtain ⟨_,_,_,p,q,r⟩ := hc j hj
    have u := (((map_pow X m j p).append (Stretch.same (A.map (bit j)))).append
      (map_pow Y t j q)).append (Stretch.same (B.map (bit j)))
    have v := r (min 1 m) (by omega) (min 1 t) (by omega)
    dsimp only [word] at v ⊢
    simp only [List.map_append] at v ⊢
    exact u.cyclic v

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check_arms : ∀ a ∈ arms, Test a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check_singles : ∀ a ∈ singles, Test a.2.1 a.2.2 a.2.1 [] := by
  decide +kernel

theorem legal_arms {w : ℕ} {X A Y B : Word} (h : (w,X,A,Y,B) ∈ arms) (m t : ℕ) :
    Valid 5 (5*(m+t)+6) (2*(m+t)+2) (word X A Y B m t) :=
  test_valid (check_arms _ h) m t

theorem legal_singles {w : ℕ} {X A : Word} (h : (w,X,A) ∈ singles) (m : ℕ) :
    Valid 5 (5*m+6) (2*m+2) (rep X m ++ A) := by
  simpa only [word,rep,List.append_nil,Nat.add_zero] using test_valid (check_singles _ h) m 0

#print axioms legal_arms
#print axioms legal_singles

end Shortest.Tel


import BFEdges

/-! A common labelling of opposite path pairs. The length-c paths share
their first c−(b mod 2) increments when read in opposite directions.
Thus the same labelling also respects the extra rungs of a ladder. -/
namespace BFN
variable {a b c ℓ m : ℕ}

def Steps (n : ℕ) (P : ℕ → ZMod m) := ∀ i < n, Next (P i) (P (i+1))

theorem Steps.shift {P : ℕ → ZMod m} (h : Steps a P) (d : ZMod m) :
    Steps a (fun i => d + P i) := by
  intro i hi
  dsimp only
  rcases h i hi with e|e
  · left
    rw [e,add_assoc]
  · right
    rw [e,add_assoc]

theorem Steps.rev {P : ℕ → ZMod m} (h : Steps a P) :
    Steps a (fun i => P (a-i)) := by
  intro i hi
  have e := (h (a-(i+1)) (by omega)).symm
  rw [show a-(i+1)+1=a-i by omega] at e
  exact e

theorem Steps.parity (m b : ℕ) : Steps b (fun i => ((i%2 : ℕ) : ZMod m)) := by
  intro i _
  by_cases h : i%2=0
  · right
    simp [h,show (i+1)%2=1 by omega]
  · left
    simp [show i%2=1 by omega,show (i+1)%2=0 by omega]

private theorem route (a n p : ℕ) (hi : a ≤ n+p) (lo : p ≤ n+a)
    (par : (n+a+p)%2 = 0) :
    ∃ Q : ℕ → ZMod p, Q 0 = 0 ∧ Q n = a ∧ Steps n Q := by
  let t := (n+a-p)/2
  have ht : 2*t+p=n+a := by dsimp [t]; omega
  have tn : t≤n := by omega
  let Q (i : ℕ) : ZMod p := 2 * ↑(min t i) - i
  refine ⟨Q,by simp [Q],?_,?_⟩
  · have eq : ((2*t+p:ℕ):ZMod p)=((n+a:ℕ):ZMod p) := congrArg _ ht
    rw [Nat.cast_add, Nat.cast_mul,ZMod.natCast_self,Nat.cast_add,add_zero] at eq
    simp only [Q,min_eq_left tn]
    rw [show (2:ZMod p)*↑t = ↑n+↑a by simpa using eq]
    ring
  · intro i _
    by_cases lt : i < t
    · right
      simp only [Q,min_eq_right lt.le,min_eq_right (show i+1≤t by omega),Nat.cast_add,Nat.cast_one]
      ring
    · left
      have h : t ≤ i := by omega
      simp only [Q,min_eq_left h,min_eq_left (by omega : t ≤ i+1),Nat.cast_add,Nat.cast_one]
      ring

theorem diagonal (hba : b ≤ a) (hac : a ≤ c) (hb : 1 ≤ b)
    (hk : b+(2*ℓ+1) ≤ a+b+c) (par : (a+b+c)%2=1) :
    ∃ P Q : ℕ → ZMod (2*ℓ+1),
      P 0=0 ∧ P c=a+((b%2:ℕ):ZMod (2*ℓ+1)) ∧
      Q 0=a ∧ Q c=((b%2:ℕ):ZMod (2*ℓ+1)) ∧
      Steps c P ∧ Steps c Q ∧
      (b=1 → ∀ i ≤ c, Next (P i) (Q (c-i))) := by
  have h : b+b%2≤a+b+c-(2*ℓ+1) := by omega
  by_cases e : b%2=0
  · obtain ⟨R,r0,rc,st⟩ := route a c (2*ℓ+1) (by omega) (by omega) (by omega)
    refine ⟨R,fun i => R (c-i),r0,?_,?_,?_,st,st.rev,fun hb => by omega⟩
    · simp [rc,e]
    · simpa using rc
    · simp [r0,e]
  · have e' : b%2=1 := by omega
    obtain ⟨R,r0,rc,st⟩ := route a (c-1) (2*ℓ+1) (by omega) (by omega) (by omega)
    let P (i : ℕ) := if i < c then R i else (a:ZMod (2*ℓ+1))+1
    let S (i : ℕ) := if i < c then R i + 1 else (a:ZMod (2*ℓ+1))
    have ps : Steps c P := by
      intro i hi
      by_cases hh : i+1 < c
      · simpa only [P,ite_eq_left hh,ite_eq_left hi] using st i (by omega)
      · right
        simp only [P,ite_eq_right hh,ite_eq_left hi]
        rw [show i=c-1 by omega,rc]
    have ss : Steps c S := by
      intro i hi
      by_cases hh : i+1 < c
      · rcases st i (by omega) with t|t
        · left
          simp only [S,ite_eq_left hh,ite_eq_left hi,t]
        · right
          simp only [S,ite_eq_left hh,ite_eq_left hi,t]
      · left
        simp only [S,ite_eq_right hh,ite_eq_left hi]
        rw [show i=c-1 by omega,rc]
    refine ⟨P,fun i => S (c-i),?_,?_,?_,?_,ps,ss.rev,?_⟩
    · simp [P,show 0 < c by omega,r0]
    · simp [P,e']
    · simp [S]
    · simp [S,show 0 < c by omega,r0,e']
    · intro _ i hi
      dsimp only
      rw [Nat.sub_sub_self hi]
      by_cases l : i < c
      · right
        simp [P,S,l]
      · left
        simp [P,S,l]

end BFN

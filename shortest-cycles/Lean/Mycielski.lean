import MycPhase

/-! Read off the unique defect from a monotone normalized phase. -/
namespace Mycielski

variable {N r n : Nat} {f : Nat → V}
def EdgePhase (N r : Nat) (f : Nat → V) (i : Nat) : Prop :=
  Arc N r (f i) (f (i+1)) ↔ ((f 0).1+i)%2=0

theorem edge_phase (hN : 3 ≤ N) (hc : Closed (Adj N r) n f)
    (hn : Normal N f n) {i : Nat} (hi : i<n) :
    (EdgePhase N r f i ↔ Phase N f i) ∨
    (EdgePhase N r f i ↔ Phase N f (i+1)) := by
  have had := hc.2 i hi
  have hs := had.2.2.1
  simp only [EdgePhase, Arc, had, true_and, Phase]
  rcases hs with hs | hs | hs
  · left
    have hx := had.1.1
    have hw : W N (f i) ↔ (f i).1%2=0 := by unfold W; omega
    have hcw := hn.1 i hi (by omega)
    have hncc : ¬CW N (f (i+1)).1 (f i).1 := by unfold CW at hcw ⊢; omega
    simp [Dir, hs.1, hs.2, hw, hcw, hncc]
  · left
    have hd : Dir N (f i) (f (i+1)) ↔ Up N (f i) := by
      simp [Dir, show (f i).2 < (f (i+1)).2 by omega,
        show ¬(f (i+1)).2 < (f i).2 by omega,
        show (f i).2 ≠ (f (i+1)).2 by omega]
    rw [hd]
    unfold Up
    by_cases hw : W N (f i) <;> simp [hw] <;> omega
  · right
    have hd : Dir N (f i) (f (i+1)) ↔ ¬Up N (f (i+1)) := by
      simp [Dir, show (f (i+1)).2 < (f i).2 by omega,
        show ¬(f i).2 < (f (i+1)).2 by omega,
        show (f i).2 ≠ (f (i+1)).2 by omega]
    rw [hd]
    unfold Up
    by_cases hw : W N (f (i+1)) <;> simp [hw] <;> omega

theorem phase_mono (hN : 3 ≤ N) (hc : Closed (Adj N r) n f)
    (hn : Normal N f n) {i j : Nat} (hij : i ≤ j) (hj : j < n) :
    EdgePhase N r f j → EdgePhase N r f i := by
  have vert {a b : Nat} (h : a ≤ b) (h' : b ≤ n) : Phase N f b → Phase N f a := by
    induction b with
    | zero => simp [show a=0 by omega]
    | succ b ih =>
      by_cases hab : a ≤ b
      · exact fun z => ih hab (by omega) (hn.2 b h' z)
      · simp [show a=b+1 by omega]
  by_cases eq : i = j
  · exact eq ▸ id
  rcases edge_phase hN hc hn (show i<n by omega) with h|h <;>
    rcases edge_phase hN hc hn hj with h'|h' <;> rw [h, h'] <;> exact vert (by omega) (by omega)

theorem monotone_defect (R : V → V → Prop) (f : Nat → V) (e : Nat)
    (ho : n%2=1)
    (P : Nat → Prop) (hP : ∀ i, P i ↔ (R (f i) (f (i+1)) ↔ (e+i)%2=0))
    (hm : ∀ i j, i ≤ j → j < n → P j → P i) :
    One R n f := by
  have inner (i : Nat) (h : i+1<n) : Defect R n f i ↔ P i ∧ ¬P (i+1) := by
    have h₁ := hm i (i+1) (by omega) h
    have h₂ : (e+(i+1))%2=0 ↔ ¬(e+i)%2=0 := by omega
    simp only [Defect, ite_eq_right (show i+1≠n by omega)]
    rw [hP i, hP (i+1), h₂]
    rw [hP (i+1), hP i, h₂] at h₁
    grind
  have last : Defect R n f (n-1) ↔ (P 0 → P (n-1)) := by
    have h₁ := hm 0 (n-1) (by omega) (by omega)
    have h₂ : (e+(n-1))%2=0 ↔ (e+0)%2=0 := by omega
    simp only [Defect, ite_eq_left (show n-1+1=n by omega)]
    rw [hP (n-1), hP 0, h₂]
    rw [hP (n-1), hP 0, h₂] at h₁
    grind
  by_cases h : P 0 → P (n-1)
  · refine ⟨n-1, by omega, last.mpr h, ?_⟩
    intro i hi hd
    by_cases h' : i+1<n
    · obtain ⟨h₁,h₂⟩ := (inner i h').mp hd
      exact (h₂ (hm (i+1) (n-1) (by omega) (by omega)
        (h (hm 0 i (by omega) hi h₁)))).elim
    · omega
  have ex : ∃ i, i+1<n ∧ Defect R n f i := by
    apply Classical.byContradiction
    intro HX
    apply h
    intro h₀
    have allp (i : Nat) (hi : i<n) : P i := by
      induction i with
      | zero => assumption
      | succ i ih =>
        apply Classical.byContradiction
        exact fun h' => HX ⟨i, hi, (inner i hi).mpr ⟨ih (by omega), h'⟩⟩
    exact allp _ (by omega)
  obtain ⟨j,hj,hd⟩ := ex
  refine ⟨j,by omega,hd,?_⟩
  intro i hi hd'
  by_cases h' : i+1<n
  · obtain ⟨h₁,h₂⟩ := (inner i h').mp hd'
    obtain ⟨h₃,h₄⟩ := (inner j hj).mp hd
    have hu : ¬i+1≤j := fun z => h₂ (hm _ _ z (by omega) h₃)
    have hv : ¬j+1≤i := fun z => h₄ (hm _ _ z (by omega) h₁)
    omega
  · rw [show i = n-1 by omega] at hd'
    exact (h (last.mp hd')).elim

theorem short_one (hN : 3 ≤ N) (hr : 1 ≤ r) (hc : Closed (Adj N r) n f)
    (ho : n%2=1) (hn : n ≤ N) (hn' : n ≤ 2*r+1) :
    n = min N (2*r+1) ∧ Alternating (Arc N r) n f := by
  obtain ⟨t,ht,rev,hb⟩ := get_base hr ho hc
  have h := read_ok hc ht rev
  obtain ⟨heq,hnorm⟩ := short_normal h hb hr ho hn hn'
  exact ⟨heq,t,ht,rev,monotone_defect _ _ ((readEdge n t rev f 0).1) ho
    (EdgePhase N r (readEdge n t rev f)) (fun _ => Iff.rfl)
    (fun _ _ => phase_mono hN h hnorm)⟩

/-- Cyclic permutation of directed edge indices under a change of start
and direction. The following lemmas remove any convention about choosing
the favorable reading of a circuit. -/
def next (n i : Nat) : Nat := if i+1 = n then 0 else i+1
def ix (n t : Nat) (rev : Bool) (i : Nat) : Nat :=
  if rev then (if i ≤ t then t-i else n+t-i)
  else (if t+i<n then t+i else t+i-n)
def bend (n t : Nat) (rev : Bool) (i : Nat) : Nat :=
  ix n t rev (if rev then next n i else i)

theorem bend_lt {t j : Nat} (ht : t<n) (hj : j<n) (rev : Bool) :
    bend n t rev j < n := by
  cases rev <;> simp only [bend, ix, next, Bool.false_eq_true, ↓reduceIte] <;>
    (repeat' split) <;> omega

theorem bend_surj {t i : Nat} (ht : t<n) (hi : i<n) (rev : Bool) :
    ∃ j, j<n ∧ bend n t rev j=i := by
  cases rev
  · refine ⟨if t ≤ i then i-t else n+i-t, ?_⟩
    simp only [bend, ix, Bool.false_eq_true, ↓reduceIte]
    (repeat' split) <;> omega
  · refine ⟨if i<t then t-i-1 else n+t-i-1, ?_⟩
    simp only [bend, ix, next, ↓reduceIte]
    (repeat' split) <;> omega

def Goes (R : V → V → Prop) (f : Nat → V) (i : Nat) := R (f i) (f (i+1))

theorem read_goes {t i : Nat} (hc : Closed (Adj N r) n f) (ht : t<n) (hi : i<n)
    (ho : Orients (Adj N r) (Arc N r)) (rev : Bool) :
    Goes (Arc N r) (readEdge n t rev f) i ↔
      (if rev then ¬Goes (Arc N r) f (ix n t rev i)
       else Goes (Arc N r) f (ix n t rev i)) := by
  cases rev
  · simp only [Goes, readEdge, ix, Bool.false_eq_true, ↓reduceIte]
    by_cases h : t+i<n
    · simp [h, show t+i ≤ n by omega, show t+(i+1) ≤ n by omega, Nat.add_assoc]
    by_cases e : t+i=n
    · simp [e, hc.1, show ¬t+(i+1)≤n by omega, show t+(i+1)-n=1 by omega]
    simp [h, show ¬t+i≤n by omega, show ¬t+(i+1)≤n by omega,
      show t+(i+1)-n=t+i-n+1 by omega]
  · simp only [Goes, readEdge, ix, ↓reduceIte]
    by_cases h : i≤t
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left h,
        show t+1-i=t-i+1 by omega, show t+1-(i+1)=t-i by omega]
      exact ho.2 _ _ (hc.2 _ (by omega)).symm
    have h₀ : f (if i≤t+1 then t+1-i else n+t+1-i) = f (n+t-i+1) := by
      by_cases h' : i = t+1
      · rw [ite_eq_left (by omega), show t+1-i=0 by omega, show n+t-i+1=n by omega,
          hc.1]
      · rw [ite_eq_right (by omega), show n+t+1-i=n+t-i+1 by omega]
    rw [← apply_ite f, h₀, ite_eq_right (by omega), ite_eq_right h,
      show n+t+1-(i+1)=n+t-i by omega]
    exact ho.2 _ _ (hc.2 _ (by omega)).symm

theorem defect_goes (R : V → V → Prop) (f : Nat → V) (n i : Nat) :
    Defect R n f i ↔ (Goes R f i ↔ Goes R f (next n i)) := by
  unfold Defect Goes next
  split <;> rfl

theorem read_defect {t i : Nat} (hc : Closed (Adj N r) n f) (ht : t<n) (hi : i<n)
    (ho : Orients (Adj N r) (Arc N r)) (rev : Bool) :
    Defect (Arc N r) n (readEdge n t rev f) i ↔ Defect (Arc N r) n f (bend n t rev i) := by
  have hj : next n i<n := by unfold next; split <;> omega
  rw [defect_goes, defect_goes, read_goes hc ht hi ho, read_goes hc ht hj ho]
  cases rev
  · have h : ix n t false (next n i)=next n (ix n t false i) := by
      simp only [ix, next, Bool.false_eq_true, ↓reduceIte]
      (repeat' split) <;> omega
    simp only [bend, Bool.false_eq_true, ↓reduceIte, h]
  · have h : next n (ix n t true (next n i))=ix n t true i := by
      simp only [ix, next, ↓reduceIte]
      (repeat' split) <;> omega
    simp only [bend, ↓reduceIte, h]
    grind

theorem uncut (hc : Closed (Adj N r) n f) (ho : Orients (Adj N r) (Arc N r))
    (h : Alternating (Arc N r) n f) : One (Arc N r) n f := by
  obtain ⟨t,ht,rev,j,hj,hd,hu⟩ := h
  refine ⟨bend n t rev j, bend_lt ht hj rev, (read_defect hc ht hj ho rev).mp hd, ?_⟩
  intro i hi hd'
  obtain ⟨k,hk,rfl⟩ := bend_surj ht hi rev
  rw [hu k hk ((read_defect hc ht hk ho rev).mpr hd')]

theorem odd_girth (hN : 3 ≤ N) (hNo : N%2=1) (hr : 1 ≤ r) :
    (∃ f, Shortest (Adj N r) (min N (2*r+1)) f) ∧
    ∀ n f, Shortest (Adj N r) n f → n = min N (2*r+1) := by
  have hlo (m : Nat) (g : Nat → V) (hg : OddCycle (Adj N r) m g) : min N (2*r+1) ≤ m := by
    by_cases h : m < min N (2*r+1)
    · have h' := (short_one hN hr hg.2.1 hg.1 (by omega) (by omega)).1
      omega
    · omega
  have hcycle : ∃ f, OddCycle (Adj N r) (min N (2*r+1)) f := by
    by_cases h : N≤2*r+1
    · rw [show min N (2*r+1)=N by omega]
      exact ⟨_, ring_ok hN hNo hr⟩
    · rw [show min N (2*r+1)=2*r+1 by omega]
      exact ⟨_, climb_ok hN hr⟩
  obtain ⟨g,hg⟩ := hcycle
  exact ⟨⟨g,hg,hlo⟩,fun m p hp => Nat.le_antisymm (hp.2 _ _ hg) (hlo m p hp.1)⟩

theorem lower_endpoint (hN : 3 ≤ N) (hNo : N%2=1) (hr : 1 ≤ r) :
    Orients (Adj N r) (Arc N r) ∧ ∀ n f, Shortest (Adj N r) n f → One (Arc N r) n f := by
  have ho := arc_orients hN hr
  refine ⟨ho,?_⟩
  intro m g hg
  have h := (odd_girth hN hNo hr).2 m g hg
  exact uncut hg.1.2.1 ho (short_one hN hr hg.1.2.1 hg.1.1 (by omega) (by omega)).2

/-- Almási and Simonyi, Question 4, including every height, not only k. -/
theorem all_heights (k r : Nat) (hk : 1≤k) (hr : 1≤r) :
    ∃ R, Orients (Adj (2*k+1) r) R ∧
      ∀ n f, Shortest (Adj (2*k+1) r) n f → One R n f := by
  exact ⟨_, lower_endpoint (by omega) (by omega) hr⟩

#print axioms odd_girth
#print axioms lower_endpoint
#print axioms all_heights
end Mycielski

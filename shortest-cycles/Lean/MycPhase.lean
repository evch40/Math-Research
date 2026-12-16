import MycBase

/-! Shape and normalized phases on short odd closed walks. -/
namespace Mycielski
variable {N r n : Nat} {a b : V} {f : Nat → V}

def Phase (N : Nat) (f : Nat → V) (i : Nat) : Prop :=
  W N (f i) ↔ ((f 0).1+i+(f i).2)%2 = 0
def Normal (N : Nat) (f : Nat → V) (n : Nat) : Prop :=
  (∀ i, i<n → (f i).2=(f (i+1)).2 → CW N (f i).1 (f (i+1)).1) ∧
  (∀ i, i<n → Phase N f (i+1) → Phase N f i)

theorem ascent (hc : Closed (Adj N r) n f) {i j : Nat} (hij : i ≤ j) (hj : j ≤ n)
    (ha : (f j).2+i=(f i).2+j) (w : W N (f i)) : W N (f j) := by
  induction j with
  | zero => rwa [show i = 0 by omega] at w
  | succ j ih =>
    by_cases h : i ≤ j
    · have h₁ := dist hc h (by omega)
      have h₂ := (hc.2 j hj).2.2.1
      exact mark_up (hc.2 j hj) (by omega) (ih h (by omega) (by omega))
    · rwa [show i = j+1 by omega] at w

theorem descent (hc : Closed (Adj N r) n f) {i j : Nat} (hij : i ≤ j) (hj : j ≤ n)
    (ha : (f i).2+i=(f j).2+j) (w : W N (f j)) : W N (f i) := by
  induction j with
  | zero => rwa [show i = 0 by omega]
  | succ j ih =>
    by_cases h : i ≤ j
    · have h₁ := dist hc h (by omega)
      have h₂ := (hc.2 j hj).2.2.1
      exact ih h (by omega) (by omega) (mark_up (hc.2 j hj).symm (by omega) w)
    · rwa [show i = j+1 by omega]

theorem apex_normal (hc : Closed (Adj N r) n f) (hb : Base N f)
    (hr : 1 ≤ r) (hn : n ≤ 2*r+1) (ht : ∃ t, t ≤ n ∧ (f t).2 = r) :
    n = 2*r+1 ∧ Normal N f n := by
  obtain ⟨t, ht, H⟩ := ht
  obtain ⟨hz, hu, hcw⟩ := hb
  have he : (f n).2 = 0 := by rw [hc.1, hz]
  have h₀ : 1 ≤ t := by
    by_cases h : t=0
    · rw [h] at H
      omega
    · omega
  have h₁ := dist hc h₀ ht
  have h₂ := dist hc ht (Nat.le_refl n)
  have hn' : n = 2*r+1 := by omega
  have asc (i : Nat) (h : 1 ≤ i) (h' : i ≤ t) : (f i).2+1 = i := by
    have a := dist hc h (by omega)
    have b := dist hc h' ht
    omega
  have des (i : Nat) (h : t ≤ i) (h' : i ≤ n) : (f i).2+i = n := by
    have a := dist hc h h'
    have b := dist hc h' (Nat.le_refl n)
    omega
  refine ⟨hn', ?_, ?_⟩
  · intro i hi heq
    by_cases h : i = 0
    · subst i; exact hcw
    by_cases h' : i < t
    · have a := asc i (by omega) (by omega)
      have b := asc (i+1) (by omega) h'
      omega
    · have a := des i (by omega) (by omega)
      have b := des (i+1) (by omega) hi
      omega
  intro i hi
  unfold Phase
  by_cases h : i = 0
  · subst i
    have hx := (hc.2 0 hi).1.1
    unfold W
    omega
  by_cases h' : i < t
  · have a := asc i (by omega) (by omega)
    have b := asc (i+1) (by omega) h'
    have grow := mark_up (hc.2 i hi) (by omega)
    by_cases heven : (f 0).1%2=0
    · have hne : ((f 0).1+i+(f i).2)%2 ≠ 0 := by omega
      have hne' : ((f 0).1+(i+1)+(f (i+1)).2)%2 ≠ 0 := by omega
      grind
    · have hw : W N (f 1) := by unfold W; unfold CW at hcw; omega
      have hpos := ascent hc (show 1 ≤ i by omega) (by omega) (by omega) hw
      exact fun _ => iff_of_true hpos (by omega)
  · have a := des i (by omega) (by omega)
    have b := des (i+1) (by omega) hi
    have fall := mark_up (hc.2 i hi).symm (by omega)
    by_cases heven : (f 0).1%2=0
    · have hw : W N (f n) := by rw [hc.1]; unfold W; omega
      have hp := descent hc (show i+1 ≤ n by omega) (by omega) (by omega) hw
      have hne : ((f 0).1+(i+1)+(f (i+1)).2)%2 ≠ 0 := by omega
      exact fun h => (hne (h.mp hp)).elim
    · exact fun h => iff_of_true (fall (h.mpr (by omega))) (by omega)

instance (N x y : Nat) : Decidable (CW N x y) := by unfold CW; infer_instance

/-- Number of clockwise steps in the initial i edges. -/
def wins (N : Nat) (f : Nat → V) : Nat → Nat
  | 0 => 0
  | i+1 => if CW N (f i).1 (f (i+1)).1 then wins N f i + 1 else wins N f i

theorem wins_bounds (i : Nat) : wins N f i ≤ i := by
  induction i with
  | zero => simp [wins]
  | succ i ih => rw [wins]; split <;> omega

theorem wins_mono {i j : Nat} (hij : i ≤ j) :
    wins N f i ≤ wins N f j ∧ wins N f j + i ≤ wins N f i + j := by
  induction j with
  | zero => simp [show i=0 by omega]
  | succ j ih =>
    by_cases h : i ≤ j
    · obtain ⟨h₁,h₂⟩ := ih h
      rw [wins]
      split <;> omega
    · simp [show i=j+1 by omega]

def Turns (N : Nat) (f : Nat → V) (i : Nat) : Prop :=
  (f i).1+i = (f 0).1+2*wins N f i ∨
  (f i).1+i+N = (f 0).1+2*wins N f i ∨
  (f i).1+i = (f 0).1+2*wins N f i+N

theorem turn_abs {x y p b i : Nat} (hb : b<N) (hi : i<N) (hp : p ≤ i)
    (h : x+i = b+2*p ∨ x+i+N = b+2*p ∨ x+i = b+2*p+N)
    (h' : CW N x y ∨ CW N y x) :
    let q := if CW N x y then p+1 else p
    y+(i+1)=b+2*q ∨ y+(i+1)+N=b+2*q ∨ y+(i+1)=b+2*q+N := by
  dsimp only
  split
  · next hcw => unfold CW at hcw; omega
  · next hcw => have hcc := h'.resolve_left hcw; unfold CW at hcc; omega

theorem turns_ok (hc : Closed (Adj N r) n f)
    (hpos : 1 ≤ n) (hn : n ≤ N) (ha : ∀ t, t ≤ n → (f t).2 ≠ r)
    {i : Nat} (hi : i ≤ n) : Turns N f i := by
  induction i with
  | zero => simp [Turns, wins]
  | succ i ih =>
    have h := (hc.2 i hi).2.2.2
    have h' := (h.resolve_left (ha i (by omega))).resolve_left (ha (i+1) hi)
    unfold Turns
    rw [wins]
    exact turn_abs (hc.2 0 hpos).1.1 (by omega : i<N)
      (wins_bounds i) (ih (by omega)) h'

theorem clockwise (hc : Closed (Adj N r) n f) (hb : Base N f)
    (ho : n%2=1) (hn : n ≤ N) (ha : ∀ t, t ≤ n → (f t).2 ≠ r) :
    n=N ∧ (∀ i, i<n → CW N (f i).1 (f (i+1)).1) ∧
      (∀ i, i≤n → (f i).1 = (f 0).1+i ∨ (f i).1+N = (f 0).1+i) := by
  have hfirst : wins N f 1 = 1 := by simp [wins, hb.2.2]
  have hturn := turns_ok hc (by omega) hn ha (Nat.le_refl n)
  unfold Turns at hturn
  have hx : (f n).1 = (f 0).1 := by rw [hc.1]
  have hbound := wins_bounds (N:=N) (f:=f) n
  have hp := wins_mono (N:=N) (f:=f) (show 1 ≤ n by omega)
  have heq : wins N f n = n := by omega
  have allp (i : Nat) (hi : i ≤ n) : wins N f i = i := by
    have h := wins_mono (N:=N) (f:=f) hi
    have h' := wins_bounds (N:=N) (f:=f) i
    omega
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi
    have h := allp (i+1) hi
    rw [wins] at h
    have h' := allp i (by omega)
    split at h <;> first | assumption | omega
  · intro i hi
    have h := turns_ok hc (by omega) hn ha hi
    unfold Turns at h
    have h' := allp i hi
    by_cases h'' : i = n
    · subst i; omega
    · have hf := (hc.2 i (by omega)).1.1
      omega

/-- In the lifted circuit the two endpoints X - h, X + h travel rightwards.
Before the seam the phase is true, after it false, and in the straddling
interval it is dictated by the (unchanging) endpoint parity. -/
def Zone (N X h : Nat) : Prop := X+h<N ∨ (X<N+h ∧ (X+h)%2=0)

theorem zone_eq {X : Nat} (ho : N%2=1) (hx : a.1<N)
    (hu : a.1=X ∨ a.1+N=X) (hb : a.2 ≤ X) (he : X+a.2<2*N) :
    (W N a ↔ (X+a.2)%2=0) ↔ Zone N X a.2 := by
  unfold W Zone
  rcases hu with h|h <;> omega

theorem zone_mono {X i j : Nat} (h : (i=0 ∧ j=0) ∨ i+1=j ∨ j+1=i) :
    Zone N (X+1) j → Zone N X i := by
  unfold Zone
  rcases h with h|h|h <;> omega

theorem projected_normal (hc : Closed (Adj N r) n f) (hb : Base N f)
    (ho : n%2=1) (hn : n ≤ N) (ha : ∀ t, t ≤ n → (f t).2 ≠ r) :
    n=N ∧ Normal N f n := by
  obtain ⟨heq, hcw, ht⟩ := clockwise hc hb ho hn ha
  refine ⟨heq, fun i hi _ => hcw i hi, ?_⟩
  have hz := hb.1
  have he : (f n).2 = 0 := by rw [hc.1, hz]
  have h₀ := (hc.2 0 (by omega)).1.1
  have phase (i : Nat) (hi : i ≤ n) : Phase N f i ↔ Zone N ((f 0).1+i) (f i).2 := by
    have h₁ := dist hc (Nat.zero_le i) hi
    have h₂ := dist hc hi (Nat.le_refl n)
    have hx : (f i).1<N := by
      by_cases h : i = n
      · rw [h, hc.1]; exact h₀
      · exact (hc.2 i (by omega)).1.1
    exact zone_eq (by omega) hx (ht i hi) (by omega) (by omega)
  intro i hi
  rw [phase (i+1) hi, phase i (by omega)]
  exact zone_mono (hc.2 i hi).2.2.1

theorem short_normal (hc : Closed (Adj N r) n f) (hb : Base N f)
    (hr : 1 ≤ r) (ho : n%2=1) (hn : n ≤ N) (hn' : n ≤ 2*r+1) :
    n = min N (2*r+1) ∧ Normal N f n := by
  by_cases h : ∃ t, t ≤ n ∧ (f t).2 = r
  · obtain ⟨heq, ha⟩ := apex_normal hc hb hr hn' h
    exact ⟨by omega, ha⟩
  · obtain ⟨heq, ha⟩ := projected_normal hc hb ho hn
      (fun t ht heq => h ⟨t, ht, heq⟩)
    exact ⟨by omega, ha⟩

end Mycielski

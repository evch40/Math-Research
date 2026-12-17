import BFStretch

/-!
# Three pairs of equal opposite threads

A box with side lengths a,b,c, restricted to its edges, modulo the
antipodal involution. The four corner classes are O,X,Y,Z.
From each corner one can measure a distance modulo antipodes: a
number d represents either d or a+b+c-d. This gives a lower bound for
odd closed walks without first reducing them to simple cycles.
-/

namespace BFN.Box

open Subdivision

abbrev Corner := Bool × Bool
abbrev Axis := Option Bool
abbrev Slot := Axis × Bool

abbrev O : Corner := (false,false)
abbrev X : Corner := (false,true)
abbrev Y : Corner := (true,false)
abbrev Z : Corner := (true,true)

def base : Slot → Corner
  | (_,false) => O
  | (none,true) => Y
  | (some _,true) => X

def tip : Slot → Corner
  | (none,false) => X
  | (some false,false) => Y
  | (some true,true) => Y
  | _ => Z

def len (a b c : ℕ) : Slot → ℕ
  | (none,_) => a
  | (some false,_) => b
  | (some true,_) => c

abbrev BoxV (a b c : ℕ) :=
  Corner ⊕ (Σ e : Slot, Fin (len a b c e - 1))

variable {a b c g i j n m : ℕ} {e : Slot} {o : Corner} {u v : BoxV a b c}

theorem card (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    Fintype.card (BoxV a b c)+2 = 2*(a+b+c) := by
  unfold BoxV Corner Slot Axis
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,Fintype.card_bool,
    Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool]
  simp only [Fintype.sum_bool,Fintype.card_fin]
  simp only [len]
  omega

def point (a b c : ℕ) (e : Slot) (i : ℕ) : BoxV a b c :=
  if h : i=0 then .inl (base e)
  else if k : i<len a b c e then .inr ⟨e,⟨i-1,by omega⟩⟩ else .inl (tip e)

def Edge (a b c : ℕ) (u v : BoxV a b c) : Prop :=
  ∃ (e : Slot) (i : ℕ), i < len a b c e ∧
    ((u=point a b c e i ∧ v=point a b c e (i+1)) ∨
     (v=point a b c e i ∧ u=point a b c e (i+1)))

theorem sym : ∀ ⦃u v⦄, Edge a b c u v → Edge a b c v u := by
  rintro _ _ ⟨e,i,hi,p⟩
  exact ⟨e,i,hi,p.symm⟩

def dist (a b c : ℕ) (u v : Corner) : ℕ :=
  if u.1=v.1 then if u.2=v.2 then 0 else a else if u.2=v.2 then b else c

def measure (a b c : ℕ) (o : Corner) (e : Slot) (i : ℕ) : ℕ :=
  if o=tip e then len a b c e-i else dist a b c o (base e)+i

def height (o : Corner) : BoxV a b c → ℕ
  | .inl v => dist a b c o v
  | .inr ⟨e,k⟩ => measure a b c o e (k.val+1)

theorem endpoints (a b c : ℕ) (o : Corner) (e : Slot) :
    measure a b c o e 0 = dist a b c o (base e) ∧
    ((measure a b c o e (len a b c e) = dist a b c o (tip e)) ∨
     measure a b c o e (len a b c e) + dist a b c o (tip e) = a+b+c) := by
  rcases o with ⟨_|_,_|_⟩ <;> rcases e with ⟨_|(_|_),_|_⟩ <;>
    simp [base,tip,len,O,X,Y,Z,measure,dist] <;> omega

def Hit (g n d : ℕ) : Prop :=
  (d ≤ n ∧ d%2=n%2) ∨ (g-d ≤ n ∧ (g-d)%2=n%2)

theorem hit_point (o : Corner) (hi : i≤len a b c e) :
    Hit (a+b+c) n (height o (point a b c e i)) ↔
      Hit (a+b+c) n (measure a b c o e i) := by
  obtain ⟨h,k⟩ := endpoints a b c o e
  unfold point
  split
  · rename_i h₀
    rw [h₀,h,height]
  split
  · rw [height]
    dsimp only
    rw [Nat.sub_add_cancel (show 1 ≤ i by omega)]
  · rw [show i=len a b c e by omega,height]
    rcases k with q | q
    · rw [q]
    · unfold Hit; omega

theorem pace (o : Corner) (hi : i ≤ len a b c e) (hj : j ≤ len a b c e)
    (adj : Line i j) (p : Hit (a+b+c) n (height o (point a b c e i))) :
    Hit (a+b+c) (n+1) (height o (point a b c e j)) := by
  rw [hit_point o hi] at p
  rw [hit_point o hj]
  have k := (endpoints a b c o e).2
  have d : dist a b c o (tip e) ≤ a+b+c := by
    unfold dist; split <;> split <;> omega
  have t : measure a b c o e (len a b c e) ≤ a+b+c := by omega
  have L : len a b c e ≤ a+b+c := by
    rcases e with ⟨_|(_|_),_⟩ <;> simp [len] <;> omega
  unfold Hit at p ⊢
  unfold measure at p t ⊢
  unfold Line at adj
  by_cases ht : o=tip e <;> simp only [ht,ite_true,ite_false] at p t ⊢ <;> omega

theorem step (o : Corner) (h : Edge a b c u v) (p : Hit (a+b+c) n (height o u)) :
    Hit (a+b+c) (n+1) (height o v) := by
  obtain ⟨e,i,hi,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ := h
  · exact pace o hi.le hi (.inl rfl) p
  · exact pace o hi hi.le (.inr rfl) p

theorem move (o : Corner) (w : Walk (Edge a b c) m u v)
    (p : Hit (a+b+c) n (height o u)) : Hit (a+b+c) (n+m) (height o v) := by
  induction w generalizing n with
  | nil => exact p
  | @cons m a b c e _ ih =>
    rw [show n+(m+1)=n+1+m by omega]
    exact ih (step o e p)

def corner (u : BoxV a b c) := ∃ x, u=.inl x

def index : BoxV a b c → ℕ
  | .inl _ => 0
  | .inr ⟨_,k⟩ => k.val+1

theorem index_point (h : ¬corner (point a b c e i)) :
    index (point a b c e i) = i := by
  unfold point at h ⊢
  split at h
  · exact False.elim (h ⟨_,rfl⟩)
  · rename_i hi
    rw [dite_eq_right hi]
    split at h
    · rename_i t
      rw [dite_eq_left t,index]
      exact Nat.sub_add_cancel (show 1 ≤ i by omega)
    · exact False.elim (h ⟨_,rfl⟩)

theorem away (u v : BoxV a b c) (e : Edge a b c u v) (nu : ¬corner u) (nv : ¬corner v) :
    Line (index u) (index v) := by
  obtain ⟨e,i,_,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ := e <;>
    rw [index_point nu,index_point nv] <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem odd_bound (w : Walk (Edge a b c) n u u) (ho : n%2=1) : a+b+c ≤ n := by
  rcases recenter corner index away w with line|⟨_,⟨x,rfl⟩,p⟩
  · have := line_parity line; omega
  have start : Hit (a+b+c) 0 (height x (Sum.inl x : BoxV a b c)) := by
    simp [height,dist,Hit]
  have fin := move x p start
  simp only [height,dist,ite_true,Hit] at fin
  omega

theorem thread (a b c : ℕ) (e : Slot) (hi : i≤len a b c e) :
    Walk (Edge a b c) i (.inl (base e)) (point a b c e i) := by
  induction i with
  | zero => exact .nil _
  | succ i ih =>
    exact (ih (by omega)).snoc ⟨e,i,hi,Or.inl ⟨rfl,rfl⟩⟩

theorem between (a b c : ℕ) (e : Slot) (hl : 0<len a b c e) :
    Walk (Edge a b c) (len a b c e) (.inl (base e)) (.inl (tip e)) := by
  have q := thread a b c e le_rfl
  rw [point,dite_eq_right (by omega : len a b c e ≠ 0),dite_eq_right (by omega :
    ¬len a b c e<len a b c e)] at q
  exact q

#print axioms odd_bound
end BFN.Box

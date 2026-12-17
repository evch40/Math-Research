import BFGirth

/-!
# Odd subdivisions

A state at an internal vertex keeps one possible endpoint of entry,
a base walk to that endpoint, and the unspent distance to the current
vertex. Backtracking costs an even number of steps. This avoids any
assumption of injectivity or minimality of the supplied odd walk.
-/

namespace BFN.Subdivision

abbrev SV (h r : ℕ) := MV h ⊕ (MS h × Fin (r-1))

variable {h r : ℕ} {e : MS h} {i n m : ℕ} {u v : SV h r} {x y o : MV h}

def point (r : ℕ) (e : MS h) (i : ℕ) : SV h r :=
  if hi₀ : i=0 then .inl (base e)
  else if hi : i < r then .inr (e,⟨i-1,by omega⟩) else .inl (tip e)

def SE (h r : ℕ) (u v : SV h r) : Prop :=
  ∃ (e : MS h) (i : ℕ), i < r ∧
    ((u = point r e i ∧ v = point r e (i+1)) ∨
     (v = point r e i ∧ u = point r e (i+1)))

theorem sym : ∀ ⦃u v⦄, SE h r u v → SE h r v u := by
  rintro _ _ ⟨e,i,hi,p⟩
  exact ⟨e,i,hi,p.symm⟩

theorem cards (h r : ℕ) : Fintype.card (SV h r) =
    h*(2*h+1)+1+2*h*(2*h+1)*(r-1) := by
  unfold SV
  rw [Fintype.card_sum,mv_card,Fintype.card_prod,ms_card,Fintype.card_fin]

def Reach (o : MV h) (r n : ℕ) (x : MV h) (i : ℕ) : Prop :=
  ∃ m, Walk (ME h) m o x ∧ m*r+i ≤ n ∧ (m*r+i)%2=n%2

def State (o : MV h) (n : ℕ) : SV h r → Prop
  | .inl z => Reach o r n z 0
  | .inr (e,k) =>
    Reach o r n (base e) (k.val+1) ∨ Reach o r n (tip e) (r-(k.val+1))

theorem cross (edge : ME h x y) (p : Reach o r n x r) : Reach o r n y 0 := by
  obtain ⟨m,v,hl,hp⟩ := p
  refine ⟨m+1,v.snoc edge,?_⟩
  rw [Nat.succ_mul,Nat.add_zero]
  exact ⟨hl,hp⟩

theorem state_iff (hi : i ≤ r) :
    State o n (point r e i) ↔
      Reach o r n (base e) i ∨ Reach o r n (tip e) (r-i) := by
  have edge : ME h (base e) (tip e) := ⟨e,Or.inl ⟨rfl,rfl⟩⟩
  by_cases h₀ : i=0
  · subst i
    rw [point,dite_eq_left rfl,State,Nat.sub_zero]
    exact ⟨Or.inl,fun q => q.elim id (cross (msym edge))⟩
  by_cases h₁ : i < r
  · rw [point,dite_eq_right h₀,dite_eq_left h₁,State]
    dsimp only
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)]
  · have he : i=r := by omega
    subst i
    rw [point,dite_eq_right h₀,dite_eq_right h₁,State,Nat.sub_self]
    exact ⟨Or.inr,fun q => q.elim (cross edge) id⟩

theorem pace {i j : ℕ} (adj : i+1=j ∨ j+1=i) (p : Reach o r n x i) :
    Reach o r (n+1) x j := by
  obtain ⟨m,v,hl,hp⟩ := p
  exact ⟨m,v,by omega,by omega⟩

theorem transfer {i j : ℕ} (hi : i ≤ r) (hj : j ≤ r) (adj : i+1=j ∨ j+1=i)
    (p : State o n (point r e i)) : State o (n+1) (point r e j) := by
  rw [state_iff hi] at p
  rw [state_iff hj]
  exact p.imp (pace adj) (pace (by omega))

theorem state_step (edge : SE h r u v) (p : State o n u) : State o (n+1) v := by
  obtain ⟨e,i,hi,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ := edge
  · exact transfer hi.le hi (Or.inl rfl) p
  · exact transfer hi hi.le (Or.inr rfl) p

theorem state_walk (w : Walk (SE h r) m u v) (p : State o n u) : State o (n+m) v := by
  induction w generalizing n with
  | nil => exact p
  | @cons m a b c edge w ih =>
    rw [show n+(m+1)=n+1+m by omega]
    exact ih (state_step edge p)

def branch (u : SV h r) := ∃ a : MV h, u = .inl a

def index : SV h r → ℕ
  | .inl _ => 0
  | .inr (_,k) => k.val+1

theorem index_point (hn : ¬ branch (point r e i)) :
    index (point r e i) = i := by
  unfold point at hn ⊢
  split at hn
  · exact False.elim (hn ⟨_,rfl⟩)
  · rename_i hi
    rw [dite_eq_right hi]
    split at hn
    · rename_i h'
      rw [dite_eq_left h',index]
      exact Nat.sub_add_cancel (by omega : 1 ≤ i)
    · exact False.elim (hn ⟨_,rfl⟩)

def Line (i j : ℕ) : Prop := i+1=j ∨ j+1=i

theorem away (u v : SV h r) (e : SE h r u v) (nu : ¬ branch u) (nv : ¬ branch v) :
    Line (index u) (index v) := by
  obtain ⟨e,i,_,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ := e <;>
    rw [index_point nu,index_point nv] <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem line_parity {i j : ℕ} (w : Walk Line n i j) : n%2=(i+j)%2 := by
  induction w with
  | nil => omega
  | cons e _ _ => cases e <;> omega

theorem stretch_bound (w : Walk (SE h r) n u u) (ho : n%2=1) : (2*h+1)*r ≤ n := by
  rcases recenter branch index away w with line|⟨z,⟨x,rfl⟩,p⟩
  · have := line_parity line; omega
  have start : State x 0 (Sum.inl x : SV h r) :=
    ⟨0,.nil _,by simp,by simp⟩
  have fin := state_walk p start
  rw [Nat.zero_add,State] at fin
  obtain ⟨m,v,hl,hp⟩ := fin
  rw [Nat.add_zero,Nat.mul_mod] at hp
  have hm : m%2=1 := by
    by_contra! ht
    rw [show m%2=0 by omega,zero_mul] at hp
    omega
  exact (Nat.mul_le_mul_right r (myc_girth h v hm)).trans hl

theorem stretched_girth {k : ℕ} (hg : 2*k+1 ≤ (2*h+1)*r) : OddGirth (SE h r) k :=
  fun _ _ w ho => hg.trans (stretch_bound w ho)

theorem irrev (hr : 0 < r) (u : SV h r) : ¬SE h r u u := by
  intro e
  have := stretch_bound (.single e) (by decide)
  have ht : 2*h+1 ≤ (2*h+1)*r := Nat.le_mul_of_pos_right _ hr
  have hh : h=0 := by omega
  obtain ⟨e,_,_⟩ := e
  have := e.2.1.isLt
  omega

theorem thread (e : MS h) (hi : i ≤ r) :
    Walk (SE h r) i (.inl (base e)) (point r e i) := by
  induction i with
  | zero => exact .nil _
  | succ i ih =>
    exact (ih (by omega)).snoc ⟨e,i,hi,Or.inl ⟨rfl,rfl⟩⟩

theorem between (hr : 0 < r) (e : ME h x y) :
    Walk (SE h r) r (.inl x) (.inl y) := by
  obtain ⟨e,p⟩ := e
  have w := thread e (r:=r) le_rfl
  rw [point,dite_eq_right (by omega : r≠0),dite_eq_right (by omega : ¬r<r)] at w
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact w
  · exact w.reverse sym

theorem lift_turns {ℓ : ℕ} {f : SV h r → ZMod (2*ℓ+1)}
    (hf : ∀ ⦃x y⦄, SE h r x y → f x=f y+1 ∨ f y=f x+1)
    (w : Walk (SE h r) n u v) : Walk (Turn (2*ℓ+1)) n (f u) (f v) := by
  induction w with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (hf e) ih

theorem not_chart {ℓ : ℕ} (hh : 0<h) (hr : r%2=1) (hrl : r≤ℓ) :
    ¬ Chart (SE h r) ℓ := by
  rintro ⟨f,hf⟩
  apply no_short_turns hh hr hrl (fun x => f (.inl x))
  intro x y e
  exact lift_turns hf (between (by omega) e)

#print axioms stretched_girth
#print axioms not_chart

end BFN.Subdivision


import BFFrame
import BFMarks

/-! Three marked points in a small exterior lie on a spanning Y when
their pairwise distance bounds add to the count obtained by doubling a tree.
We minimize the total length of three walks from a common root, first
removing repeats, then re-rooting at any shared vertex away from the root. -/

namespace BFN
open Finset

variable {V : Type*} {J E : V → V → Prop} {x y z o : V} {a b c : ℕ}

namespace Tripod

private structure Line (J : V → V → Prop) (o x : V) (a : ℕ) (f : ℕ → V) : Prop where
  start : f 0 = o
  finish : f a = x
  step : ∀ i < a, J (f i) (f (i+1))

private theorem realize (p : Walk J a o x) : ∃ f, Line J o x a f := by
  induction p with
  | nil x => exact ⟨fun _ => x, rfl, rfl, fun _ h => by omega⟩
  | @cons n x y z h _ ih =>
    obtain ⟨f,u⟩ := ih
    let g : ℕ → V := fun i => match i with
      | 0 => x
      | i+1 => f i
    refine ⟨g, rfl, u.finish, ?_⟩
    rintro (_|i) hi
    · change J x (f 0)
      rwa [u.start]
    · exact u.step i (by omega)

variable {f q s : ℕ → V}

private theorem sub (l : Line J o x a f) {i j : ℕ} (h : i ≤ j) (hj : j ≤ a) :
    Walk J (j-i) (f i) (f j) := by
  induction j, h using Nat.le_induction with
  | base => rw [Nat.sub_self]; exact .nil _
  | succ j h ih =>
    rw [Nat.succ_sub h]
    exact (ih (by omega)).snoc (l.step j hj)

private theorem pre (l : Line J o x a f) {i : ℕ} (hi : i ≤ a) :
    Walk J i o (f i) := by
  simpa [l.start] using sub l (Nat.zero_le i) hi

private theorem post (l : Line J o x a f) {i : ℕ} (hi : i ≤ a) :
    Walk J (a-i) (f i) x := by
  rw [← l.finish]
  exact sub l hi (le_refl _)

private theorem distinct (l : Line J o x a f)
    (m : ∀ {t}, Walk J t o x → a ≤ t) {i j : ℕ} (hi : i ≤ a) (hj : j ≤ a)
    (e : f i = f j) : i = j := by
  have u := pre l hi
  have v := pre l hj
  rw [e] at u
  rw [← e] at v
  have := m (u.append (post l hj))
  have := m (v.append (post l hi))
  omega

private theorem separate (sym : ∀ ⦃u v⦄, J u v → J v u)
    (l : Line J o x a f) (u : Line J o y b q) (w : Walk J c o z)
    (m : ∀ {p a' b' c'}, Walk J a' p x → Walk J b' p y → Walk J c' p z →
      a+b+c ≤ a'+b'+c')
    {i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) (pos : 0 < j) (e : f i = q j) : False := by
  have d := post u hj
  rw [← e] at d
  have := m (post l hi) d (((pre l hi).reverse sym).append w)
  omega

variable [DecidableEq V]

private def tail (f : ℕ → V) (a : ℕ) := (range a).image (fun i => f (i+1))

private theorem tail_disjoint (sym : ∀ ⦃u v⦄, J u v → J v u)
    (l : Line J o x a f) (u : Line J o y b q) (w : Walk J c o z)
    (m : ∀ {p a' b' c'}, Walk J a' p x → Walk J b' p y → Walk J c' p z →
      a+b+c ≤ a'+b'+c') : Disjoint (tail f a) (tail q b) := by
  apply disjoint_left.mpr
  intro v h₁ h₂
  obtain ⟨i,hi,e⟩ := mem_image.mp h₁
  obtain ⟨j,hj,d⟩ := mem_image.mp h₂
  exact separate sym l u w m (i:=i+1) (j:=j+1) (mem_range.mp hi) (mem_range.mp hj)
    (by omega) (e.trans d.symm)

private theorem mem_tail {v : V} (h : v ∈ tail f a) : ∃ i<a+1, f i = v := by
  obtain ⟨i,hi,e⟩ := mem_image.mp h
  exact ⟨i+1,Nat.succ_lt_succ (mem_range.mp hi),e⟩

omit [DecidableEq V] in
private theorem minimize (sym : ∀ ⦃x y⦄, J x y → J y x) (x y z : V)
    (xy : ∃ n, Walk J n x y) (xz : ∃ n, Walk J n x z) :
    ∃ (o : V) (a b c : ℕ), Walk J a o x ∧ Walk J b o y ∧ Walk J c o z ∧
    ∃ (f q s : ℕ → V), Line J o x a f ∧ Line J o y b q ∧ Line J o z c s ∧
    ∃ T : Finset V, #T=a+b+c+1 ∧ ∀ v∈T, (∃ i<a+1,f i=v) ∨ (∃ i<b+1,q i=v) ∨ (∃ i<c+1,s i=v) := by
  let P (n : ℕ) := ∃ (o : V) (a b c : ℕ), Walk J a o x ∧ Walk J b o y ∧ Walk J c o z ∧
    a+b+c=n
  have ex : ∃ n, P n := by
    obtain ⟨b,hb⟩ := xy
    obtain ⟨c,hc⟩ := xz
    exact ⟨_,x,0,b,c,.nil _,hb,hc,rfl⟩
  classical
  obtain ⟨o,a,b,c,wa,wb,wc,t⟩ := Nat.find_spec ex
  have m {p : V} {i j k : ℕ} (u : Walk J i p x) (v : Walk J j p y) (w : Walk J k p z) :
      a+b+c ≤ i+j+k := by
    rw [t]
    exact Nat.find_min' ex ⟨p,i,j,k,u,v,w,rfl⟩
  obtain ⟨f,l⟩ := realize wa
  obtain ⟨q,r⟩ := realize wb
  obtain ⟨s,u⟩ := realize wc
  have card {x : V} {f : ℕ → V} {a : ℕ} (q : Line J o x a f)
      (hm : ∀ {i}, Walk J i o x → a ≤ i) :
      #(tail f a)=a ∧ o ∉ tail f a := by
    have ct : #(tail f a)=a := by
      unfold tail
      rw [Finset.card_image_of_injOn,card_range]
      intro i hi j hj e
      exact Nat.succ.inj (distinct q hm (mem_range.mp hi) (mem_range.mp hj) e)
    refine ⟨ct,?_⟩
    intro hv
    obtain ⟨i,hi,e⟩ := mem_image.mp hv
    have := distinct q hm (i:=i+1) (j:=0) (mem_range.mp hi) (by omega) (e.trans q.start.symm)
    omega
  obtain ⟨ca,na⟩ := card l (fun v => by have := m v wb wc; omega)
  obtain ⟨cb,nb⟩ := card r (fun v => by have := m wa v wc; omega)
  obtain ⟨cc,nc⟩ := card u (fun v => by have := m wa wb v; omega)
  have dab := tail_disjoint sym l r wc m
  have dac := tail_disjoint sym l u wb (fun i j k => by have := m i k j; omega)
  have dbc := tail_disjoint sym r u wa (fun i j k => by have := m k i j; omega)
  have dg := disjoint_union_left.mpr ⟨dac,dbc⟩
  let T := insert o ((tail f a ∪ tail q b) ∪ tail s c)
  refine ⟨o,a,b,c,wa,wb,wc,f,q,s,l,r,u,T,?_,?_⟩
  · unfold T
    rw [card_insert_of_notMem (by simp [na,nb,nc]),card_union_of_disjoint dg,
      card_union_of_disjoint dab,ca,cb,cc]
  · intro v hv
    simp only [T,mem_insert,mem_union] at hv
    rcases hv with rfl | ((h|h)|h)
    · exact .inl ⟨0,by omega,l.start⟩
    · exact .inl (mem_tail h)
    · exact .inr (.inl (mem_tail h))
    · exact .inr (.inr (mem_tail h))

end Tripod

open Tripod

theorem tripod {W : Type*} [Fintype W] {R : W → W → Prop}
    (sym : ∀ ⦃x y⦄, R x y → R y x) (x y z : W)
    (xy : ∃ n, Walk R n x y) (xz : ∃ n, Walk R n x z) :
    ∃ (w : W) (a b c : ℕ), Walk R a w x ∧ Walk R b w y ∧ Walk R c w z ∧
    a+b+c+1 ≤ Fintype.card W := by
  obtain ⟨w,a,b,c,A,B,C,_,_,_,_,_,_,T,ht,_⟩ := minimize sym x y z xy xz
  exact ⟨w,a,b,c,A,B,C,ht.ge.trans (card_le_univ T)⟩

namespace Tripod

variable {H : Finset V} {g : ℕ} [NeZero g] {r : ZMod g → V}

private def join {o x : {v // v ∈ H}} {f : ℕ → {v // v ∈ H}}
    (l : Line (Inside E H) o x a f) (e : E x.val y) : Thread E o.val y (a+1) where
  f i := if i ≤ a then (f i).val else y
  pos := by omega
  start := by simp [l.start]
  finish := by simp
  step := by
    intro i hi
    rw [ite_eq_left (by omega)]
    by_cases u : i < a
    · rw [ite_eq_left (show i+1≤a by omega)]; exact l.step i u
    · rw [ite_eq_right (by omega),show i=a by omega,l.finish]
      exact e

private theorem joined {o x : {v // v ∈ H}} {f : ℕ → {v // v ∈ H}}
    (l : Line (Inside E H) o x a f) (e : E x.val y) {v : {v // v ∈ H}}
    (h : ∃ i<a+1, f i=v) : (join l e).Hit v.val := by
  obtain ⟨i,hi,rfl⟩ := h
  exact ⟨i,by omega,ite_eq_left (by omega)⟩

private def arc (step : ∀ i, E (r i) (r (i+1)))
    {u v : ZMod g} (ha : 0<a) (z : u+(a : ZMod g)=v) : Thread E (r u) (r v) a where
  f i := r (u+i)
  pos := ha
  start := by simp
  finish := by rw [z]
  step := by
    intro i _
    rw [Nat.cast_add,Nat.cast_one,← add_assoc]
    exact step _

private theorem pieces (step : ∀ i, E (r i) (r (i+1)))
    {u v w : ZMod g} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (e₁ : u+(a : ZMod g)=v) (e₂ : v+(b : ZMod g)=w) (e₃ : w+(c : ZMod g)=u)
    (ht : a+b+c=g) (i : ZMod g) :
    (arc step ha e₁).Hit (r i) ∨ (arc step hb e₂).Hit (r i) ∨
      (arc step hc e₃).Hit (r i) := by
  let n := (i-u).val
  have hlt : n < g := ZMod.val_lt _
  have eq : u+(n : ZMod g) = i := by
    unfold n
    rw [ZMod.natCast_zmod_val]
    exact add_sub_cancel _ _
  by_cases l : n ≤ a
  · exact .inl ⟨n,l,congrArg r eq⟩
  by_cases m : n ≤ a+b
  · refine .inr (.inl ⟨n-a,by omega,?_⟩)
    change r (v+↑(n-a)) = r i
    rw [← e₁,add_assoc,← Nat.cast_add,show a+(n-a)=n by omega,eq]
  · refine .inr (.inr ⟨n-(a+b),by omega,?_⟩)
    change r (w+↑(n-(a+b))) = r i
    rw [← e₂,← e₁,add_assoc u,← Nat.cast_add,add_assoc,← Nat.cast_add,
      show a+b+(n-(a+b))=n by omega,eq]

end Tripod

/-- Saturation of a triple winding around the double cover of the core
produces all six paths of a spanning odd subdivision of K₄. -/
theorem frame_of_marks {g : ℕ} [NeZero g] {H : Finset V} {c : ZMod g → V}
    (sym : ∀ ⦃x y⦄, E x y → E y x) (hg : 3≤g)
    (step : ∀ i, E (c i) (c (i+1))) (out : ∀ v, v∈H ↔ ¬∃ i, c i=v)
    (size : H.card≤g-2) (P : WindingMarks E H g c) :
    H.card=g-2 ∧ ∃ a b c, a+b+c=g ∧ Nonempty (Frame E a b c) := by
  classical
  have si : ∀ ⦃u v⦄, Inside E H u v → Inside E H v u := fun _ _ e => sym e
  obtain ⟨o,a,b,t,A,B,C,f,q,s,F,Q,S,T,ht,hT⟩ := minimize si P.x P.y P.z P.xy P.xz
  have hxy := P.hxy ((A.reverse si).append B)
  have hyz := P.hyz ((B.reverse si).append C)
  have hzx := P.hzx ((C.reverse si).append A)
  have card := card_le_univ T
  rw [Fintype.card_coe] at card
  have hi := P.hi
  have hj := P.hj
  have hd := P.hd
  have htot : a+1+(b+1)+(t+1)=g := by omega
  have full := eq_univ_of_card T (by rw [Fintype.card_coe]; omega)
  have iD : (P.i : ZMod g) + ↑(b+1) = ↑P.d := by
    rw [← Nat.cast_add,show P.d=P.i+(b+1)+g by omega,Nat.cast_add _ g,ZMod.natCast_self,add_zero]
  have dJ : (P.d : ZMod g) + ↑(a+1) = ↑P.j := by
    rw [← Nat.cast_add,show P.d+(a+1)=P.j+g by omega,Nat.cast_add,ZMod.natCast_self,add_zero]
  have jI : (P.j : ZMod g) + ↑(t+1) = ↑P.i := by
    rw [← Nat.cast_add,show P.j+(t+1)=P.i+g by omega,Nat.cast_add,ZMod.natCast_self,add_zero]
  refine ⟨by omega,a+1,b+1,t+1,htot,⟨⟨o.val,c P.i,c P.j,c P.d,join F P.hx,
    join Q P.hy,join S P.hz,(arc step (by omega) dJ).rev sym,
    arc step (by omega) iD,(arc step (by omega) jI).rev sym,?_⟩⟩⟩
  intro v
  by_cases ext : v∈H
  · rcases hT ⟨v,ext⟩ (by rw [full]; exact mem_univ _) with h | h | h
    · exact .inl (joined F P.hx h)
    · exact .inr (.inl (joined Q P.hy h))
    · exact .inr (.inr (.inl (joined S P.hz h)))
  · rw [out] at ext
    obtain ⟨i,rfl⟩ := not_not.mp ext
    refine .inr (.inr (.inr ?_))
    rcases pieces step (by omega) (by omega) (by omega) iD dJ jI (by omega) i with h|h|h
    · exact .inr (.inl h)
    · exact .inl (Thread.hit_rev _ sym h)
    · exact .inr (.inr (Thread.hit_rev _ sym h))

#print axioms tripod
#print axioms frame_of_marks

end BFN


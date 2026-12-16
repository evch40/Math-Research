import TargetWalk
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-!
# Universal graphs for alternating shortest odd cycles

A target vertex is represented by five onset times for each color, measuring
first appearance in the even and odd parts of X and Y, and in Z.  The
singleton entry is determined by the onset times.  The odd part of Y
has length r−1; its onset r−1 means absence.

The relation E is the symmetric edge relation, R an orientation.
-/

open Shortest
namespace Targets
noncomputable section
variable {V : Type*} {E R : V → V → Prop} {m r n : ℕ}

abbrev Code (r m : ℕ) := Fin m → Fin 5 → Fin (r+1)

def xset (w : Code r m) (i : ℕ) : Set (Fin m) :=
  {c | (w c (if i%2 = 0 then 0 else 1)).val ≤ i/2}

def yset (w : Code r m) (i : ℕ) : Set (Fin m) :=
  {c | (w c (if i%2 = 0 then 2 else 3)).val ≤ i/2}

def zset (w : Code r m) (i : ℕ) : Set (Fin m) :=
  {c | (w c 4).val ≤ i}

structure Profile (r m : ℕ) where
  w : Code r m
  c : Fin m
  start : xset w 0 = {c}
  far : c ∉ xset w (2*r-1)
  canonical : ∀ d, (w d 3).val < r

theorem code_injective : Function.Injective (Profile.w (r:=r) (m:=m)) := by
  rintro ⟨w,c,u,v,a⟩ ⟨w',c',u',v',a'⟩ e
  change w = w' at e
  subst w'
  have : c = c' := Set.singleton_injective (u.symm.trans u')
  subst c'
  rfl

instance : Fintype (Profile r m) := Fintype.ofInjective Profile.w code_injective

theorem card_profile (r m : ℕ) :
    Fintype.card (Profile r m) ≤ (r+1)^(5*m) := by
  simpa only [Code,Fintype.card_fun,Fintype.card_fin,pow_mul] using
    Fintype.card_le_of_injective (Profile.w (r:=r) (m:=m)) code_injective

def Step (k : ℕ) (s t : ℕ → Set (Fin m)) : Prop :=
  ∀ i, i+1 < k → s i ⊆ t (i+1) ∧ t i ⊆ s (i+1)

structure Pass (u v : Profile r m) : Prop where
  sx : Step (2*r) (xset u.w) (xset v.w)
  sy : Step (2*r-1) (yset u.w) (yset v.w)
  mark : u.c ∈ yset v.w 0
  push : ∀ b, b < r → xset v.w (2*b) ⊆ zset u.w b
  sep : ∀ a b, a+b = r-1 → ∀ c ∈ yset u.w (2*a), c ∉ zset v.w b

def Link (u v : Profile r m) := Pass u v ∨ Pass v u

theorem link_symm (u v : Profile r m) (h : Link u v) : Link v u := h.symm

theorem link_irrefl (u : Profile r m) : ¬ Link u u := by
  intro h
  have p : Pass u u := h.elim id id
  have hp : ∀ i ≤ 2*r-1, u.c ∈ xset u.w i := by
    intro i
    induction i with
    | zero => intro; rw [u.start]; exact Set.mem_singleton _
    | succ i ih =>
      intro hi
      exact (p.sx i (by omega)).1 (ih (by omega))
  exact u.far (hp _ le_rfl)

def Maps (E : V → V → Prop) (r m : ℕ) : Prop :=
  ∃ f : V → Profile r m, ∀ x y, E x y → Link (f x) (f y)

def Colors (E R : V → V → Prop) (r : ℕ) (c : V → Fin m) : Prop :=
  (∀ x y, Walk E (2*r-1) x y → c x ≠ c y) ∧
  (∀ x y, Bad E R r x y → c x ≠ c y)

private theorem symE (o : Orientation E R) : ∀ x y, E x y → E y x :=
  fun x y e => (o.cover y x).mpr ((o.cover x y).mp e).symm

private theorem from_arc (o : Orientation E R) {x y} (a : R x y) : E x y :=
  (o.cover x y).mpr (.inl a)

private theorem prop_walk {x y : V} {k : ℕ} {s : V → ℕ → Set (Fin m)}
    (h : ∀ u v, E u v → ∀ i, i+1 < k → s u i ⊆ s v (i+1))
    (p : Walk E n x y) (hn : n < k) : s x 0 ⊆ s y n := by
  obtain ⟨f,rfl,rfl,hf⟩ := p
  have step : ∀ i ≤ n, s (f 0) 0 ⊆ s (f i) i := by
    intro i
    induction i with
    | zero => exact fun _ => Set.Subset.rfl
    | succ i ih =>
      intro hi
      exact Set.Subset.trans (ih (by omega)) (h _ _ (hf i hi) i (by omega))
  exact step n le_rfl

private theorem rev {x y : V} (o : Orientation E R) (p : Walk E n x y) :
    Walk E n y x := by
  obtain ⟨f,rfl,rfl,hf⟩ := p
  refine ⟨fun i => f (n-i), by simp, by simp, ?_⟩
  intro i hi
  have e := symE o _ _ (hf (n-(i+1)) (by omega))
  rw [show n-(i+1)+1 = n-i by omega] at e
  exact e

theorem colors_of_pass (hr : 1 ≤ r) (o : Orientation E R)
    (f : V → Profile r m) (hf : ∀ x y, R x y → Pass (f x) (f y)) :
    Colors E R r (fun u => (f u).c) := by
  have xp {x y i} (p : Walk E i x y) (hi : i < 2*r) :
      (f x).c ∈ xset (f y).w i := by
    have h : ∀ u v, E u v → ∀ t, t+1 < 2*r →
        xset (f u).w t ⊆ xset (f v).w (t+1) := by
      intro u v e t ht
      rcases (o.cover u v).mp e with e|e
      · exact ((hf _ _ e).sx t ht).1
      · exact ((hf _ _ e).sx t ht).2
    apply prop_walk (s:=fun u => xset (f u).w) h p hi
    exact (f x).start.symm ▸ Set.mem_singleton _
  constructor
  · intro x y p eq
    change (f x).c = (f y).c at eq
    exact (f y).far (eq ▸ xp p (by omega))
  · rintro p u ⟨q,x,y,z,a,b,e,pq,qx,xy,yz,zu⟩ same
    have h : ∀ u v, E u v → ∀ t, t+1 < 2*r-1 →
        yset (f u).w t ⊆ yset (f v).w (t+1) := by
      intro s t a' i hi
      rcases (o.cover s t).mp a' with a'|a'
      · exact ((hf _ _ a').sy i hi).1
      · exact ((hf _ _ a').sy i hi).2
    have left := prop_walk (s:=fun u => yset (f u).w) h qx (by omega) (hf _ _ pq).mark
    change (f p).c = (f u).c at same
    have right := (hf _ _ yz).push b (by omega) (xp (rev o zu) (by omega))
    exact (hf _ _ xy).sep a b e _ left (same.symm ▸ right)

private theorem snoc {x y z : V} (p : Walk E n x y) (e : E y z) :
    Walk E (n+1) x z := by
  obtain ⟨f,rfl,rfl,hf⟩ := p
  refine ⟨fun i => if i ≤ n then f i else z, by simp, by simp, ?_⟩
  intro i hi
  simp only [ite_eq_left (by omega : i ≤ n)]
  split
  · exact hf i (by omega)
  · rwa [show i = n by omega]

private theorem walk0 {x y : V} : Walk E 0 x y ↔ x = y :=
  ⟨fun ⟨_,a,b,_⟩ => a.symm.trans b, by
    rintro rfl
    exact ⟨fun _ => x, rfl, rfl, fun _ h => False.elim (by omega)⟩⟩

private theorem pad {x y : V} (o : Orientation E R) (p : Walk E n x y)
    (base : n = 0 → ∃ u, E x u) : Walk E (n+2) x y := by
  have hn : ∃ u, E y u := by
    by_cases hn : n = 0
    · subst n
      rw [← walk0.mp p]
      exact base rfl
    · obtain ⟨f,_,hy,hf⟩ := p
      refine ⟨f (n-1),symE o _ _ ?_⟩
      have d := hf (n-1) (by omega)
      rwa [show n-1+1 = n by omega,hy] at d
  obtain ⟨u,h⟩ := hn
  exact snoc (snoc p h) (symE o _ _ h)

private def cut (r : ℕ) (p : ℕ → Prop) : Fin (r+1) := by
  classical
  have hp : ∃ j, p j ∨ j = r := ⟨r, .inr rfl⟩
  exact ⟨Nat.find hp, Nat.lt_succ_of_le (Nat.find_min' hp (.inr rfl))⟩

private theorem cut_le {p : ℕ → Prop} {j : ℕ} (h : p j) :
    (cut r p).val ≤ j := by
  classical
  have hp : ∃ k, p k ∨ k = r := ⟨r,.inr rfl⟩
  exact Nat.find_min' hp (.inl h)

private theorem cut_iff {p : ℕ → Prop} {i : ℕ} (hi : i < r)
    (inc : ∀ j, p j → p (j+1)) : (cut r p).val ≤ i ↔ p i := by
  classical
  have hp : ∃ j, p j ∨ j = r := ⟨r, .inr rfl⟩
  change Nat.find hp ≤ i ↔ _
  refine ⟨fun h => ?_, fun h => Nat.find_min' hp (.inl h)⟩
  have hf := (Nat.find_spec hp).resolve_right (by omega)
  induction i, h using Nat.le_induction with
  | base => exact hf
  | succ j _ ih => exact inc j (ih (by omega))

private def word (r : ℕ) (X Y Z : ℕ → Set (Fin m)) : Code r m :=
  fun c i => cut r fun t => c ∈
    if i.val = 0 then X (2*t) else
    if i.val = 1 then X (2*t+1) else
    if i.val = 2 then Y (2*t) else
    if i.val = 3 then Y (2*t+1) ∪ {_d | r ≤ t+1} else Z t

private theorem wordX {X Y Z : ℕ → Set (Fin m)} {i : ℕ}
    (hx : ∀ j, X j ⊆ X (j+2)) (hi : i < 2*r) :
    xset (word r X Y Z) i = X i := by
  ext c
  by_cases even : i%2 = 0
  · simp only [xset,Set.mem_ofPred,ite_eq_left even]
    change (cut r (fun t => c ∈ X (2*t))).val ≤ i/2 ↔ _
    rw [cut_iff (by omega) (by simpa only [Nat.mul_succ] using fun j => @hx (2*j) c),
      show 2*(i/2) = i by omega]
  · simp only [xset,Set.mem_ofPred,ite_eq_right even]
    change (cut r (fun t => c ∈ X (2*t+1))).val ≤ i/2 ↔ _
    rw [cut_iff (by omega) (by
      intro j h
      rw [show 2*(j+1)+1 = 2*j+1+2 by omega]
      exact hx _ h),show 2*(i/2)+1 = i by omega]

private theorem wordY {X Y Z : ℕ → Set (Fin m)} {i : ℕ}
    (hy : ∀ j, Y j ⊆ Y (j+2)) (hi : i < 2*r-1) :
    yset (word r X Y Z) i = Y i := by
  ext c
  by_cases even : i%2 = 0
  · simp only [yset,Set.mem_ofPred,ite_eq_left even]
    change (cut r (fun t => c ∈ Y (2*t))).val ≤ i/2 ↔ _
    rw [cut_iff (by omega) (by simpa only [Nat.mul_succ] using fun j => @hy (2*j) c),
      show 2*(i/2) = i by omega]
  · simp only [yset,Set.mem_ofPred,ite_eq_right even]
    change (cut r (fun t => c ∈ Y (2*t+1) ∨ r ≤ t+1)).val ≤ i/2 ↔ _
    rw [cut_iff (by omega) (by
      intro j h
      rw [show 2*(j+1)+1 = 2*j+1+2 by omega]
      exact h.imp (fun a => hy _ a) (by omega)),show 2*(i/2)+1 = i by omega]
    exact or_iff_left (by omega)

private theorem word_canonical {X Y Z : ℕ → Set (Fin m)} (hr : 1 ≤ r) (c : Fin m) :
    (word r X Y Z c 3).val < r := by
  classical
  change (cut r (fun t => c ∈ Y (2*t+1) ∨ r ≤ t+1)).val < r
  refine lt_of_le_of_lt (cut_le (j:=r-1) ?_) (by omega)
  exact .inr (by omega)

private theorem wordZ {X Y Z : ℕ → Set (Fin m)} {i : ℕ}
    (hz : ∀ j, Z j ⊆ Z (j+1)) (hi : i < r) :
    zset (word r X Y Z) i = Z i := by
  ext c
  exact cut_iff (p:=fun t => c ∈ Z t) hi (fun t => @hz t c)

private def xs (E : V → V → Prop) (c : V → Fin m) (v : V) (i : ℕ) : Set (Fin m) :=
  {d | ∃ u, d = c u ∧ (Walk E i u v ∨ (u = v ∧ i % 2 = 0 ∧ ∀ w, ¬ E v w))}

private def ys (E R : V → V → Prop) (c : V → Fin m) (v : V) (i : ℕ) : Set (Fin m) :=
  {d | ∃ u w, d = c u ∧ R u w ∧ Walk E i w v}

private def zs (E R : V → V → Prop) (c : V → Fin m) (v : V) (i : ℕ) : Set (Fin m) :=
  {d | ∃ u w, d = c u ∧ R v w ∧ Walk E (2*i) w u}

private theorem xs_mono (o : Orientation E R) (c : V → Fin m) (v : V) :
    ∀ j, xs E c v j ⊆ xs E c v (j+2) := by
  rintro j _ ⟨u,rfl,h⟩
  refine ⟨u,rfl,?_⟩
  rcases h with h|⟨rfl,h1,h2⟩
  · by_cases h' : j = 0 → ∃ x, E u x
    · exact .inl (pad o h h')
    · push Not at h'
      obtain ⟨rfl,he⟩ := h'
      exact .inr ⟨walk0.mp h,rfl,(walk0.mp h) ▸ he⟩
  · exact .inr ⟨rfl,by omega,h2⟩

private theorem ys_mono (o : Orientation E R) (c : V → Fin m) (v : V) :
    ∀ j, ys E R c v j ⊆ ys E R c v (j+2) := by
  rintro j _ ⟨u,w,rfl,h,p⟩
  exact ⟨u,w,rfl,h,pad o p (fun _ => ⟨u,symE o _ _ (from_arc o h)⟩)⟩

private theorem zs_mono (o : Orientation E R) (c : V → Fin m) (v : V) :
    ∀ j, zs E R c v j ⊆ zs E R c v (j+1) := by
  rintro j _ ⟨u,w,rfl,h,p⟩
  rw [zs,Set.mem_ofPred,Nat.mul_succ]
  exact ⟨u,w,rfl,h,pad o p (fun _ => ⟨v,symE o _ _ (from_arc o h)⟩)⟩

private theorem xs_zero (E : V → V → Prop) (c : V → Fin m) (v : V) :
    xs E c v 0 = {c v} := by
  ext d
  constructor
  · rintro ⟨u,rfl,h|h⟩
    · exact Set.mem_singleton_iff.mpr (congrArg c (walk0.mp h))
    · exact Set.mem_singleton_iff.mpr (congrArg c h.1)
  · rintro (h : d = c v)
    exact ⟨v,h,.inl (walk0.mpr rfl)⟩

private theorem xs_step (c : V → Fin m) {u v : V} (e : E u v) (i : ℕ) :
    xs E c u i ⊆ xs E c v (i+1) := by
  rintro _ ⟨x,rfl,h|h⟩
  · exact ⟨x,rfl,.inl (snoc h e)⟩
  · exact (h.2.2 v e).elim

private theorem ys_step (R : V → V → Prop) (c : V → Fin m) {u v : V}
    (e : E u v) (i : ℕ) : ys E R c u i ⊆ ys E R c v (i+1) := by
  rintro _ ⟨x,w,rfl,h,p⟩
  exact ⟨x,w,rfl,h,snoc p e⟩

theorem maps_of_colors (hr : 1 ≤ r) (o : Orientation E R) (c : V → Fin m)
    (hc : Colors E R r c) : Maps E r m := by
  let w := fun v => word r (xs E c v) (ys E R c v) (zs E R c v)
  have eqx (v : V) (i : ℕ) (hi : i < 2*r) : xset (w v) i = xs E c v i :=
    wordX (xs_mono o c v) hi
  have eqy (v : V) (i : ℕ) (hi : i < 2*r-1) : yset (w v) i = ys E R c v i :=
    wordY (ys_mono o c v) hi
  have eqz (v : V) (i : ℕ) (hi : i < r) : zset (w v) i = zs E R c v i :=
    wordZ (zs_mono o c v) hi
  have far (v : V) : c v ∉ xset (w v) (2*r-1) := by
    rw [eqx v _ (by omega)]
    rintro ⟨u,e,h|h⟩
    · exact hc.1 _ _ h e.symm
    · have := h.2.1
      omega
  let f : V → Profile r m := fun v =>
    ⟨w v,c v,(eqx v 0 (by omega)).trans (xs_zero E c v),far v,word_canonical hr⟩
  have go (x y : V) (a : R x y) : Pass (f x) (f y) := by
    have e := from_arc o a
    have e' := symE o _ _ e
    constructor
    · intro i hi
      change xset (w x) i ⊆ xset (w y) (i+1) ∧ xset (w y) i ⊆ xset (w x) (i+1)
      rw [eqx _ i (by omega),eqx _ (i+1) hi,eqx _ i (by omega),eqx _ (i+1) hi]
      exact ⟨xs_step c e i,xs_step c e' i⟩
    · intro i hi
      change yset (w x) i ⊆ yset (w y) (i+1) ∧ yset (w y) i ⊆ yset (w x) (i+1)
      rw [eqy _ i (by omega),eqy _ (i+1) (by omega),eqy _ i (by omega),
        eqy _ (i+1) (by omega)]
      exact ⟨ys_step R c e i,ys_step R c e' i⟩
    · change c x ∈ yset (w y) 0
      rw [eqy _ _ (by omega)]
      exact ⟨x,y,rfl,a,walk0.mpr rfl⟩
    · intro b hb
      change xset (w y) (2*b) ⊆ zset (w x) b
      rw [eqx _ _ (by omega),eqz _ _ hb]
      rintro _ ⟨u,rfl,h|h⟩
      · exact ⟨u,y,rfl,a,rev o h⟩
      · exact (h.2.2 x e').elim
    · intro d b h c'
      change c' ∈ yset (w x) (2*d) → c' ∉ zset (w y) b
      rw [eqy _ _ (by omega),eqz _ _ (by omega)]
      rintro ⟨p,q,rfl,pq,qx⟩ ⟨u,z,same,yz,zu⟩
      exact hc.2 p u ⟨q,x,y,z,d,b,h,pq,qx,a,yz,zu⟩ same
  refine ⟨f,fun x y e => ?_⟩
  exact ((o.cover x y).mp e).imp (go x y) (go y x)

variable [Fintype V]

private theorem choose_orientation (he : ∀ x, ¬ E x x) (es : ∀ x y, E x y → E y x)
    (T : V → V → Prop) (ht : ∀ x y, E x y → T x y ∨ T y x) :
    ∃ R, Orientation E R ∧ ∀ x y, R x y → T x y := by
  classical
  let f := Fintype.equivFin V
  let R (x y : V) := E x y ∧ T x y ∧ (¬ T y x ∨ f x < f y)
  refine ⟨R, ⟨?_, ?_⟩, fun _ _ h => h.2.1⟩
  · intro x y
    constructor
    · intro ex
      have ne : f x ≠ f y := fun eq => he y ((f.injective eq) ▸ ex)
      rcases ht x y ex with tx | ty
      · by_cases ty : T y x
        · rcases lt_or_gt_of_ne ne with a | b
          · exact Or.inl ⟨ex,tx,.inr a⟩
          · exact Or.inr ⟨es x y ex,ty,.inr b⟩
        · exact Or.inl ⟨ex,tx,.inl ty⟩
      · by_cases tx : T x y
        · rcases lt_or_gt_of_ne ne with a | b
          · exact Or.inl ⟨ex,tx,.inr a⟩
          · exact Or.inr ⟨es x y ex,ty,.inr b⟩
        · exact Or.inr ⟨es x y ex,ty,.inl tx⟩
    · rintro (h|h)
      · exact h.1
      · exact es y x h.1
  · intro x y h k
    have a := h.2.2.resolve_left (not_not_intro k.2.1)
    have b := k.2.2.resolve_left (not_not_intro h.2.1)
    exact (not_lt_of_ge a.le) b


/-- Section 2: the exact coloring equivalence for each m. -/
theorem profile_iff (hr : 1 ≤ r) (he : ∀ x, ¬ E x x) (es : ∀ x y, E x y → E y x) :
    Maps E r m ↔ ∃ R, Orientation E R ∧ ∃ c : V → Fin m, Colors E R r c := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨R,o,t⟩ := choose_orientation he es (fun x y => Pass (f x) (f y)) hf
    exact ⟨R,o,_,colors_of_pass hr o f t⟩
  · rintro ⟨R,o,c,hc⟩
    exact maps_of_colors hr o c hc

/-- No closed walk of length 2r−1, and one orientation alternating on
all closed walks of length 2r+1. This uses no promise on the graph. -/
def Admits (E : V → V → Prop) (r : ℕ) : Prop :=
  (∀ x, ¬ Walk E (2*r-1) x x) ∧
    ∃ R, Orientation E R ∧
      ∀ f : ℕ → V, f (2*r+1) = f 0 → (∀ i < 2*r+1, E (f i) (f (i+1))) →
        Alternates R (2*r+1) f

/-- The universal-graph characterization, together with a finite bound
on the required color parameter. -/
theorem universal (hr : 1 ≤ r) (he : ∀ x, ¬ E x x) (es : ∀ x y, E x y → E y x) :
    Admits E r ↔ ∃ m, 1 ≤ m ∧ m ≤ Fintype.card V + 1 ∧ Maps E r m := by
  constructor
  · rintro ⟨short,R,o,h⟩
    let c := fun x => Fin.castSucc (Fintype.equivFin V x)
    have inj : Function.Injective c := by
      intro x y eq
      exact (Fintype.equivFin V).injective (Fin.ext (congrArg (fun z : Fin (Fintype.card V + 1) => z.val) eq))
    refine ⟨_,by omega,le_rfl,maps_of_colors hr o c ⟨?_,?_⟩⟩
    · intro x y p e
      exact short y ((inj e) ▸ p)
    · intro x y p e
      exact (no_bad_iff o hr).mpr h y ((inj e) ▸ p)
  · rintro ⟨m,_,_,h⟩
    obtain ⟨R,o,c,hc⟩ := (profile_iff hr he es).mp h
    exact ⟨fun x p => hc.1 x x p rfl,R,o,(no_bad_iff o hr).mp
      (fun x p => hc.2 x x p rfl)⟩

#print axioms card_profile
#print axioms profile_iff
#print axioms universal

end
end Targets

import BFCycle
import BFFrame

/-! Edges of a spanning odd-K₄: a common face excludes every chord.
Opposite threads can only be joined by a rung parallel to a unit side. -/
namespace BFN

variable {V : Type*} {E : V → V → Prop} {a b c i j k : ℕ} {x y z t : V}

namespace Thread

theorem seg (A : Thread E x y a) (h : i ≤ j) (hj : j ≤ a) :
    Walk E (j-i) (A.f i) (A.f j) := by
  induction j, h using Nat.le_induction with
  | base => rw [Nat.sub_self]; exact .nil _
  | succ j hj' ih =>
    rw [Nat.succ_sub hj']
    exact (ih (by omega)).snoc (A.step _ hj)

theorem pre (A : Thread E x y a) (hi : i ≤ a) : Walk E i x (A.f i) := by
  simpa only [Nat.sub_zero,A.start] using A.seg (Nat.zero_le i) hi

theorem post (A : Thread E x y a) (hi : i ≤ a) : Walk E (a-i) (A.f i) y := by
  simpa only [A.finish] using A.seg hi le_rfl

theorem walk (A : Thread E x y a) : Walk E a x y := by
  simpa only [A.finish] using A.pre le_rfl

end Thread

def Next {m : ℕ} (s t : ZMod m) : Prop := s=t+1 ∨ t=s+1

theorem Next.symm {m : ℕ} {s t : ZMod m} (h : Next s t) : Next t s := Or.symm h

namespace Thread
variable {m : ℕ} {f : V → ZMod m}

def Good (A : Thread E x y a) (f : V → ZMod m) : Prop :=
  ∀ i < a, Next (f (A.f i)) (f (A.f (i+1)))

def Pair (A : Thread E x y a) (B : Thread E z t b) (f : V → ZMod m) : Prop :=
  ∀ i ≤ a, ∀ j ≤ b, E (A.f i) (B.f j) → Next (f (A.f i)) (f (B.f j))

theorem Good.rev {A : Thread E x y a} (h : A.Good f)
    (sym : ∀ ⦃u v⦄, E u v → E v u) : (A.rev sym).Good f := by
  intro i hi
  have e := (h (a-(i+1)) (by omega)).symm
  rw [show a-(i+1)+1=a-i by omega] at e
  exact e

theorem Good.ends {A : Thread E x y a} (h : A.Good f) (e : a=1) :
    Next (f x) (f y) := by
  have p := h 0 A.pos
  rw [A.start,show 0+1=a by omega,A.finish] at p
  exact p

theorem Pair.symm {A : Thread E x y a} {B : Thread E z t b} (h : A.Pair B f)
    (sym : ∀ ⦃u v⦄, E u v → E v u) : B.Pair A f :=
  fun j hj i hi e => (h i hi j hj (sym e)).symm

theorem unrev_left {A : Thread E x y a} {B : Thread E z t b}
    (sym : ∀ ⦃u v⦄, E u v → E v u) (h : (A.rev sym).Pair B f) : A.Pair B f := by
  intro i hi j hj e
  have p := h (a-i) (by omega) j hj
  simp only [Thread.rev, Nat.sub_sub_self hi] at p
  exact p e

theorem unrev_right {A : Thread E x y a} {B : Thread E z t b}
    (sym : ∀ ⦃u v⦄, E u v → E v u) (h : A.Pair (B.rev sym) f) : A.Pair B f :=
  (unrev_left sym (h.symm sym)).symm sym

theorem same (sym : ∀ ⦃u v⦄, E u v → E v u) (og : OddGirth E k)
    {A : Thread E x y a} (ga : A.Good f)
    {d : ℕ} (other : Walk E d x y) (hd : 2 ≤ d) (sum : a+d=2*k+1) :
    A.Pair A f := by
  have go (i j : ℕ) (h : i ≤ j) (hj : j ≤ a) (e : E (A.f i) (A.f j)) :
      Next (f (A.f i)) (f (A.f j)) := by
    have p := ((A.pre (h.trans hj)).reverse sym).append (other.append ((A.post hj).reverse sym))
    have q := no_chord sym og (A.seg h hj) p (by omega) e
    rw [show j=i+1 by omega]
    exact ga i (by omega)
  intro i hi j hj e
  rcases le_total i j with h|h
  · exact go i j h hj e
  · exact (go j i h hi (sym e)).symm

theorem near (sym : ∀ ⦃u v⦄, E u v → E v u) (og : OddGirth E k)
    {A : Thread E x y a} {B : Thread E x z b} {C : Thread E y z c}
    (ga : A.Good f) (gb : B.Good f) (gc : C.Good f) (sum : a+b+c=2*k+1) :
    A.Pair B f := by
  intro i hi j hj e
  have p := ((A.pre hi).reverse sym).append (B.pre hj)
  have q := (A.post hi).append (C.walk.append ((B.post hj).reverse sym))
  have cp := C.pos
  rcases no_chord sym og p q (by omega) e with h|h
  · by_cases hx : i=0
    · subst i
      have g := gb 0 (by omega)
      rw [B.start] at g
      rw [A.start,show j=0+1 by omega]
      exact g
    · have g := ga 0 (by omega)
      rw [A.start] at g
      rw [show j=0 by omega,B.start,show i=0+1 by omega]
      exact g.symm
  · rw [show i=a by omega,show j=b by omega,A.finish,B.finish]
    exact gc.ends (by omega)

theorem rungs (sym : ∀ ⦃u v⦄, E u v → E v u) (og : OddGirth E k)
    (A : Thread E x y a) (D : Thread E z t a)
    (B : Thread E x z b) (F : Thread E y t b)
    (C : Thread E x t c) (G : Thread E y z c)
    (sum : a+b+c=2*k+1) (hi : i ≤ a) (hj : j ≤ a) (e : E (A.f i) (D.f j)) :
    b=1 ∧ i=j ∨ c=1 ∧ i+j=a := by
  have h₁ := (((A.pre hi).reverse sym).append (B.walk.append (D.pre hj))).snoc (sym e)
  have h₂ := ((A.post hi).append (F.walk.append ((D.post hj).reverse sym))).snoc (sym e)
  have h₃ := (((A.pre hi).reverse sym).append (C.walk.append
    ((D.post hj).reverse sym))).snoc (sym e)
  have h₄ := ((A.post hi).append (G.walk.append (D.pre hj))).snoc (sym e)
  have pb := B.pos
  have pc := C.pos
  by_cases h : (i+(b+j)+1)%2=1
  · have u := og h₁ h
    have v := og h₂ (by omega)
    omega
  · have u := og h₃ (by omega)
    have v := og h₄ (by omega)
    omega

end Thread
end BFN

import BFBase

/-! A six-path skeleton of an odd K₄. Each pair of opposite paths has the
same length. The spanning hypothesis is only coverage; the sharp order
will entail injectivity of the internal positions. -/

namespace BFN

variable {V : Type*} {E : V → V → Prop} {a b c : ℕ} {x y : V}

structure Thread (E : V → V → Prop) (x y : V) (a : ℕ) where
  f : ℕ → V
  pos : 1 ≤ a
  start : f 0 = x
  finish : f a = y
  step : ∀ i < a, E (f i) (f (i+1))

def Thread.Hit (T : Thread E x y a) (v : V) : Prop := ∃ i≤a, T.f i=v

structure Frame (E : V → V → Prop) (a b c : ℕ) where
  o : V
  x : V
  y : V
  z : V
  A : Thread E o x a
  B : Thread E o y b
  C : Thread E o z c
  D : Thread E y z a
  F : Thread E x z b
  G : Thread E x y c
  cover : ∀ v, A.Hit v ∨ B.Hit v ∨ C.Hit v ∨ D.Hit v ∨ F.Hit v ∨ G.Hit v

def Thread.rev (T : Thread E x y a) (sym : ∀ ⦃u v⦄, E u v → E v u) :
    Thread E y x a where
  f i := T.f (a-i)
  pos := T.pos
  start := by simpa using T.finish
  finish := by simpa using T.start
  step := by
    intro i hi
    have p := sym (T.step (a-(i+1)) (by omega))
    rw [show a-(i+1)+1=a-i by omega] at p
    exact p

theorem Thread.hit_rev (T : Thread E x y a) (sym : ∀ ⦃u v⦄, E u v → E v u)
    {v : V} (h : T.Hit v) : (T.rev sym).Hit v := by
  obtain ⟨i,hi,rfl⟩ := h
  exact ⟨a-i,by omega,congrArg T.f (show a-(a-i)=i by omega)⟩

def Frame.swapAB (K : Frame E a b c) (sym : ∀ ⦃u v⦄, E u v → E v u) :
    Frame E b a c where
  o := K.o
  x := K.y
  y := K.x
  z := K.z
  A := K.B
  B := K.A
  C := K.C
  D := K.F
  F := K.D
  G := K.G.rev sym
  cover := by
    intro v
    rcases K.cover v with h|h|h|h|h|h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inr (K.G.hit_rev sym h)))))

def Frame.swapBC (K : Frame E a b c) (sym : ∀ ⦃u v⦄, E u v → E v u) :
    Frame E a c b where
  o := K.o
  x := K.x
  y := K.z
  z := K.y
  A := K.A
  B := K.C
  C := K.B
  D := K.D.rev sym
  F := K.G
  G := K.F
  cover := by
    intro v
    rcases K.cover v with h|h|h|h|h|h
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inl (K.D.hit_rev sym h))))
    · exact .inr (.inr (.inr (.inr (.inr h))))
    · exact .inr (.inr (.inr (.inr (.inl h))))

end BFN

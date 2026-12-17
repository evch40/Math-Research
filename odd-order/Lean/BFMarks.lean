import BFBase

namespace BFN

variable {V : Type*}

abbrev Inside (E : V → V → Prop) (H : Finset V) (x y : {v // v ∈ H}) : Prop :=
  E x.1 y.1

/-- Three contacts with marks making one turn around the parity cover. -/
structure WindingMarks (E : V → V → Prop) (H : Finset V) (g : ℕ) (c : ZMod g → V) where
  x : {v // v ∈ H}
  y : {v // v ∈ H}
  z : {v // v ∈ H}
  i : ℕ
  j : ℕ
  d : ℕ
  hi : i < j
  hj : j < d
  hd : d < 2*g
  ij : j-i < g
  jd : d-j < g
  di : 2*g+i-d < g
  hx : E x.1 (c i)
  hy : E y.1 (c j)
  hz : E z.1 (c d)
  xy : ∃ n, Walk (Inside E H) n x y
  xz : ∃ n, Walk (Inside E H) n x z
  hxy : ∀ ⦃n⦄, Walk (Inside E H) n x y → j-i ≤ n+2
  hyz : ∀ ⦃n⦄, Walk (Inside E H) n y z → d-j ≤ n+2
  hzx : ∀ ⦃n⦄, Walk (Inside E H) n z x → 2*g+i-d ≤ n+2

end BFN

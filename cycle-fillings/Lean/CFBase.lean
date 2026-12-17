import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Isometric cycle metrics and abstract triangle fillings over F₂.
The boundary identity is the usual unoriented simplicial boundary condition:
each cycle edge has odd face degree and each other edge has even degree.
No manifold, surface, or orientability assumption occurs. -/
open Finset
open scoped Classical
namespace CycleFill
variable {n : ℕ} [NeZero n] {V : Type*}

structure Metric (n : ℕ) [NeZero n] (V : Type*) where
  d : V → V → ℕ
  c : ZMod n → V
  diag : ∀ x, d x x = 0
  sym : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  iso : ∀ t : ZMod n, ∀ r : ℕ, r ≤ n → d (c t) (c (t+r)) = min r (n-r)

structure Faces [Fintype V] (G : Metric n V) where
  cell : V → V → V → Prop
  right : ∀ {x y z}, cell x y z → cell x z y
  left : ∀ {x y z}, cell x y z → cell z y x
  edge : ∀ {x y z}, cell x y z → G.d x y = 1
  boundary : ∀ x y, (∑ z, if cell x y z then (1 : ZMod 2) else 0) =
    ∑ i : ZMod n, ((if G.c i = x ∧ G.c (i+1) = y then (1 : ZMod 2) else 0) +
                   (if G.c i = y ∧ G.c (i+1) = x then (1 : ZMod 2) else 0))

def span (n r : ℕ) := min (2*r) (n-2*r)

namespace Metric
variable (G : Metric n V)
theorem along (t : ZMod n) (r : ℕ) : G.d (G.c t) (G.c (t+r)) ≤ r := by
  let j := (r : ZMod n).val
  have hj : j < n := ZMod.val_lt _
  have he : (j : ZMod n) = r := ZMod.natCast_zmod_val _
  have hr : j ≤ r := by
    dsimp [j]
    rw [ZMod.val_natCast]
    exact Nat.mod_le _ _
  rw [← he, G.iso _ _ hj.le]
  omega

theorem rev (t : ZMod n) (r : ℕ) :
    G.d (G.c t) (G.c (t-r)) = G.d (G.c t) (G.c (t+r)) := by
  let j := (r : ZMod n).val
  have h : j < n := ZMod.val_lt _
  have e : (j : ZMod n) = r := ZMod.natCast_zmod_val _
  have u := G.iso (t-j) j h.le
  rw [sub_add_cancel] at u
  rw [← e, G.sym, u, G.iso t j h.le]

theorem nearL (t : ZMod n) {r : ℕ} (hr : r ≤ n/2) :
    G.d (G.c t) (G.c (t-r)) = r := by
  rw [G.rev, G.iso t r (by omega)]
  omega

theorem nearR (t : ZMod n) {r : ℕ} (hr : r ≤ n/2) :
    G.d (G.c t) (G.c (t+r)) = r := by
  rw [G.iso t r (by omega)]
  omega

theorem across (t : ZMod n) {r : ℕ} (hr : r ≤ n/2) :
    G.d (G.c (t-r)) (G.c (t+r)) = span n r := by
  have e : t+r = (t-r) + (↑(2*r) : ZMod n) := by push_cast; ring
  rw [e, G.iso _ _ (by omega)]
  rfl

/-- A simple sphere path, retaining only the endpoint distance certificates.
Consecutive edges are not needed for the counting argument. -/
structure Path (t : ZMod n) (r : ℕ) (p : ℕ) (f : ℕ → V) : Prop where
  radial : ∀ i, i ≤ p → G.d (G.c t) (f i) = r
  left : ∀ i, i ≤ p → G.d (G.c (t-r)) (f i) ≤ i
  right : ∀ i, i ≤ p → G.d (G.c (t+r)) (f i) ≤ p-i
  inj : ∀ i j, i ≤ p → j ≤ p → f i = f j → i = j

structure System where
  p : ZMod n → ℕ → ℕ
  f : ZMod n → ℕ → ℕ → V
  valid : ∀ t r, r ≤ n/2 → G.Path t r (p t r) (f t r)

variable {G}
theorem Path.len {t : ZMod n} {r p : ℕ} {f : ℕ → V} (s : G.Path t r p f)
    (hr : r ≤ n/2) : span n r ≤ p := by
  have := G.tri (G.c (t-r)) (f 0) (G.c (t+r))
  rw [G.across t hr, G.sym (f 0)] at this
  have := s.left 0 (by omega)
  have := s.right 0 (by omega)
  omega
end Metric
end CycleFill

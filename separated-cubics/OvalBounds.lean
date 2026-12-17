import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Real inequalities for the three principal Wigner ovals of a cubic.
Here d is a squared distance, r a radius and A the modulus of the
linear coefficient after the cubic is centered. The interval checker
establishes the squared response gap independently of these lemmas.
-/

namespace OvalBounds

theorem root_sign {x y d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (bx : x ≤ 3/16) (by' : y ≤ 3/16) (hd : 16/3 ≤ d) :
    -1 + 4*(x+y) - (2*d+6)*x*y < 0 := by
  have h := mul_nonneg (sub_nonneg.mpr hd) (mul_nonneg hx hy)
  have h₁ := mul_nonneg (sub_nonneg.mpr bx) (sub_nonneg.mpr by')
  linarith

theorem far_sign {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (bx : x ≤ 1/4) (by' : y ≤ 1/4) (bz : z ≤ 1/4) :
    0 < 1 - 3*(x+y+z) + 34/3*(x*y+y*z+z*x) - 38*x*y*z := by
  let a := 1-4*x
  let b := 1-4*y
  let c := 1-4*z
  have ha : 0 ≤ a := by unfold a; linarith
  have hb : 0 ≤ b := by unfold b; linarith
  have hc : 0 ≤ c := by unfold c; linarith
  have i := mul_nonneg (mul_nonneg ha hb) hc
  have j := mul_nonneg (mul_nonneg ha hb) hz
  have k := mul_nonneg (mul_nonneg hb hc) hx
  have l := mul_nonneg (mul_nonneg hc ha) hy
  have m := mul_nonneg (mul_nonneg hx hy) hz
  dsimp [a,b,c] at i j k l
  linarith

theorem sizeA {a u v w : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hs : 18*a^2=(u-v)^2+(v-w)^2+(w-u)^2) :
    3*a ≤ u+v+w := by
  have h : (3*a)^2 ≤ (u+v+w)^2 := by
    linarith [mul_nonneg hu hv, mul_nonneg hv hw, mul_nonneg hw hu]
  by_contra! hn
  have k := mul_pos (sub_pos.mpr hn) (show 0 < 3*a+(u+v+w) by linarith)
  linarith

theorem discriminant {a u v w d b : ℝ} (ha : 0 ≤ a) (hb : a ≤ 2/3)
    (hd : 16/3 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hs : 3*a ≤ u+v+w) (h : (d+u)*(d+v)*(d+w) ≤ 27*b^2+4*a^3) :
    d^3/27+3*a ≤ b^2 := by
  have h₀ : 0 ≤ d := by linarith
  have h₁ : 0 ≤ d^2-(16/3)^2 := by nlinarith
  have h₂ : 0 ≤ (2/3:ℝ)^2-a^2 := by nlinarith
  have h₃ := mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hs)
  have h₄ := mul_nonneg h₀ (mul_nonneg hu hv)
  have h₅ := mul_nonneg h₀ (mul_nonneg hv hw)
  have h₆ := mul_nonneg h₀ (mul_nonneg hw hu)
  linarith [mul_nonneg h₁ ha, mul_nonneg h₂ ha, mul_nonneg hu (mul_nonneg hv hw)]

theorem disk_floor {a r b w d : ℝ} (ha : 0 ≤ a) (hA : a ≤ 2/3)
    (hr : 0 ≤ r) (hR : r ≤ 1/4)
    (hb : d^3/27+3*a ≤ b^2)
    (hw : b^2-6*(r^3+a*r)-(3*r^2+a)^2+18*r^2-6 ≤ w) :
    d^3/27-6+a/3+15*r^2 ≤ w := by
  have h : 0 ≤ 3-6*r-6*r^2-a-1/3 := by nlinarith
  have k : 0 ≤ 18-6*r-9*r^2-15 := by nlinarith
  linarith [mul_nonneg h ha, mul_nonneg k (sq_nonneg r)]

theorem circle_sign {a d w : ℝ} (ha : 0 ≤ a) (hd : 16/3 ≤ d)
    (h : d^3/27-6+a/3+15*(1/4)^2 ≤ w) : 0 < w := by
  have h' : 0 ≤ d^2 + d*(16/3) + (16/3)^2 := by nlinarith
  linarith [mul_nonneg (sub_nonneg.mpr hd) h']

theorem strict_threshold {a r d w : ℝ} (ha : 0 ≤ a) (hd : 162 < d^3)
    (h : d^3/27-6+a/3+15*r^2 ≤ w) : 0 < w := by
  linarith [sq_nonneg r]

theorem dominance {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : 2*(y^2+z^2) < x^2) : y+z < x := by
  by_contra! hn
  linarith [sq_nonneg (y-z), mul_nonneg (sub_nonneg.mpr hn)
    (show 0 ≤ y+z+x by linarith)]

#print axioms root_sign
#print axioms far_sign
#print axioms sizeA
#print axioms discriminant
#print axioms disk_floor
#print axioms circle_sign
#print axioms strict_threshold
#print axioms dominance

end OvalBounds

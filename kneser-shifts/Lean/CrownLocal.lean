import CrownFour
open Finset
namespace Crown
noncomputable section

def binary (a b c d : ℕ) : Prop :=
  (a = b ∨ a = c ∨ b = c) ∧ (a = b ∨ a = d ∨ b = d) ∧
  (a = c ∨ a = d ∨ c = d) ∧ (b = c ∨ b = d ∨ c = d)

set_option maxHeartbeats 1400000 in
theorem binary_one
    (xi xj xk xl yi yj yk yl hi hj hk hl gi gj gk gl : ℕ)
    (eij : hi = yj ∨ gj = xi)
    (eik : hi = yk ∨ gk = xi)
    (eil : hi = yl ∨ gl = xi)
    (eji : hj = yi ∨ gi = xj)
    (ejk : hj = yk ∨ gk = xj)
    (ejl : hj = yl ∨ gl = xj)
    (eki : hk = yi ∨ gi = xk)
    (ekj : hk = yj ∨ gj = xk)
    (ekl : hk = yl ∨ gl = xk)
    (eli : hl = yi ∨ gi = xl)
    (elj : hl = yj ∨ gj = xl)
    (elk : hl = yk ∨ gk = xl) :
    binary xi xj xk xl ∨ binary yi yj yk yl := by
  unfold binary
  grind (splits := 40) (gen := 20)
variable {α : Type*} [DecidableEq α] {T P Q : Finset α}
  {i j k l : α} {x y h g : α → ℕ}

def rect (a c b d e f : ℕ) : ZMod 2 :=
  cross {a,c} {b,e} + cross {a,c} {b,f} +
  (cross {a,c} {d,e} + cross {a,c} {d,f})

theorem rect_first (a c b d e : ℕ) :
    rect a c b b d e = 0 := by
  unfold rect
  exact twin_add _

theorem rect_second (a c b d e : ℕ) :
    rect a c b d e e = 0 := by
  unfold rect
  rw [twin_add, twin_add, add_zero]

theorem rect_equal (a c b d : ℕ) :
    rect a c b d b d = 0 := by
  unfold rect
  rw [pair_flip d b]
  simp [twin_add]

theorem rect_swap (a c b d : ℕ) :
    rect a c b d d b = 0 := by
  unfold rect
  rw [pair_flip d b]
  simp [twin_add]

theorem F_rect (q : Four T i j k l)
    (a : x i = x j) (b : x k = x l) :
    F T x y = rect (x i) (x k) (y i) (y j) (y k) (y l) := by
  rw [F_expand q, ← a, ← b]
  simp [rect]
  ac_rfl

theorem rect_ne {a c b d e f : ℕ} (hr : rect a c b d e f ≠ 0) :
    b ≠ d ∧ e ≠ f ∧ ¬ (b = e ∧ d = f) ∧ ¬ (b = f ∧ d = e) := by
  refine ⟨fun h => ?_,fun h => ?_,fun ⟨h,h'⟩ => ?_,fun ⟨h,h'⟩ => ?_⟩
  · rw [h, rect_first] at hr; exact hr rfl
  · rw [h, rect_second] at hr; exact hr rfl
  · rw [← h,← h', rect_equal] at hr; exact hr rfl
  · rw [← h,← h', rect_swap] at hr; exact hr rfl

set_option maxHeartbeats 1400000 in
theorem mate
    (xi xj xk xl yi yj yk yl hi hj hk hl gi gj gk gl : ℕ)
    (eij : hi = yj ∨ gj = xi)
    (eik : hi = yk ∨ gk = xi)
    (eil : hi = yl ∨ gl = xi)
    (eji : hj = yi ∨ gi = xj)
    (ejk : hj = yk ∨ gk = xj)
    (ejl : hj = yl ∨ gl = xj)
    (eki : hk = yi ∨ gi = xk)
    (ekj : hk = yj ∨ gj = xk)
    (ekl : hk = yl ∨ gl = xk)
    (eli : hl = yi ∨ gi = xl)
    (elj : hl = yj ∨ gj = xl)
    (elk : hl = yk ∨ gk = xl)
    (a : xi = xj) (b : xk = xl) (c : xi ≠ xk)
    (s : yi ≠ yj) (t : yk ≠ yl)
    (u : ¬(yi=yk ∧ yj=yl)) (v : ¬(yi=yl ∧ yj=yk)) :
    yi = hj ∧ yj = hi ∧ yk = hl ∧ yl = hk := by
  grind (splits := 30)

set_option maxHeartbeats 1400000 in
theorem mate2
    (xi xj xk xl yi yj yk yl hi hj hk hl gi gj gk gl : ℕ)
    (eij : hi = yj ∨ gj = xi)
    (eik : hi = yk ∨ gk = xi)
    (eil : hi = yl ∨ gl = xi)
    (eji : hj = yi ∨ gi = xj)
    (ejk : hj = yk ∨ gk = xj)
    (ejl : hj = yl ∨ gl = xj)
    (eki : hk = yi ∨ gi = xk)
    (ekj : hk = yj ∨ gj = xk)
    (ekl : hk = yl ∨ gl = xk)
    (eli : hl = yi ∨ gi = xl)
    (elj : hl = yj ∨ gj = xl)
    (elk : hl = yk ∨ gk = xl)
    (a : xi = xj) (b : xk = xl) (c : xi ≠ xk)
    (s : hi ≠ hj) (t : hk ≠ hl) :
    yi = hj ∧ yj = hi ∧ yk = hl ∧ yl = hk := by
  grind (splits := 30)

set_option maxHeartbeats 1400000 in
theorem triple
    (xi xj xk xl yi yj yk yl hi hj hk hl gi gj gk gl : ℕ)
    (eij : hi = yj ∨ gj = xi)
    (eik : hi = yk ∨ gk = xi)
    (_eil : hi = yl ∨ gl = xi)
    (eji : hj = yi ∨ gi = xj)
    (ejk : hj = yk ∨ gk = xj)
    (_ejl : hj = yl ∨ gl = xj)
    (eki : hk = yi ∨ gi = xk)
    (ekj : hk = yj ∨ gj = xk)
    (_ekl : hk = yl ∨ gl = xk)
    (eli : hl = yi ∨ gi = xl)
    (elj : hl = yj ∨ gj = xl)
    (elk : hl = yk ∨ gk = xl)
    (a : xi = xj) (b : xi = xk) (c : xi ≠ xl) :
    yi = yj ∨ yi = yk ∨ yj = yk := by
  grind (splits := 30)

def Adj (T : Finset α) (x h y g : α → ℕ) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → h i = y j ∨ g j = x i

omit [DecidableEq α] in
theorem Adj.rev (e : Adj T x h y g) : Adj T y g x h :=
 fun j mj i mi hji => (e i mi j mj hji.symm).symm

theorem binary_either (q : Four T i j k l) (edge : Adj T x h y g) :
    binary (x i) (x j) (x k) (x l) ∨ binary (y i) (y j) (y k) (y l) := by
  obtain ⟨mi,mj,mk,ml⟩ := q.mem
  exact binary_one
    (x i) (x j) (x k) (x l)
    (y i) (y j) (y k) (y l)
    (h i) (h j) (h k) (h l)
    (g i) (g j) (g k) (g l)
    (edge _ mi _ mj q.ij) (edge _ mi _ mk q.ik) (edge _ mi _ ml q.il)
    (edge _ mj _ mi q.ij.symm) (edge _ mj _ mk q.jk) (edge _ mj _ ml q.jl)
    (edge _ mk _ mi q.ik.symm) (edge _ mk _ mj q.jk.symm) (edge _ mk _ ml q.kl)
    (edge _ ml _ mi q.il.symm) (edge _ ml _ mj q.jl.symm) (edge _ ml _ mk q.kl.symm)

theorem F_eq_hrect (q : Four T i j k l) (edge : Adj T x h y g)
    (a : x i = x j) (b : x k = x l) (c : x i ≠ x k) :
    F T x y = rect (x i) (x k) (h i) (h j) (h k) (h l) := by
  rw [F_rect q a b]
  obtain ⟨mi,mj,mk,ml⟩ := q.mem
  have aux : y i = h j ∧ y j = h i ∧ y k = h l ∧ y l = h k →
      rect (x i) (x k) (y i) (y j) (y k) (y l) =
      rect (x i) (x k) (h i) (h j) (h k) (h l) := by
    rintro ⟨yi,yj,yk,yl⟩
    rw [yi,yj,yk,yl]
    unfold rect
    ac_rfl
  by_cases r : rect (x i) (x k) (y i) (y j) (y k) (y l) = 0
  · by_cases p : rect (x i) (x k) (h i) (h j) (h k) (h l) = 0
    · exact r.trans p.symm
    obtain ⟨s,t,_⟩ := rect_ne p
    exact aux (mate2
      (x i) (x j) (x k) (x l)
      (y i) (y j) (y k) (y l)
      (h i) (h j) (h k) (h l)
      (g i) (g j) (g k) (g l)
      (edge _ mi _ mj q.ij) (edge _ mi _ mk q.ik) (edge _ mi _ ml q.il)
      (edge _ mj _ mi q.ij.symm) (edge _ mj _ mk q.jk) (edge _ mj _ ml q.jl)
      (edge _ mk _ mi q.ik.symm) (edge _ mk _ mj q.jk.symm) (edge _ mk _ ml q.kl)
      (edge _ ml _ mi q.il.symm) (edge _ ml _ mj q.jl.symm) (edge _ ml _ mk q.kl.symm)
      a b c s t)
  obtain ⟨s,t,u,v⟩ := rect_ne r
  exact aux (mate
    (x i) (x j) (x k) (x l)
    (y i) (y j) (y k) (y l)
    (h i) (h j) (h k) (h l)
    (g i) (g j) (g k) (g l)
    (edge _ mi _ mj q.ij) (edge _ mi _ mk q.ik) (edge _ mi _ ml q.il)
    (edge _ mj _ mi q.ij.symm) (edge _ mj _ mk q.jk) (edge _ mj _ ml q.jl)
    (edge _ mk _ mi q.ik.symm) (edge _ mk _ mj q.jk.symm) (edge _ mk _ ml q.kl)
    (edge _ ml _ mi q.il.symm) (edge _ ml _ mj q.jl.symm) (edge _ ml _ mk q.kl.symm)
    a b c s t u v)

theorem F_triple (q : Four T i j k l) (edge : Adj T x h y g)
    (a : x i = x j) (b : x i = x k) : F T x y = 0 := by
  obtain ⟨mi,mj,mk,ml⟩ := q.mem
  rw [F_expand q, ← a, ← b]
  by_cases c : x i = x l
  · simp [← c]
  have t := triple
    (x i) (x j) (x k) (x l)
    (y i) (y j) (y k) (y l)
    (h i) (h j) (h k) (h l)
    (g i) (g j) (g k) (g l)
    (edge _ mi _ mj q.ij) (edge _ mi _ mk q.ik) (edge _ mi _ ml q.il)
    (edge _ mj _ mi q.ij.symm) (edge _ mj _ mk q.jk) (edge _ mj _ ml q.jl)
    (edge _ mk _ mi q.ik.symm) (edge _ mk _ mj q.jk.symm) (edge _ mk _ ml q.kl)
    (edge _ ml _ mi q.il.symm) (edge _ ml _ mj q.jl.symm) (edge _ ml _ mk q.kl.symm)
    a b c
  rcases t with t|t|t
  · simp [t, twin_add]
  · rw [t, pair_flip (y k) (y j)]
    simp [twin_add]
  · simp [t, twin_add]
end
end Crown

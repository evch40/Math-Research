import Renewal

/-!
# A zero-error growth rate for the complement of the seven-cycle

The capacity is the infimum of all nonnegative exponential majorants.
The theorem `arbitrarily_long_codes` also gives a direct finite formulation.
-/
open CycleCoding ResidualSeven
namespace CycleGrowth
noncomputable section

def Y (x : ℝ) := x^5 - x^2 - 8*x - 13
def P (x : ℝ) := x*(Y x)^2 - 3*x - 10 - Y x

private lemma y_mono {x y : ℝ} (hx : 2 ≤ x) (hxy : x < y) : Y x < Y y := by
  have hy : 2 ≤ y := le_trans hx hxy.le
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have aux {t : ℝ} (ht : 2 ≤ t) : 8*t ≤ t^4 := by
    have h : (2:ℝ)^3 ≤ t^3 := pow_le_pow_left₀ (by norm_num) ht 3
    nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ t by linarith)]
  have H : 0 < x^4 + x^3*y + x^2*y^2 + x*y^3 + y^4 - x - y - 8 := by
    linarith [aux hx, aux hy, show 0 < x^3*y by positivity,
      show 0 < x^2*y^2 by positivity, show 0 < x*y^3 by positivity]
  unfold Y
  linarith only [mul_pos (sub_pos.mpr hxy) H]

theorem root :
    ∃ x : ℝ, 2.055936965720 < x ∧ x < 2.055936965721 ∧
      3 < Y x ∧ P x = 0 ∧ ∀ t : ℝ, 2 < t → 3 < Y t → P t = 0 → t = x := by
  have hl : P 2.055936965720 < 0 := by norm_num [P,Y]
  have hr : 0 < P 2.055936965721 := by norm_num [P,Y]
  have hh : 3 < Y 2.055936965720 := by norm_num [Y]
  have hcont : Continuous P := by
    unfold P Y
    have cy : Continuous (fun t : ℝ => t^5 - t^2 - 8*t - 13) :=
      (((continuous_pow 5).sub (continuous_pow 2)).sub (continuous_const.mul continuous_id)).sub continuous_const
    exact (((continuous_id.mul (cy.pow 2)).sub
      (continuous_const.mul continuous_id)).sub continuous_const).sub cy
  obtain ⟨x, ⟨hx,hx'⟩, h0⟩ := intermediate_value_Icc
      (show (2.055936965720:ℝ) ≤ 2.055936965721 by norm_num)
      hcont.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hl.le,hr.le⟩)
  have hs : 2.055936965720 < x := lt_of_le_of_ne hx (by intro e; rw [e,h0] at hl; exact lt_irrefl _ hl)
  have ht : x < 2.055936965721 := lt_of_le_of_ne hx' (by intro e; rw [← e,h0] at hr; exact lt_irrefl _ hr)
  have hy := hh.trans (y_mono (by norm_num) hs)
  refine ⟨x,hs,ht,hy,h0,?_⟩
  have unique {r s : ℝ} (r2 : 2 < r) (rs : r < s) (ry : 3 < Y r)
      (r0 : P r = 0) (s0 : P s = 0) : False := by
    have ylt := y_mono r2.le rs
    have hs : 0 < Y s ^ 2 - 3 := by nlinarith
    have ht : 0 < r * (Y s + Y r) - 1 := by nlinarith
    unfold P at r0 s0
    linarith only [r0,s0,mul_pos (sub_pos.mpr rs) hs,mul_pos (sub_pos.mpr ylt) ht]
  intro t ht2 hty hp
  rcases lt_trichotomy t x with h|h|h
  · exact False.elim (unique ht2 h hty hp h0)
  · exact h
  · exact False.elim (unique (by linarith) h hy h0 hp)


theorem alphabet_bound {n m : ℕ} (h : Code plain n m) : (m:ℝ) ≤ 7^n := by
  obtain ⟨f,hf⟩ := h
  have inject : Function.Injective (fun i => (f i).2) := by
    intro i j hij
    by_contra he
    rcases hf i j he with hh|⟨k,hk⟩
    · exact hh
    · change (f i).2 = (f j).2 at hij
      rw [hij] at hk
      have bad : ∀ x : Letter, ¬ gap x.val x.val := by decide +kernel
      exact bad _ hk
  have bound := Fintype.card_le_of_injective _ inject
  simp only [Fintype.card_fin,Tail,Fintype.card_fun,Letter] at bound
  exact_mod_cast bound

def capacity := sInf {t : ℝ | 0 ≤ t ∧ ∀ n m : ℕ, Code plain n m → (m:ℝ) ≤ t^n}

theorem one {X : Type} [Nonempty X] (r : X → X → Prop) (n : ℕ) : Code r n 1 := by
  refine ⟨fun _ => (Classical.arbitrary X,fun _ => 0),?_⟩
  exact fun _ _ h => False.elim (h (Subsingleton.elim _ _))

def attainable {X : Type} (r : X → X → Prop) (n : ℕ) (z : ℝ) :=
  ∃ m : ℕ, Code r n m ∧ z ≤ m

theorem asymptotic {x : ℝ} (hx : 1 < x) (h : ∃ c : ℝ, 0 < c ∧
    ∀ n : ℕ, attainable plain n (c*x^n)) : x ≤ capacity := by
  obtain ⟨c,hc,h⟩ := h
  refine le_csInf ⟨7, by norm_num, fun _ _ hm => alphabet_bound hm⟩ ?_
  rintro t ⟨ht,hub⟩
  by_contra! e
  have hp : 0 < x := by linarith
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hc (show t/x < 1 from (div_lt_one hp).mpr e)
  obtain ⟨m,hm,hm'⟩ := h n
  rw [div_pow] at hn
  exact not_lt.mpr (hm'.trans (hub _ _ hm)) ((div_lt_iff₀ (pow_pos hp n)).mp hn)


private lemma uniform {x y : ℝ} (hx : 1 < x) (hy : 1 < y)
    (e : x^5 = 13 + 8*x + x^2 + y)
    (f : y*x^6 = 13*y*x + 8*y*x^2 + y*x^3 + (10 + 3*x + y)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      attainable plain n (c*x^n) ∧ attainable rs n (c*y*x^n) := by
  have px : 0 < x := by linarith
  have py : 0 < y := by linarith
  let c := (y*x^5)⁻¹
  have pc : 0 < c := by unfold c; positivity
  refine ⟨c,pc,?_⟩
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases h₀ : d < 6
    · have h₁ : c*y*x^d ≤ 1 := by
        calc c*y*x^d ≤ c*y*x^5 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx.le (by omega)) (by positivity)
          _ = 1 := by rw [mul_assoc]; exact inv_mul_cancel₀ (by positivity)
      have h₂ : c*x^d ≤ 1 := le_trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right pc.le hy.le) (pow_nonneg px.le d)) h₁
      have : Nonempty S := ⟨⟨(0,0),Or.inl rfl⟩⟩
      exact ⟨⟨1,one _ _, by simpa only [Nat.cast_one] using h₂⟩,
        ⟨1,one _ _, by simpa only [Nat.cast_one] using h₁⟩⟩
    · obtain ⟨n,rfl⟩ : ∃ n : ℕ, d = n+6 := ⟨d-6,by omega⟩
      obtain ⟨⟨a₀,ha₀,la₀⟩,⟨b₀,hb₀,lb₀⟩⟩ := ih n (by omega)
      obtain ⟨⟨a₁,ha₁,la₁⟩,⟨b₁,hb₁,lb₁⟩⟩ := ih (n+1) (by omega)
      obtain ⟨⟨a₂,ha₂,la₂⟩,⟨b₂,hb₂,lb₂⟩⟩ := ih (n+2) (by omega)
      obtain ⟨⟨a₃,ha₃,la₃⟩,⟨b₃,hb₃,lb₃⟩⟩ := ih (n+3) (by omega)
      constructor
      · refine ⟨_,ordinary ha₁ ha₂ ha₃ hb₁,?_⟩
        push_cast
        simp only [pow_add] at la₁ la₂ la₃ lb₁ ⊢
        linarith only [la₁,la₂,la₃,lb₁,congrArg (fun z => c*x^n*x*z) e]
      · refine ⟨_,strengthened hb₁ hb₂ hb₃ ha₀ ha₁ hb₀,?_⟩
        push_cast
        simp only [pow_add] at lb₁ lb₂ lb₃ la₁ ⊢
        linarith only [lb₁,lb₂,lb₃,la₀,la₁,lb₀,congrArg (fun z => c*x^n*z) f]

private theorem derived {x : ℝ} (hx : 1 < x) (hy : 1 < Y x) (hp : P x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, attainable plain n (c*x^n) := by
  have e : x^5 = 13 + 8*x + x^2 + Y x := by unfold Y; ring
  have f : Y x*x^6 = 13*Y x*x + 8*Y x*x^2 + Y x*x^3 + (10 + 3*x + Y x) := by
    unfold P at hp
    linarith only [congrArg (fun z => Y x * x * z) e, hp]
  obtain ⟨c,hc,H⟩ := uniform hx hy e f
  exact ⟨c,hc,fun n => (H n).1⟩

theorem lower {x : ℝ} (hx : 1 < x) (hy : 1 < Y x) (hp : P x = 0) :
    x ≤ capacity :=
  asymptotic hx (derived hx hy hp)

theorem main_bound : 2.055936965720 < capacity := by
  obtain ⟨x,hx,_,hy,hp,_⟩ := root
  exact lt_of_lt_of_le hx (lower (by linarith) (by linarith) hp)


/-- No auxiliary quantities occur in this formulation. -/
theorem arbitrarily_long_codes (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∃ m : ℕ, ∃ w : Fin m → Fin n → Fin 7,
      (∀ i j, i ≠ j → ∃ k, ((w i k).val + 1) % 7 = (w j k).val ∨
        ((w j k).val + 1) % 7 = (w i k).val) ∧
      (2.055936965720 : ℝ)^n < m := by
  obtain ⟨x,hx,_,hy,hp,_⟩ := root
  obtain ⟨c,hc,H⟩ := derived (by linarith) (by linarith) hp
  have px : 0 < x := by linarith
  have hq : 2.055936965720/x < 1 := (div_lt_one px).mpr hx
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one hc hq
  have hs : (2.055936965720/x)^(r+N) < c := by
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) hq.le (by omega)) hr
  obtain ⟨m, ⟨w,hw⟩, hm⟩ := H (r+N)
  rw [div_pow] at hs
  refine ⟨r+N,by omega,m,fun i => (w i).2,?_,lt_of_lt_of_le ((div_lt_iff₀ (pow_pos px _)).mp hs) hm⟩
  intro i j h
  exact (hw i j h).resolve_left (fun hp => hp)

#print axioms arbitrarily_long_codes
#print axioms root
#print axioms ordinary
#print axioms strengthened
#print axioms lower
#print axioms main_bound
end
end CycleGrowth


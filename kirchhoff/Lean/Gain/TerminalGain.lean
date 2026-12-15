import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A six-terminal greedy-gain obstruction

This file proves the exact two-step calculation for the rational signal
of Section 4 in *Kirchhoff-index augmentation III*.  Every unordered pair
is eligible. The proof treats a short as imposing equality of the two
potentials and computes the actual minimum squared energy distance to
that subspace. The transfer to simple graphs is a separate paper proof.
-/

namespace KirchhoffGreedy
noncomputable section

inductive Vertex | p₁ | p₂ | n₁ | n₂ | u | v
  deriving DecidableEq
open Vertex
abbrev Pot := Vertex → ℝ

/-- Energy pairing: four core links of conductance 1/4, four spokes
of conductance 1/16. No other links. -/
def B (f g : Pot) : ℝ :=
  ((f p₁ - f n₁) * (g p₁ - g n₁) + (f p₁ - f n₂) * (g p₁ - g n₂) +
   (f p₂ - f n₁) * (g p₂ - g n₁) + (f p₂ - f n₂) * (g p₂ - g n₂)) / 4 +
  ((f u - f p₁) * (g u - g p₁) + (f u - f p₂) * (g u - g p₂) +
   (f v - f n₁) * (g v - g n₁) + (f v - f n₂) * (g v - g n₂)) / 16

def E (f : Pot) : ℝ := B f f

lemma B_comm (f g : Pot) : B f g = B g f := by unfold B; ring
lemma B_sub (f g h : Pot) : B (f-g) h = B f h - B g h := by
  simp only [B, Pi.sub_apply]
  ring
lemma B_scale (f g : Pot) (a : ℝ) : B (a • f) g = a * B f g := by
  simp only [B, Pi.smul_apply, smul_eq_mul]
  ring
lemma E_nonneg (f : Pot) : 0 ≤ E f := by
  unfold E B
  simp only [← sq]
  positivity
lemma E_add (f g : Pot) : E (f+g) = E f + 2 * B f g + E g := by
  simp only [E, B, Pi.add_apply]
  ring

def phase : Pot
  | p₁ | p₂ | u => 1/2
  | n₁ | n₂ | v => -1/2

def sideP : Pot | p₁ => 1 | p₂ => -1 | _ => 0
def sideN : Pot | n₁ => 1 | n₂ => -1 | _ => 0

/-- Inverse kernel in the gauge where the mean of the four core
potentials is zero. -/
def K (a b : Vertex) : ℝ :=
  phase a * phase b + (8/9) * (sideP a * sideP b + sideN a * sideN b) +
  (if a = u ∧ b = u then 8 else 0) + (if a = v ∧ b = v then 8 else 0)

lemma K_eval (a : Vertex) (f : Pot) :
    B (K a) f = f a - (f p₁ + f p₂ + f n₁ + f n₂) / 4 := by
  cases a <;> norm_num [B, K, phase, sideP, sideN] <;> ring

def dipole (a b : Vertex) : Pot := K a - K b

lemma dipole_eval (a b : Vertex) (f : Pot) :
    B (dipole a b) f = f a - f b := by
  rw [dipole, B_sub, K_eval, K_eval]
  ring

lemma uv_R : dipole u v u - dipole u v v = 17 := by
  norm_num [dipole, K, phase, sideP, sideN]

/-- Projection after the auxiliary pair has been shorted. -/
def project (f : Pot) : Pot := f - ((f u - f v)/17) • dipole u v

lemma project_equal (f : Pot) : project f u = project f v := by
  simp only [project, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [sub_eq_iff_eq_add.mp uv_R]
  ring

lemma project_eval (a b : Vertex) (f : Pot) (hf : f u = f v) :
    B (project (dipole a b)) f = f a - f b := by
  rw [project, B_sub, B_scale, dipole_eval, dipole_eval, hf]
  ring


/-- The infimum squared energy distance has value d and is attained. -/
def IsDrop (C : Pot → Prop) (f : Pot) (d : ℝ) : Prop :=
  (∃ z, C z ∧ E (f-z) = d) ∧ ∀ z, C z → d ≤ E (f-z)

lemma projection_drop (C : Pot → Prop) (f z : Pot) (d : ℝ)
    (hz : C z) (hE : E (f-z) = d)
    (ho : ∀ y, C y → B (f-z) (z-y) = 0) :
    IsDrop C f d := by
  refine ⟨⟨z, hz, hE⟩, fun y hy => ?_⟩
  have h : f-y = (f-z) + (z-y) := by exact (sub_add_sub_cancel f z y).symm
  rw [h, E_add, hE, ho y hy]
  linarith [E_nonneg (z-y)]

def score (f d : Pot) (a b : Vertex) : ℝ :=
  (f a - f b)^2 / (d a - d b)

/-- A rank-one evaluation from a dipole, with the degenerate case
included so that the statement covers every ordered pair. -/
lemma score_drop (C : Pot → Prop) (f d : Pot) (a b : Vertex)
    (hstable : ∀ x : ℝ, C (f - x • d))
    (he : ∀ z, C z → B d z = z a - z b)
    (hd : B d d = d a - d b)
    (hdeg : d a - d b = 0 → f a = f b) :
    IsDrop (fun z => C z ∧ z a = z b) f (score f d a b) := by
  let x := (f a - f b) / (d a - d b)
  let z := f - x • d
  have hx : x * (d a - d b) = f a - f b := by
    by_cases h : d a - d b = 0
    · rw [h, hdeg h, mul_zero, sub_self]
    · exact div_mul_cancel₀ _ h
  have hz : z a = z b := by
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hs : f-z = x • d := sub_sub_cancel _ _
  apply projection_drop _ _ z _ ⟨hstable x, hz⟩
  · rw [hs, E, B_scale, B_comm, B_scale, hd, hx]
    unfold score
    dsimp [x]
    ring
  · intro y hy
    rw [hs, B_scale, B_comm, B_sub, B_comm z, B_comm y,
        he z (hstable x), he y hy.1, hz, hy.2]
    ring

lemma B_zero (d f : Pot) (hd : B d d = 0) : B d f = 0 := by
  have h (a : ℝ) : 0 ≤ E f + 2 * a * B d f := by
    have hp := E_nonneg (a • d + f)
    rw [E_add, B_scale, show E (a • d) = 0 by
      rw [E, B_scale, B_comm, B_scale, hd]; ring] at hp
    linarith
  by_contra hn
  have he : E f + 2 * (-(E f+1) / (2 * B d f)) * B d f = -1 := by
    field_simp
    ring
  linarith [h (-(E f+1) / (2 * B d f))]

def signal : Pot
  | p₁ | p₂ => 5/6
  | n₁ | n₂ => -5/6
  | u => 2577/1250
  | v => -2577/1250

def first (a b : Vertex) := score signal (dipole a b) a b
def second (a b : Vertex) := score (project signal) (project (dipole a b)) a b

theorem first_drop (a b : Vertex) :
    IsDrop (fun z => z a = z b) signal (first a b) := by
  have h := score_drop (fun _ => True) signal (dipole a b) a b
    (fun _ => trivial) (fun z _ => dipole_eval a b z)
    (dipole_eval a b _) (by
      intro h
      apply sub_eq_zero.mp
      rw [← dipole_eval a b, B_zero _ _ (by rw [dipole_eval, h])])
  simpa only [true_and, first] using h

theorem second_drop (a b : Vertex) :
    IsDrop (fun z => z u = z v ∧ z a = z b) (project signal) (second a b) := by
  apply score_drop (fun z => z u = z v)
  · intro x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, project_equal]
  · exact project_eval a b
  · exact project_eval a b _ (project_equal _)
  · intro h
    apply sub_eq_zero.mp
    rw [← project_eval a b _ (project_equal _),
      B_zero _ _ (by rw [project_eval a b _ (project_equal _), h])]

theorem auxiliary_projection :
    E (signal - project signal) = first u v := by
  rw [project, sub_sub_cancel, E, B_scale, B_comm, B_scale,
      dipole_eval, uv_R, first, score, uv_R]
  ring

def matching : Pot
  | u => 2577/1250 - 5/6
  | v => -2577/1250 + 5/6
  | _ => 0

theorem matching_drop :
    IsDrop (fun z => z p₁ = z n₁ ∧ z p₂ = z n₂) signal (25/9) := by
  apply projection_drop _ _ matching _ ⟨rfl, rfl⟩
  · norm_num [E, B, signal, matching]
  · intro y hy
    simp only [B, Pi.sub_apply, signal, matching, hy.1, hy.2]
    ring

lemma pythagoras (z : Pot) (hz : z u = z v) :
    E (signal-z) = first u v + E (project signal-z) := by
  have h : signal-z = (signal-project signal) + (project signal-z) :=
    (sub_add_sub_cancel _ _ _).symm
  have hn : B (signal-project signal) (project signal-z) = 0 := by
    rw [show signal - project signal = ((signal u - signal v) / 17) • dipole u v
         from sub_sub_cancel _ _, B_scale, dipole_eval]
    simp only [Pi.sub_apply, project_equal, hz, sub_self, mul_zero]
  rw [h, E_add, hn, auxiliary_projection]
  ring

theorem joint_drop (a b : Vertex) :
    IsDrop (fun z => z u = z v ∧ z a = z b) signal (first u v + second a b) := by
  obtain ⟨⟨z, hz, he⟩, hl⟩ := second_drop a b
  refine ⟨⟨z, hz, ?_⟩, fun y hy => ?_⟩
  · rw [pythagoras _ hz.1, he]
  · rw [pythagoras _ hy.1]
    linarith [hl _ hy]

/-- All ordered pairs tied for the first score represent the same short. -/
theorem first_max (a b : Vertex) :
    first a b ≤ first u v ∧
    (first a b = first u v → (a=u ∧ b=v) ∨ (a=v ∧ b=u)) := by
  cases a <;> cases b <;>
    norm_num [first, score, signal, dipole, K, phase, sideP, sideN]

theorem second_max (a b : Vertex) : second a b ≤ second p₁ n₁ := by
  cases a <;> cases b <;>
    norm_num [second, score, signal, project, dipole, K, phase, sideP, sideN]

theorem exact_ratio :
    (first u v + second p₁ n₁)/(25/9) = 25534809/40625000 := by
  norm_num [first, second, score, signal, project, dipole, K, phase, sideP, sideN]

theorem every_second_choice (a b : Vertex) :
    (first u v + second a b)/(25/9) < 22/35 := by
  have h := second_max a b
  have e := exact_ratio
  linarith

#print axioms first_drop
#print axioms second_drop
#print axioms joint_drop
#print axioms matching_drop
#print axioms first_max
#print axioms second_max
#print axioms exact_ratio
#print axioms every_second_choice

end
end KirchhoffGreedy

import MeshBudget
import MeshExistence

/-! Unit-budget acquisition. The acquired entries are changes, with the
known intact reading already subtracted. They are actual dot products
of voltages with perimeter vectors. Error bounds are per scalar change. -/
namespace Mesh.Two
open Mesh.One Finset
noncomputable section
variable {n : ℕ} {e f : Branch n} {t u r τ ε : ℝ} {z w : Bool → Field}

def amplify (a : ℝ) (v : Field) : Field := fun i j => a * v i j

private theorem lap_scale (n : ℕ) (a : ℝ) (v : Field) :
    lap n (amplify a v) = amplify a (lap n v) := by
  funext i j
  simp only [lap,line,jump,tr,amplify,mul_add,mul_sub,mul_ite,mul_zero]

private theorem scale_permitted {M a : ℝ} {v : Field} (h : Permitted n v M)
    (ha : 0≤a) (hM : a*M=1) : Permitted n (amplify a v) 1 := by
  refine ⟨balanced _ _,?_,?_⟩
  · intro i j hi hi' hj hj'
    rw [lap_scale,amplify,h.2.1 i j hi hi' hj hj',mul_zero]
  · have hb := mul_le_mul_of_nonneg_left h.2.2 ha
    rw [hM] at hb
    refine le_trans ?_ hb
    unfold budget total
    rw [lap_scale]
    simp only [amplify,abs_mul,abs_of_nonneg ha,← mul_sum,mul_div_assoc]
    exact le_refl _

def source (n : ℕ) (r : ℝ) (j : Bool) := amplify (1/7) (drive n r j)
def sense (n : ℕ) (i : Moment) := amplify (1/2) (grid n (field i))

theorem unit_budget (hn : 2≤n) (hr : r^2=2) :
    (∀ j, Permitted n (source n r j) 1) ∧ (∀ i, Permitted n (sense n i) 1) := by
  constructor
  · intro j
    exact scale_permitted (a:=1/7) (perimeter_drive hn hr j) (by norm_num) (by norm_num)
  · intro i
    exact scale_permitted (a:=1/2) (perimeter_sense hn i) (by norm_num) (by norm_num)

/-- The applied currents are lap n (source n r j). -/
def Record (e f : Branch n) (t u r : ℝ) (z : Bool → Field) :=
  ∀ j, Solves e f t u (source n r j) (z j)

def moments (n : ℕ) (r : ℝ) (z : Bool → Field) : Response :=
  fun i j => dot n (z j) (lap n (sense n i)) -
             dot n (source n r j) (lap n (sense n i))

def boost (z : Bool → Field) := fun j => amplify 7 (z j)
def raw (P : Response) : Response := fun i j => 14 * P i j

private theorem scale_solve {p q : Field} (a : ℝ) (h : Solves e f t u p q) :
    Solves e f t u (amplify a p) (amplify a q) := by
  intro i j hi hj
  rw [lap_scale,lap_scale,amplify,amplify,h i j hi hj]
  unfold drop amplify
  ring

theorem Record.boosted (h : Record e f t u r z) : Scans e f t u r (boost z) := by
  intro j
  have hs : amplify 7 (source n r j) = drive n r j := by
    funext i k
    unfold source amplify
    ring
  rw [← hs]
  exact scale_solve 7 (h j)

theorem Connected.record (h : Connected e f t u) (r : ℝ) :
    ∃ z, Record e f t u r z := by
  obtain ⟨z,hz⟩ := h.scans r
  exact ⟨fun j => amplify (1/7) (z j),fun j => scale_solve (1/7) (hz j)⟩

theorem record_iff_connected (hr : r^2=2) (hd : e≠f) (ht : t≤1) (hu : u≤1) :
    (∃ z, Record e f t u r z) ↔ Connected e f t u :=
  ⟨fun ⟨z,h⟩ => (scans_iff_connected hr hd ht hu).mp ⟨boost z,h.boosted⟩,
   fun hc => hc.record r⟩

theorem raw_moments (n : ℕ) (r : ℝ) (z : Bool → Field) :
    raw (moments n r z) = readings n r (boost z) := by
  funext i j
  have left (a : ℝ) (v w : Field) : dot n (amplify a v) w = a * dot n v w := by
    rw [dot_comm]
    unfold amplify
    rw [dot_scale,dot_comm]
  unfold raw moments readings sense source boost
  rw [lap_scale,left,left]
  unfold amplify
  rw [dot_scale,dot_scale]
  ring

theorem record_same (hc : Connected e f t u)
    (h : Record e f t u r z) (k : Record e f t u r w) :
    moments n r z = moments n r w := by
  have he := same_data h.boosted k.boosted hc
  rw [←raw_moments,←raw_moments] at he
  funext i j
  have h₀ := congrFun (congrFun he i) j
  unfold raw at h₀
  linarith

/-- A permitted support and the pair of measured voltage fields. -/
def Measured (τ r : ℝ) (S : Branch n → Prop) (z : Bool → Field) :=
  (S=(fun _ => False) ∧ ∃ e : Branch n, Record e e 0 0 r z) ∨
  (∃ e t, τ≤t ∧ t≤1 ∧ S=(fun g => g=e) ∧ Record e e t 0 r z) ∨
  (∃ e f t u, e≠f ∧ τ≤t ∧ t≤1 ∧ τ≤u ∧ u≤1 ∧
     S=(fun g => g=e ∨ g=f) ∧ Record e f t u r z)

variable {S T : Branch n → Prop} {obs : Response}

theorem Measured.admissible (h : Measured τ r S z) : Admissible τ r S (boost z) := by
  rcases h with ⟨rfl,e,hs⟩ | ⟨e,t,ht,ht',rfl,hs⟩ |
    ⟨e,f,t,u,hd,ht,ht',hu,hu',rfl,hs⟩
  · exact Or.inl ⟨rfl,e,hs.boosted⟩
  · exact Or.inr (Or.inl ⟨e,t,ht,ht',rfl,hs.boosted⟩)
  · exact Or.inr (Or.inr ⟨e,f,t,u,hd,ht,ht',hu,hu',rfl,hs.boosted⟩)

theorem Measured.physical (h : Measured τ r S z) (hr : r^2=2) :
    Physical τ r S (raw (moments n r z)) := by
  rw [raw_moments]
  exact h.admissible.physical hr

theorem Within.raw_scale {P Q : Response} (h : Within P Q ε) :
    Within (raw P) (raw Q) (14*ε) := by
  intro i j
  unfold raw
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<14)]
  exact mul_le_mul_of_nonneg_left (h i j) (by norm_num)

theorem measured_identifies (hr : r^2=2) (hτ : 0<τ)
    (hz : Measured τ r S z) (hw : Measured τ r T w)
    (ht : 18816*(n:ℝ)^5*ε < τ)
    (ha : Within (moments n r z) obs ε) (hb : Within (moments n r w) obs ε) :
    S=T := noisy_identifies hr hτ.le (hz.physical hr) (hw.physical hr)
      (by linarith) ha.raw_scale hb.raw_scale

theorem measured_separation (hr : r^2=2) (hτ : 0<τ) (hn : 2≤n)
    (hz : Measured τ r S z) (hw : Measured τ r T w) (hd : S≠T) :
    ∃ i j, τ / (9408*(n:ℝ)^5) ≤ |moments n r z i j - moments n r w i j| := by
  obtain ⟨i,j,h⟩ := circuit_separation hr hτ (by omega) hz.admissible hw.admissible hd
  rw [←raw_moments,←raw_moments,raw,raw,←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<14)] at h
  refine ⟨i,j,?_⟩
  have h₀ : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  rw [div_le_iff₀ (by positivity)] at h ⊢
  linarith

#print axioms unit_budget
#print axioms record_iff_connected
#print axioms record_same
#print axioms measured_identifies
#print axioms measured_separation
end
end Mesh.Two

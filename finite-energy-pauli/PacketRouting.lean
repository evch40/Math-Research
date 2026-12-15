import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Coherent packet identities and finite cube pairings

Checks the scalar polynomial and opposite-displacement identities in the
Schwartz Pauli partners argument, and the fibers and signs of the packet
labels for any number of other directions. The final statement about
spatial centers assumes the indicated separation of the two codes.
No analytic convergence or full Pauli nonuniqueness theorem is claimed.
-/

noncomputable section
open scoped ComplexConjugate
namespace PacketRouting

/-- An opposite displacement in a second measurement contributes the inverse
modulation, even when both input fields are nonzero at the original carrier. -/
theorem opposite_phase (p q z : ℂ) (hz : Complex.normSq z = 1) :
    Complex.normSq (p + z * q) = Complex.normSq (q + conj z * p) := by
  have h : z * conj z = 1 := by rw [Complex.mul_conj, hz, Complex.ofReal_one]
  have he : p + z * q = z * (q + conj z * p) := by
    rw [mul_add, ← mul_assoc, h]
    ring
  rw [he, Complex.normSq_mul, hz, one_mul]

/-- The two three-term polynomials have disjoint frequency indices and
identical powers on the unit circle. -/
theorem polynomial_pair (a b z : ℂ) (t : ℝ) (hz : Complex.normSq z = 1) :
    Complex.normSq ((1 + (t : ℂ) * z) * (a + b*z)) =
    Complex.normSq (z^3 * (1 + (t : ℂ) * z) * (conj b + conj a*z)) := by
  have h : z * conj z = 1 := by rw [Complex.mul_conj, hz, Complex.ofReal_one]
  have he : conj b + conj a * z = z * conj (a + b*z) := by
    rw [map_add, map_mul, mul_add, mul_left_comm z (conj b) (conj z), h]
    ring
  rw [he, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul (z^3),
    Complex.normSq_mul z, Complex.normSq_conj, map_pow, hz]
  ring

/-- At fixed outer powers the central coefficient changes by exactly the
power of (1-t²)a. This is the additive step in the envelope decomposition. -/
theorem middle_power (a b : ℂ) (t : ℝ)
    (h : Complex.normSq b = t^2 * Complex.normSq a) :
    Complex.normSq (conj a + (t : ℂ)*conj b) =
      Complex.normSq (b + (t : ℂ)*a) + (1-t^2)^2 * Complex.normSq a := by
  have e : Complex.normSq (conj a + (t : ℂ)*conj b) -
      Complex.normSq (b + (t : ℂ)*a) =
      (1-t^2) * (Complex.normSq a - Complex.normSq b) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [h] at e
  rw [← sub_eq_iff_eq_add']
  rw [e]
  ring

variable {d : ℕ}
abbrev Bits (d : ℕ) := Fin d → Bool
abbrev Cell (d : ℕ) := Finset (Fin d)

def bitSign (x : Bool) : ℤ := if x then -1 else 1
def digitSign (a : Bits d) : ℤ := ∏ i, bitSign (a i)
def vertexSign (I : Cell d) : ℤ := (-1) ^ I.card

def flip (a : Bits d) (i : Fin d) : Bits d := Function.update a i (!a i)

theorem flip_sign (a : Bits d) (i : Fin d) :
    digitSign (flip a i) = -digitSign a := by
  have h : i ∈ (Finset.univ : Cell d) := Finset.mem_univ i
  have hn : bitSign (!(a i)) = -bitSign (a i) := by cases a i <;> decide
  have equ : (∏ k ∈ Finset.univ.erase i, bitSign (flip a i k)) =
       ∏ k ∈ Finset.univ.erase i, bitSign (a k) := by
    refine Finset.prod_congr rfl ?_
    intro j hj
    rw [flip, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  unfold digitSign
  rw [← Finset.prod_erase_mul _ (fun k => bitSign (flip a i k)) h,
    ← Finset.prod_erase_mul _ (fun k => bitSign (a k)) h, equ]
  rw [flip, Function.update_self, hn, mul_neg]

theorem flip_ne (a : Bits d) (i : Fin d) : flip a i ≠ a := by
  intro he
  have h := congrFun he i
  simp [flip] at h

/-- The large labels of a translated packet: selected coordinates and
their preceding bits. -/
def large (a : Bits d) (I : Cell d) : Cell d × (Fin d → Bits d) :=
  (I,fun i j => if i ∈ I ∧ j < i then a j else false)

/-- The unswitched bits that still contribute their small translations. -/
def small (a : Bits d) (I : Cell d) : Bits d :=
  fun j => if j ∈ I then false else a j

def key (a : Bits d) (I : Cell d) := (large a I, small a I)

theorem key_flip (a : Bits d) {I : Cell d} (hI : I.Nonempty) :
    key (flip a (I.max' hI)) I = key a I := by
  have hm := I.max'_mem hI
  apply Prod.ext
  · apply Prod.ext
    · rfl
    funext i j
    change (if i ∈ I ∧ j < i then flip a (I.max' hI) j else false) =
      (if i ∈ I ∧ j < i then a j else false)
    split
    · next h =>
        have hn := ne_of_lt (lt_of_lt_of_le h.2 (I.le_max' _ h.1))
        exact Function.update_of_ne hn _ _
    · rfl
  · funext j
    by_cases he : j = I.max' hI
    · subst j
      simp [key,small,hm]
    · simp [key, small, flip, Function.update_of_ne he]

/-- Exactly two packets occupy every noncentral prefix site, for every d. -/
theorem key_fiber (a b : Bits d) {I J : Cell d} (hI : I.Nonempty) :
    key a I = key b J ↔
    I = J ∧ (b = a ∨ b = flip a (I.max' hI)) := by
  constructor
  · intro he
    have hIJ : I = J := congrArg (fun z => z.1.1) he
    subst J
    have hbits : ∀ j, j ≠ I.max' hI → b j = a j := by
      intro j hn
      by_cases hj : j ∈ I
      · have hlt := lt_of_le_of_ne (I.le_max' j hj) hn
        have h := congrArg (fun z => z.1.2 (I.max' hI) j) he.symm
        simpa [large, key, I.max'_mem hI, hlt] using h
      · have h := congrArg (fun z => z.2 j) he.symm
        simpa [small, key, hj] using h
    refine ⟨rfl, ?_⟩
    by_cases hb : b (I.max' hI) = a (I.max' hI)
    · left
      funext j
      by_cases hj : j = I.max' hI
      · simpa [hj] using hb
      · exact hbits j hj
    · right
      funext j
      by_cases hj : j = I.max' hI
      · subst j
        rw [flip, Function.update_self]
        cases ha : a (I.max' hI) <;> cases hb' : b (I.max' hI) <;> simp_all
      · rw [flip, Function.update_of_ne hj]
        exact hbits j hj
  · rintro ⟨rfl,rfl | rfl⟩
    · rfl
    · exact (key_flip _ hI).symm


/-- If distinct large codes are farther apart than the spread of the
small translations, and the latter subset sums are injective, the actual
real-valued centers have the same fibers as the labels. -/
theorem center_fiber
    (U : (Cell d × (Fin d → Bits d)) → ℝ) (V : Bits d → ℝ)
    (hv : Function.Injective V) (gap : ℝ)
    (sep : ∀ a b : Bits d, ∀ I J : Cell d,
      large a I ≠ large b J → gap ≤ |U (large a I) - U (large b J)|)
    (spread : ∀ a b : Bits d, |V a - V b| < gap)
    (a b : Bits d) {I J : Cell d} (hI : I.Nonempty) :
    U (large a I) + V (small a I) = U (large b J) + V (small b J) ↔
    I = J ∧ (b = a ∨ b = flip a (I.max' hI)) := by
  rw [← key_fiber a b hI]
  constructor
  · intro h
    have hlarge : large a I = large b J := by
      by_contra he
      have hall := sep a b I J he
      have eq : U (large a I) - U (large b J) = V (small b J) - V (small a I) := by
        linarith
      rw [eq] at hall
      exact (not_lt_of_ge hall) (spread _ _)
    rw [hlarge] at h
    exact Prod.ext hlarge (hv (add_left_cancel h))
  · intro h
    exact congrArg (fun z => U z.1 + V z.2) h

/-- Every distinct pair of prefix vertices with equal key has opposite sign. -/
theorem prefix_opposite (a b : Bits d) {I J : Cell d}
    (hI : I.Nonempty) (he : key a I = key b J) (hne : (a,I) ≠ (b,J)) :
    digitSign a * vertexSign I = -(digitSign b * vertexSign J) := by
  rcases (key_fiber a b hI).mp he with ⟨rfl,rfl|rfl⟩
  · exact False.elim (hne rfl)
  · rw [flip_sign]
    ring

def toggle (i : Fin d) (I : Cell d) : Cell d :=
  if i ∈ I then I.erase i else insert i I

theorem toggle_erase (i : Fin d) (I : Cell d) :
    (toggle i I).erase i = I.erase i := by
  unfold toggle
  split
  · exact Finset.erase_idem
  · exact Finset.erase_insert_eq_erase _ _

theorem toggle_ne (i : Fin d) (I : Cell d) : toggle i I ≠ I := by
  by_cases h : i ∈ I
  · have h' : i ∉ toggle i I := by simp [toggle,h]
    exact fun e => h' (e.symm ▸ h)
  · have h' : i ∈ toggle i I := by simp [toggle,h]
    exact fun e => h (e ▸ h')

theorem toggle_sign (i : Fin d) (I : Cell d) :
    vertexSign (toggle i I) = -vertexSign I := by
  unfold toggle vertexSign
  split
  · next hi =>
      have eq : (I.erase i).card + 1 = I.card := by
        rw [← Finset.card_insert_of_notMem (Finset.notMem_erase i I)]
        rw [Finset.insert_erase hi]
      nth_rw 1 [← eq]
      rw [pow_succ]
      ring
  · next hi =>
      rw [Finset.card_insert_of_notMem hi, pow_succ]
      ring

/-- In another view all directions but the observed one remain visible. -/
theorem erase_fiber (i : Fin d) (I J : Cell d) :
    I.erase i = J.erase i ↔ J = I ∨ J = toggle i I := by
  constructor
  · intro h
    by_cases hi : i ∈ I
    · by_cases hj : i ∈ J
      · left
        have hs := congrArg (fun S : Cell d => insert i S) h.symm
        simpa [Finset.insert_erase hi, Finset.insert_erase hj] using hs
      · right
        rw [toggle, ite_eq_left hi, h, Finset.erase_eq_of_notMem hj]
    · by_cases hj : i ∈ J
      · right
        rw [Finset.erase_eq_of_notMem hi] at h
        rw [toggle, ite_eq_right hi, h, Finset.insert_erase hj]
      · left
        rwa [Finset.erase_eq_of_notMem hi, Finset.erase_eq_of_notMem hj, eq_comm] at h
  · rintro (rfl|rfl)
    · rfl
    · exact (toggle_erase i I).symm

/-- A duplicated waveform has a branch flag. After its two base copies
are removed, the flag remains visible exactly when a visible step occurs. -/
def remainingKey (i : Fin d) (x : Bool × Cell d) : Cell d × Bool :=
  (x.2.erase i, if x.2.erase i = ∅ then false else x.1)

def mate (i : Fin d) (x : Bool × Cell d) : Bool × Cell d :=
  if x.2.erase i = ∅ then (!x.1,x.2) else (x.1,toggle i x.2)

theorem mate_sign (i : Fin d) (x : Bool × Cell d) :
    bitSign (mate i x).1 * vertexSign (mate i x).2 =
    -(bitSign x.1 * vertexSign x.2) := by
  have hb : bitSign (!x.1) = -bitSign x.1 := by cases x.1 <;> decide
  by_cases h : x.2.erase i = ∅
  · simp [mate,h,hb]
  · simp [mate,h,toggle_sign]

theorem mate_ne (i : Fin d) (x : Bool × Cell d) :
    mate i x ≠ x := by
  rcases x with ⟨a,I⟩
  by_cases h : I.erase i = ∅
  · simp [mate,h]
  · simp [mate,h,toggle_ne]

theorem mate_survives (i : Fin d) (x : Bool × Cell d)
    (hx : x.2.Nonempty) : (mate i x).2.Nonempty := by
  by_cases h : x.2.erase i = ∅
  · simpa [mate,h] using hx
  · have ht : (toggle i x.2).Nonempty := by
      obtain ⟨k,hk⟩ := Finset.nonempty_iff_ne_empty.mpr h
      rw [← toggle_erase i x.2] at hk
      exact ⟨k, (Finset.mem_erase.mp hk).2⟩
    simpa [mate,h] using ht

/-- No triple coincidence after singleton neighbors are re-paired. -/
theorem remaining_fiber (i : Fin d) (x y : Bool × Cell d)
    (hx : x.2.Nonempty) (hy : y.2.Nonempty) :
    remainingKey i x = remainingKey i y ↔ y = x ∨ y = mate i x := by
  rcases x with ⟨a,I⟩
  rcases y with ⟨b,J⟩
  change I.Nonempty at hx
  change J.Nonempty at hy
  by_cases h : I.erase i = ∅
  · have hi : I = {i} := ((Finset.erase_eq_empty_iff I i).mp h).resolve_left hx.ne_empty
    constructor
    · intro he
      have h' : J.erase i = ∅ :=
        (show J.erase i = I.erase i from congrArg Prod.fst he.symm).trans h
      have hj := ((Finset.erase_eq_empty_iff J i).mp h').resolve_left hy.ne_empty
      subst I
      subst J
      cases a <;> cases b <;> simp [mate]
    · rintro (he|he)
      · rw [he]
      · rw [he]
        simp [remainingKey,mate,h]
  · constructor
    · intro he
      have he1 : I.erase i = J.erase i := congrArg Prod.fst he
      have h' : J.erase i ≠ ∅ := by rwa [← he1]
      have he2 : a = b := by
        simpa [remainingKey,h,h'] using congrArg Prod.snd he
      subst b
      rcases (erase_fiber i I J).mp he1 with rfl|rfl
      · exact Or.inl rfl
      · right
        simp [mate,h]
    · rintro (he|he)
      · rw [he]
      · rw [he]
        simp [remainingKey,mate,h,toggle_erase]

end PacketRouting

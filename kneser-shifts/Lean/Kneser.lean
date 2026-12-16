import ShiftThreshold
import CrownIdentity
import FanParity
import OddCrown

/-!
# The exact Kneser-to-symmetric-shift threshold

For each k ≥ 1, KG(n,k) maps to a finite symmetric shift graph
if and only if n ≤ 2k+1.  No extra parity, coloring or classification
input is assumed: we combine both counts of the same sum below.
-/

open Finset

namespace KneserShift
variable {α : Type*} [LinearOrder α]

theorem no_labels {V : Finset α} {r : ℕ} {x h : Finset α → ℕ}
    (hr : 1 ≤ r) (hu : V.card = 2*r+4) (hn : ∀ A ∈ V.powersetCard (r+1), x A ≠ h A)
    (he : Edges V r x h) : False := by
  have hz := even (fun hc hp hq hx hy ht hq' hE => Crown.identity hc hp hq hx hy ht hq' hE) hu hn he
  have ho := OddCrown.odd hr hu hn he (fun _ hl => Fan.fan hl)
  exact zero_ne_one (hz.symm.trans ho)

theorem no_shift {U : Finset α} {k : ℕ}
    (hk : 1 ≤ k) (hu : 2*k+2 ≤ U.card) (m : ℕ) : ¬ Maps U k m :=
  large_no_map no_labels hk hu

theorem threshold {U : Finset α} {k : ℕ} (hk : 1 ≤ k) :
    (∃ m, Maps U k m) ↔ U.card ≤ 2*k+1 := by
  constructor
  · rintro ⟨m,h⟩
    exact le_of_not_gt fun h' => no_shift hk h' m h
  · exact fun hu => ⟨3, small_map hk hu⟩

/-- In the standard ground set, no shift alphabet works at n = 2k+2. -/
theorem kg_no_shift (k m : ℕ) (hk : 1 ≤ k) :
    ¬ Maps (Finset.univ : Finset (Fin (2*k+2))) k m := no_shift hk (by simp) m

/-- The sharp threshold, including the elementary k = 1 case. -/
theorem kg_iff (n k : ℕ) (hk : 1 ≤ k) :
    (∃ m, Maps (Finset.univ : Finset (Fin n)) k m) ↔ n ≤ 2*k+1 := by
  simpa using threshold (U := (Finset.univ : Finset (Fin n))) hk

#print axioms no_labels
#print axioms no_shift
#print axioms threshold
#print axioms kg_no_shift
#print axioms kg_iff

end KneserShift



import LocalThreshold
import MasterComplete

/-!
# Schrijver graphs: both exact criteria, including odd girth three

For h = ceil(k/d) and g = 2h+1, all integer totals occur on shortest
odd cycles in precisely the affirmative orientation cases. Otherwise
the attainable totals are exactly the multiples of g. The sum uses
ordered triples on every cyclic reading of every shortest odd cycle.
-/

namespace Shortest
open Tel.Local Tel.Master
variable {n k d h : ℕ}

/-- The orientation threshold, including the triangular regime. -/
theorem schrijver_all (hn : n=2*k+d) (hd : 1 ≤ d) (hh : 1 ≤ h)
    (h₁ : k ≤ h*d) (h₂ : h*d < k+d) :
    SGGood n k ↔ h=1 ∨ h*d-k ≤ 1 := by
  by_cases ht : h=1
  · subst h
    exact iff_of_true (triangles hn hd (by omega) (by omega)) (Or.inl rfl)
  have hl := Nat.mul_le_mul_right d (show 2 ≤ h by omega)
  rw [schrijver_iff hn hd (by omega),← arithmetic h₁ h₂]
  omega

/-- A common total on every shortest odd cycle, in both directions.
The local function may be arbitrary on triples not occurring on a cycle. -/
def CommonTotal (n k : ℕ) (q : ℤ) : Prop :=
  ∃ w : Weight n k, ∀ m f, MinimumOdd (sg n k) m f → total w m f = q

theorem total_iff_rule {g : ℕ} (hg : ∃ f, MinimumOdd (sg n k) g f) (q : ℤ) :
    CommonTotal n k q ↔ Rule n k g q := by
  obtain ⟨p,hp⟩ := hg
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w,fun f hf => hw g f ⟨hp.1,hf,hp.2.2⟩⟩
  · rintro ⟨w,hw⟩
    refine ⟨w,?_⟩
    intro m f hf
    have e : m=g := le_antisymm (hf.2.2 _ hp.1 p hp.2.1) (hp.2.2 _ hf.1 f hf.2.1)
    subst m
    exact hw f hf.2.1

/-- Exact subgroup of values for an arbitrary ordered local rule. -/
theorem schrijver_totals (hn : n=2*k+d) (hd : 1 ≤ d) (hh : 1 ≤ h)
    (h₁ : k ≤ h*d) (h₂ : h*d < k+d) (q : ℤ) :
    CommonTotal n k q ↔ h=1 ∨ h*d-k ≤ 1 ∨ ((2*h+1:ℕ):ℤ) ∣ q := by
  obtain ⟨p,hp,_⟩ := sg_odd_girth hn hh hd h₁ h₂
  rw [total_iff_rule (g:=gir h) ⟨p,hp⟩ q,criterion hn hd hh h₁ h₂ (fun H => cancel (by omega)),
    ← or_assoc (a:=d ∣ k),← arithmetic h₁ h₂,Nat.sub_le_iff_le_add']
  rfl

#print axioms schrijver_all
#print axioms schrijver_totals
end Shortest


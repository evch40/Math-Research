import BFFold

/-! An unordered-pair grid of cuts on a line of g coordinates. Paths
with one endpoint varying inside a block can be traversed backwards
to fill the missing diagonal. -/
namespace BFN.Sweep
open Finset
variable {g ℓ r : ℕ}

structure Cuts (g ℓ r : ℕ) where
  p : ℕ → ℕ
  w : ℕ → ℕ
  start : p 0 = 0
  stop : p r = g
  step : ∀ i < r, p (i+1) = p i + w i
  pos : ∀ i < r, 1 ≤ w i
  cap : ∀ i < r, w i ≤ ℓ
  bound : ∀ i ≤ r, p i ≤ g
  odd : g%2=1
  many : 2 ≤ r

namespace Cuts
variable (C : Cuts g ℓ r)

def node (i j : ℕ) := pair g (C.p i) (C.p j)
def insides (i j : ℕ) := (range (C.w i - 1)).image
  fun t => pair g (C.p i + (t+1)) (C.p j)
def corners := (range r).biUnion fun i => (range i).image fun j => C.node i j
def sides := (range r).biUnion fun i => ((range r).erase i).biUnion fun j => C.insides i j
def vertices := insert (base g) (C.corners ∪ C.sides)

theorem corner_aux {i j : ℕ} (hi : i<r) (h : j < i) : C.node i j ∈ C.vertices :=
  mem_insert_of_mem (mem_union_left _ (mem_biUnion.mpr
    ⟨i,mem_range.mpr hi,mem_image.mpr ⟨j,mem_range.mpr h,rfl⟩⟩))

theorem swap (i j : ℕ) : C.node i j = C.node j i := pair_sym _ _
theorem diag (i : ℕ) : C.node i i = base g := pair_self _
theorem wrap (i : ℕ) : C.node i r = C.node i 0 := by
  rw [node,node,C.stop,C.start,pair_wrap _ C.odd]

theorem corner_small {i j : ℕ} (hi : i<r) (hj : j<r) : C.node i j ∈ C.vertices := by
  rcases lt_trichotomy i j with h|h|h
  · rw [C.swap]; exact C.corner_aux hj h
  · rw [h,C.diag]; exact mem_insert_self _ _
  · exact C.corner_aux hi h

theorem corner {i j : ℕ} (hi : i≤r) (hj : j≤r) : C.node i j ∈ C.vertices := by
  have hh := C.many
  rcases hi.eq_or_lt with rfl|h
  · rw [C.swap,C.wrap]
    rcases hj.eq_or_lt with rfl|h'
    · rw [C.swap,C.wrap]; exact C.corner_small (by omega) (by omega)
    · exact C.corner_small h' (by omega)
  rcases hj.eq_or_lt with rfl|h'
  · rw [C.wrap]; exact C.corner_small h (by omega)
  · exact C.corner_small h h'

theorem along {i j t : ℕ} (hi : i<r) (hj : j<r) (hne : j≠i) (ht : t≤C.w i) :
    pair g (C.p i + t) (C.p j) ∈ C.vertices := by
  by_cases ht₀ : t=0
  · subst t
    exact C.corner hi.le hj.le
  rcases ht.eq_or_lt with rfl|h
  · rw [← C.step _ hi]; exact C.corner hi hj.le
  · exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr
      ⟨i,mem_range.mpr hi,mem_biUnion.mpr
        ⟨j,mem_erase.mpr ⟨hne,mem_range.mpr hj⟩,mem_image.mpr
          ⟨t-1,mem_range.mpr (by omega),by rw [show t-1+1=t by omega]⟩⟩⟩))

theorem sweep {m i j : ℕ} (hi : i<r) (hj : j<r) (hne : j≠i)
    (f : BitVec g → ZMod m)
    (hf : ∀ x ∈ C.vertices, ∀ y ∈ C.vertices, Adj x y → Subdivision.Turn m (f x) (f y)) :
    Walk (Subdivision.Turn m) (C.w i) (f (C.node i j)) (f (C.node (i+1) j)) := by
  have h : ∀ t ≤ C.w i, Walk (Subdivision.Turn m) t (f (C.node i j))
      (f (pair g (C.p i + t) (C.p j))) := by
    intro t ht
    induction t with
    | zero => exact .nil _
    | succ t ih =>
      rw [← Nat.add_assoc]
      have cap := C.bound _ hi
      rw [C.step _ hi] at cap
      refine (ih (by omega)).snoc (hf _ (C.along hi hj hne (by omega)) _ ?_ (pair_step _ _ (by omega)))
      rw [Nat.add_assoc]
      exact C.along hi hj hne ht
  simpa only [← C.step _ hi,node] using h (C.w i) le_rfl

theorem whole {m i j : ℕ} (hi : i<r) (hj : j≤r)
    (f : BitVec g → ZMod m)
    (hf : ∀ x ∈ C.vertices, ∀ y ∈ C.vertices, Adj x y → Subdivision.Turn m (f x) (f y)) :
    Walk (Subdivision.Turn m) (C.w i) (f (C.node i j)) (f (C.node (i+1) j)) := by
  have many := C.many
  have aux : ∀ l < r, Walk (Subdivision.Turn m) (C.w i)
      (f (C.node i l)) (f (C.node (i+1) l)) := by
    intro l hl
    by_cases h : l=i
    · subst l
      have p : Walk (Subdivision.Turn m) (C.w i)
          (f (C.node i (i+1))) (f (C.node (i+1) (i+1))) := by
        rcases (show i+1≤r from hi).eq_or_lt with e|e
        · have w := C.sweep (j:=0) hi (by omega) (by omega) f hf
          have a : C.node i (i+1) = C.node i 0 := by rw [e,C.wrap]
          have b : C.node (i+1) (i+1) = C.node (i+1) 0 := by rw [e,C.wrap]
          rwa [a,b]
        · exact C.sweep hi e (by omega) f hf
      rw [C.diag] at p ⊢
      rw [C.swap (i+1) i]
      exact p.reverse fun _ _ e => Or.symm e
    · exact C.sweep hi hl h f hf
  rcases hj.eq_or_lt with rfl|hj
  · rw [C.wrap i,C.wrap (i+1)]; exact aux 0 (by omega)
  · exact aux j hj

end Cuts
end BFN.Sweep

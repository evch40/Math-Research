import Contract
import SharpProfiles
import Lower
import Mathlib.Data.Nat.Find
import Mathlib.Order.Bounds.Defs

/-!
# Closing the four-colour calculation

A colour with odd girth at least nine in a hypothetical bad colouring
has at most 33 edges. This is too few for the four colours to cover the
136 unordered pairs. We convert short closed odd walks to simple cycles,
and express the extremal answer as the least possible universal length.
-/

namespace FourColours
open scoped Classical
set_option maxHeartbeats 800000

private theorem at_most {A B C D : Graph} (hg : StructureInput)
    (hA : large A) (hB : large B) (hC : large C) (hD : large D)
    (h : covers A B C D) : volume A ≤ 66 := by
  rcases hg A hA with ⟨X,hx⟩ | h'
  · have ha := bound_small (D:=A) hg hB hC hD (by
      intro x y ne
      rcases h x y ne with r|r|r|r
      · exact (Or.inr (Or.inr (Or.inr r)))
      · exact (Or.inl r)
      · exact (Or.inr (Or.inl r))
      · exact (Or.inr (Or.inr (Or.inl r))))
    exact sharp ha hx (switch2 hg h ha hB hC hD hx)
  · exact h'.1

private theorem no_cover {A B C D : Graph} (hg : StructureInput)
    (hA : large A) (hB : large B) (hC : large C) (hD : large D)
    (h : covers A B C D) : False := by
  have a := at_most hg hA hB hC hD h
  have b := at_most hg hB hA hC hD (by
    intro x y ne
    rcases h x y ne with r|r|r|r
    · exact (Or.inr (Or.inl r))
    · exact (Or.inl r)
    · exact (Or.inr (Or.inr (Or.inl r)))
    · exact (Or.inr (Or.inr (Or.inr r))))
  have c := at_most hg hC hB hA hD (by
    intro x y ne
    rcases h x y ne with r|r|r|r
    · exact (Or.inr (Or.inr (Or.inl r)))
    · exact (Or.inr (Or.inl r))
    · exact (Or.inl r)
    · exact (Or.inr (Or.inr (Or.inr r))))
  have d := at_most hg hD hB hC hA (by
    intro x y ne
    rcases h x y ne with r|r|r|r
    · exact (Or.inr (Or.inr (Or.inr r)))
    · exact (Or.inr (Or.inl r))
    · exact (Or.inr (Or.inr (Or.inl r)))
    · exact (Or.inl r))
  exact (show ∀ x y z w : ℕ, x ≤ 66 → y ≤ 66 → z ≤ 66 → w ≤ 66 →
    272 ≤ x+y+z+w → False by intro x y z w i j k l m; omega) _ _ _ _ a b c d (mass h)

theorem force_walk (hg : StructureInput) (c : Colouring) (hu : undirected c) :
    ∃ i : Fin 4, ∃ n ∈ ([3,5,7] : List ℕ), closedWalk (colour c i) n := by
  by_contra! h
  have hl (i : Fin 4) : large (colour c i) := by
    refine ⟨fun v w hw => ⟨Ne.symm hw.1, (hu w v).trans hw.2⟩,
      fun v hv => hv.1 rfl, ?_⟩
    exact h i
  apply no_cover hg (hl 0) (hl 1) (hl 2) (hl 3)
  intro v w ne
  have hv := (show ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 by decide +kernel) (c v w)
  unfold colour
  tauto

/-- An ordinary simple cycle. Vertices before the terminal repetition
are all distinct, and every consecutive pair is an edge of E. -/
def cycle (E : Graph) (n : ℕ) : Prop :=
  3 ≤ n ∧ ∃ f : ℕ → V, f 0 = f n ∧ (∀ i < n, E (f i) (f (i+1))) ∧
    ∀ i j : ℕ, i < j → j < n → f i ≠ f j

/-- Every edge-colouring of the complete graph on 17 vertices with
four colours has a monochromatic odd cycle of length at most m. -/
def Bound (m : ℕ) : Prop :=
  ∀ c : Colouring, undirected c → ∃ i : Fin 4, ∃ n : ℕ,
    n ≤ m ∧ n % 2 = 1 ∧ cycle (colour c i) n

private theorem shorten {E : Graph} (hl : ∀ v, ¬ E v v) {m : ℕ}
    (h : closedWalk E m) (ho : m % 2 = 1) :
    ∃ n : ℕ, n ≤ m ∧ n % 2 = 1 ∧ cycle E n := by
  let p (j : ℕ) := j % 2 = 1 ∧ closedWalk E j
  have ex : ∃ j, p j := ⟨m,ho,h⟩
  let n := Nat.find ex
  obtain ⟨hn,f,hf,hw⟩ := Nat.find_spec ex
  change n % 2 = 1 at hn
  change f 0 = f n at hf
  change ∀ i < n, E (f i) (f (i+1)) at hw
  have small (j : ℕ) (hj : j < n) (oj : j % 2 = 1) : ¬ closedWalk E j :=
    fun he => Nat.find_min ex hj ⟨oj,he⟩
  refine ⟨n,Nat.find_min' ex ⟨ho,h⟩,hn,?_,f,hf,hw,?_⟩
  · by_contra! h'
    have h1 : n = 1 := by omega
    rw [h1] at hf
    have h0 := hw 0 (by omega)
    change E (f 0) (f 1) at h0
    rw [hf] at h0
    exact hl _ h0
  · intro i j hi hj hif
    by_cases hodd : (j-i)%2 = 1
    · apply small (j-i) (by omega) hodd
      refine ⟨fun l => f (i+l),?_,?_⟩
      · simpa [Nat.add_sub_of_le hi.le] using hif
      · intro l hL
        exact hw (i+l) (by omega)
    · apply small (n-(j-i)) (by omega) (by omega)
      refine ⟨fun l => if l < i then f l else f (l+(j-i)),?_,?_⟩
      · dsimp only
        rw [ite_eq_right (show ¬ n-(j-i)<i by omega),Nat.sub_add_cancel (show j-i≤n by omega)]
        split
        · exact hf
        · rw [show 0+(j-i) = j by omega,← hif,show i=0 by omega]
          exact hf
      · intro l hL
        dsimp only
        by_cases lt : l < i
        · rw [ite_eq_left lt]
          split
          · exact hw l (by omega)
          · rw [show l+1+(j-i)=j by omega,←hif,show i=l+1 by omega]
            exact hw l (by omega)
        · rw [ite_eq_right lt,ite_eq_right (show ¬ l+1<i by omega),show l+1+(j-i)=l+(j-i)+1 by omega]
          exact hw _ (by omega)

theorem least_of_structure (hg : StructureInput) : IsLeast {m : ℕ | Bound m} 7 := by
  constructor
  · intro c hc
    obtain ⟨i,m,hm,walk⟩ := force_walk hg c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    obtain ⟨n,h₁,h₂,h₃⟩ := shorten (E:=colour c i) (fun _ h => h.1 rfl) walk (by omega)
    exact ⟨i,n,by omega,h₂,h₃⟩
  · intro m h
    obtain ⟨c,hu,s⟩ := lower
    obtain ⟨i,n,le,oddn,lo,f,e,a,_⟩ := h c hu
    by_contra! ne
    apply s i n _ ⟨f,e,a⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega

#print axioms least_of_structure
end FourColours

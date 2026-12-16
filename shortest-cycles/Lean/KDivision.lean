import KGlobal
import KPositive
import KAmb
import Cap
import Boundary

/-! A divisibility criterion for simultaneous alternation of all shortest
odd cycles of Kneser graphs in the triangle-free, nonbipartite range. -/

open Finset Targets
namespace Shortest

variable {α : Type*} [LinearOrder α] {U : Finset α} {k d t e r : ℕ}
  {R : Vertex U k → Vertex U k → Prop}

private theorem strict_slack (hu : U.card = 2*k+d)
    (ht : 1 ≤ t) (he : 1 ≤ e) (hed : e < d) (hk : k+e = (t+1)*d)
    (o : Orientation (kg U k) R) (hn : ∀ p, ¬ Bad (kg U k) R (t+1) p p) : False := by
  apply no_exceptions hu ht he hed hk o hn
  intro W
  let V := U \ W.val
  have hV : V = U \ W.val := rfl
  have vc : V.card = k+d := by
    obtain ⟨ws,wc⟩ := mem_powersetCard.mp W.property
    rw [hV,card_sdiff_of_subset ws,hu,wc]
    omega
  by_cases many : 2 ≤ t
  · have lower : 3*d ≤ (t+1)*d := Nat.mul_le_mul_right d (by omega)
    exact Caps.large (by omega) he hed (by omega : 3*d+1 ≤ V.card)
      (amb_large hu hV o hn many hed hk)
  have eq : t = 1 := by omega
  subst t
  change k+e = 2*d at hk
  have size : 3*d ≤ V.card + e := by omega
  by_cases high : 2 ≤ e
  · have h := amb_small hu hV o hn high hed hk
    exact Caps.small (by omega) he hed size h (Caps.linked_of_overlap high h)
  · refine Caps.small (by omega) he hed size ?_
      (boundary_linked o hn hu (by omega) (by omega) hV)
    intros
    omega

/-- The least integer r with k ≤ rd determines the odd girth. -/
private theorem odd_min (hu : U.card = 2*k+d) (hr : 1 ≤ r)
    (lo : (r-1)*d < k) (f : ℕ → Vertex U k) (h : Closed (kg U k) (2*r+1) f) :
    MinimumOdd (kg U k) (2*r+1) f := by
  refine ⟨by omega,h,?_⟩
  intro m hm g hg
  let a := m / 2
  have eq : m = 2*a+1 := by unfold a; omega
  rw [eq] at hg
  have b := odd_bound (t := a) hu g hg.1 hg.2
  by_contra! short
  have le : a*d ≤ (r-1)*d := Nat.mul_le_mul_right d (by omega)
  omega

private theorem odd_witness (hu : U.card = 2*k+d) (hr : 1 ≤ r)
    (lo : (r-1)*d < k) (hi : k ≤ r*d) :
    ∃ f, MinimumOdd (kg U k) (2*r+1) f := by
  obtain ⟨A,as,ac⟩ := exists_subset_card_eq (show k ≤ U.card by omega)
  let X : Vertex U k := ⟨A,mem_powersetCard.mpr ⟨as,ac⟩⟩
  obtain ⟨f,h0,hg,steps⟩ := close_odd (t:=r) hu X X
    (show (A ∩ A).card ≤ r*d by simpa [ac] using hi)
  exact ⟨f,odd_min hu hr lo f ⟨steps,hg.trans h0.symm⟩⟩

/-- The minimum over all closed odd walks is achieved, and each minimizer
is a simple cycle. The length is 2*ceil(k/d)+1. -/
theorem kg_odd_girth (hu : U.card = 2*k+d) (hd : 1 ≤ d) (hk : d < k) :
    ∃ f, MinimumOdd (kg U k) (2*((k-1)/d+1)+1) f ∧
      ∀ i < 2*((k-1)/d+1)+1, ∀ j < 2*((k-1)/d+1)+1, f i = f j → i = j := by
  have s := Nat.mod_add_div (k-1) d
  rw [Nat.mul_comm] at s
  have a := Nat.mod_lt (k-1) hd
  obtain ⟨f,h⟩ := odd_witness (r:=(k-1)/d+1) hu (Nat.succ_pos _) (by simp only [Nat.add_sub_cancel]; omega)
    (by rw [Nat.succ_mul]; omega)
  exact ⟨f,h,h.injective⟩

/-- A single orientation alternates on every shortest odd cycle iff d divides k.
MinimumOdd quantifies over all closed odd walks; its injectivity theorem
and kg_odd_girth identify the same objects as the shortest simple odd cycles. -/
theorem kg_divisibility (hu : U.card = 2*k+d) (hd : 1 ≤ d) (hk : d < k) :
    (∃ R, Orientation (kg U k) R ∧
      ∀ n f, MinimumOdd (kg U k) n f → Alternates R n f) ↔ d ∣ k := by
  constructor
  · rintro ⟨S,o,h⟩
    by_contra not_dvd
    let a := k / d
    let b := d - k % d
    have eq : k % d + a*d = k := by
      simpa only [a,Nat.mul_comm d] using Nat.mod_add_div k d
    have nz : k % d ≠ 0 := fun z => not_dvd (Nat.dvd_of_mod_eq_zero z)
    have rem := Nat.mod_lt k hd
    have ha : 1 ≤ a := Nat.div_pos hk.le hd
    have hb : 1 ≤ b := by dsimp [b]; omega
    have bd : b < d := by dsimp [b]; omega
    have fit : k+b = (a+1)*d := by dsimp [b]; rw [Nat.succ_mul]; omega
    apply strict_slack hu ha hb bd fit o
    apply (no_bad_iff o (Nat.succ_pos _)).mpr
    intro f cl step
    exact h _ f (odd_min hu (Nat.succ_pos _) (by rw [Nat.succ_sub_one]; omega) f ⟨step,cl⟩)
  · rintro ⟨a,e⟩
    rw [Nat.mul_comm] at e
    have ha : 1 ≤ a := by
      by_contra! z
      rw [show a = 0 by omega,Nat.zero_mul] at e
      omega
    have lo : (a-1)*d < k := by
      rw [Nat.sub_mul,one_mul]
      omega
    obtain ⟨S,o,hn⟩ := kg_positive hu hd ha e
    obtain ⟨g,m⟩ := odd_witness hu ha lo e.le
    refine ⟨S,o,?_⟩
    intro n f min
    have h₁ := m.2.2 n min.1 f min.2.1
    have h₂ := min.2.2 _ m.1 g m.2.1
    have len : n = 2*a+1 := by omega
    subst n
    exact (no_bad_iff o ha).mp hn f min.2.1.2 min.2.1.1

#print axioms kg_odd_girth
#print axioms kg_divisibility
end Shortest

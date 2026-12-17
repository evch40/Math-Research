import TelBridge
import Mathlib.Tactic.Ring

/-!
# Integer local rules on shortest odd cycles

A local rule assigns an arbitrary integer to each ordered triple. Only
triples on the given walks are tested. Quantifying over every cyclic
reading includes both directions, with no symmetry imposed on the rule.
-/

namespace Shortest.Tel.Local
open Finset
open scoped Classical

variable {n k d g : ℕ} {q : ℤ}

abbrev Weight (n k : ℕ) := SVertex n k → SVertex n k → SVertex n k → ℤ

def total (w : Weight n k) (g : ℕ) (f : ℕ → SVertex n k) : ℤ :=
  ∑ i ∈ range g, w (f i) (f ((i+1)%g)) (f ((i+2)%g))

def Rule (n k g : ℕ) (q : ℤ) : Prop :=
  ∃ w : Weight n k, ∀ f, Closed (sg n k) g f → total w g f = q

theorem multiple (a : ℤ) : Rule n k g (g*a) := by
  refine ⟨fun _ _ _ => a,?_⟩
  intro f _
  simp [total]

theorem of_good (good : SGGood n k) (short : ∃ f, MinimumOdd (sg n k) g f)
    (q : ℤ) : Rule n k g q := by
  obtain ⟨R,_,hR⟩ := good
  obtain ⟨_,ho,_,hm⟩ := short
  refine ⟨fun a b c => if R a b ↔ R b c then q else 0,?_⟩
  intro f hf
  obtain ⟨a,⟨ha,he⟩,hu⟩ := hR g f ⟨ho,hf,hm⟩
  rw [total,sum_eq_single a]
  · rw [ite_eq_left he]
  · exact fun i hi hn => ite_eq_right (fun e => hn (hu i ⟨mem_range.mp hi,e⟩))
  · exact fun hn => (hn (mem_range.mpr ha)).elim

theorem pull {l : ℕ} (hd : 1 ≤ d) (hk : k ≤ l)
    (hq : Rule (2*k+d) k g q) : Rule (2*l+d) l g q := by
  obtain ⟨p,_,hp⟩ := sg_shrink hd hk
  obtain ⟨w,hw⟩ := hq
  refine ⟨fun a b c => w (p a) (p b) (p c),?_⟩
  intro f hf
  exact hw (p ∘ f) ⟨fun i hi => hp _ _ (hf.1 i hi),congrArg p hf.2⟩

private theorem first {j : ℕ} (hj : j < g) : (g+1 - ((j+1)%g))%g = (g-j)%g := by
  by_cases h : j+1=g
  · rw [h,Nat.mod_self,Nat.sub_zero,Nat.add_mod_left,show g-j=1 by omega]
  · rw [Nat.mod_eq_of_lt (show j+1 < g by omega),show g+1-(j+1)=g-j by omega]

private theorem second {j : ℕ} (hg : 1 < g) (hj : j < g) :
    (g+1 - ((j+2)%g))%g = g-1-j := by
  by_cases h : j+1=g
  · rw [show j+2=g+1 by omega,Nat.add_mod_left,Nat.mod_eq_of_lt hg,
      show g+1-1=g by omega,Nat.mod_self]
    omega
  by_cases h' : j+2=g
  · rw [h',Nat.mod_self,Nat.sub_zero,Nat.add_mod_left,Nat.mod_eq_of_lt hg]
    omega
  · rw [Nat.mod_eq_of_lt (show j+2 < g by omega),Nat.mod_eq_of_lt (by omega)]
    omega

private theorem step {f : ℕ → SVertex n k} (hf : Closed (sg n k) g f)
    (hg : 0 < g) (i : ℕ) : sg n k (f (i%g)) (f ((i+1)%g)) := by
  have hi := Nat.mod_lt i hg
  have h := hf.1 (i%g) hi
  rw [← Nat.mod_add_mod]
  by_cases e : i%g+1 = g
  · rw [e,hf.2] at h; rwa [e,Nat.mod_self]
  · rwa [Nat.mod_eq_of_lt (show i%g+1 < g by omega)]

private theorem reversed {w : Weight n k}
    (hw : ∀ f, Closed (sg n k) g f → total w g f = q)
    (hg : 1 < g) {f : ℕ → SVertex n k} (hf : Closed (sg n k) g f) :
    (∑ i ∈ range g, w (f ((i+2)%g)) (f ((i+1)%g)) (f i)) = q := by
  let z := fun j => f ((g+1-(j%g))%g)
  have closed : Closed (sg n k) g z := by
    constructor
    · intro j hj
      simp only [z,first hj,Nat.mod_eq_of_lt hj,show g+1-j=g-j+1 by omega]
      exact Disjoint.symm (step hf (by omega) (g-j))
    · simp [z]
  rw [← hw z closed,total]
  symm
  refine sum_bij' (fun i _ => g-1-i) (fun i _ => g-1-i) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [mem_range]; omega
  · intro i hi; rw [mem_range]; omega
  · intro i hi; rw [mem_range] at hi; omega
  · intro i hi; rw [mem_range] at hi; omega
  intro j hj
  rw [mem_range] at hj
  simp only [z,Nat.mod_mod,Nat.mod_eq_of_lt hj,first hj,second hg hj,
    show g-1-j+2=g+1-j by omega,show g-1-j+1=g-j by omega]

private noncomputable def recover (A : SVertex n k) (s : List Bool) : SVertex n k :=
  if e : ∃ B : SVertex n k, B.val.val = supp s then e.choose else A

private theorem recover_eq {A B : SVertex n k} {s : List Bool}
    (hB : B.val.val = supp s) : recover A s = B := by
  have h : ∃ Y : SVertex n k, Y.val.val = supp s := ⟨B,hB⟩
  rw [recover,dite_eq_left h]
  exact Subtype.ext (Subtype.ext (h.choose_spec.trans hB.symm))

private noncomputable def both (w : Weight n k) (A : SVertex n k) (g : ℕ)
    (a : Wedge) : ZMod g :=
  let x := recover A (a.map fun b => b.1)
  let y := recover A (a.map fun b => b.2.1)
  let z := recover A (a.map fun b => b.2.2)
  ((w x y z + w z y x : ℤ) : ZMod g)

private theorem both_swap (w : Weight n k) (A : SVertex n k) (g : ℕ)
    (a : Wedge) : both w A g (a.map swap) = both w A g a := by
  simp only [both,List.map_map,Function.comp_def,swap]
  rw [add_comm]

private theorem cast_sum (f : ℕ → ℤ) (m : ℕ) :
    (∑ i ∈ range m, (f i : ZMod g)) = ((∑ i ∈ range m, f i : ℤ) : ZMod g) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,sum_range_succ,Int.cast_add,ih]

private theorem on_word {w : Weight n k}
    (hw : ∀ f, Closed (sg n k) g f → total w g f = q)
    (hg : 1 < g) (A : SVertex n k) {W : Word} (hW : Valid g n k W) :
    score (both w A g) W = 2*(q : ZMod g) := by
  obtain ⟨f,hf,ha⟩ := rows hW (by omega)
  let z := fun i => both w A g (proj g (i%g) W)
  have hs : score (both w A g) W = ∑ i ∈ range g, z i := by
    refine sum_congr rfl ?_
    intro i hi
    dsimp [z]
    rw [Nat.mod_eq_of_lt (mem_range.mp hi)]
  rw [hs,← shift z g (by simp [z])]
  let u := fun i => w (f i) (f ((i+1)%g)) (f ((i+2)%g))
  let v := fun i => w (f ((i+2)%g)) (f ((i+1)%g)) (f i)
  have e : (∑ i ∈ range g, z (i+1)) =
      ∑ i ∈ range g, ((u i + v i : ℤ) : ZMod g) := by
    apply sum_congr rfl
    intro i hi
    have lt := mem_range.mp hi
    have hl := ha i
    rw [Nat.mod_eq_of_lt lt] at hl
    have hc := ha ((i+1)%g)
    rw [Nat.mod_mod] at hc
    have hr := ha ((i+2)%g)
    rw [Nat.mod_mod] at hr
    unfold bits at hl hc hr
    simp only [z,both,proj,List.map_map,Function.comp_def,prev lt,Nat.mod_add_mod,
      recover_eq hl,recover_eq hc,recover_eq hr,u,v]
  have a : ∑ i ∈ range g, u i = q := hw _ hf
  have b : ∑ i ∈ range g, v i = q := reversed hw hg hf
  rw [e,cast_sum,sum_add_distrib,a,b,Int.cast_add,two_mul]

private theorem avg {D : Wedge → ZMod g} (h : ∀ W, Valid g n k W → score D W = 2*(q:ZMod g))
    {W : Word} (hw : Valid g n k W) :
    score (orbit D) W = (n : ZMod g)*(2*(q:ZMod g)) := by
  unfold score orbit
  simp only [proj,List.length_map,hw.len]
  rw [sum_comm]
  calc
    _ = ∑ _i ∈ range n, (2*(q:ZMod g)) := by
      refine sum_congr rfl ?_
      intro i _
      have r := h _ (vrot hw i)
      simpa only [score,proj,List.map_rotate] using r
    _ = _ := by simp [nsmul_eq_mul]

theorem bridge_rule (rule : Rule n k g q) (hg : 1 < g) (A : SVertex n k) :
    ∃ D : Wedge → ZMod g, Inv D ∧ ∀ W, Valid g n k W →
      score D W = 4 * (n : ZMod g) * q := by
  obtain ⟨w,hw⟩ := rule
  let F := both w A g
  have hF : ∀ W, Valid g n k W → score F W = 2*(q:ZMod g) := fun _ h => on_word hw hg A h
  have flip (a : Wedge) : orbit F (a.map swap) = orbit F a := by
    unfold orbit F
    simp only [List.length_map,← List.map_rotate,both_swap]
  refine ⟨fun a => orbit F a + orbit F a.reverse,⟨?_,?_,?_⟩,?_⟩
  · intro a b
    simp only [List.reverse_append]
    rw [orbit_app F a b,orbit_app F b.reverse a.reverse]
  · intro a
    simp only [List.reverse_reverse,add_comm]
  · intro a
    simp only [← List.map_reverse,flip]
  · intro W hw'
    have r := avg hF (vrev hw')
    have u := avg hF hw'
    simp only [score,proj,List.map_reverse] at r u
    simp only [score,proj,sum_add_distrib,r,u]
    ring

#print axioms bridge_rule

end Shortest.Tel.Local

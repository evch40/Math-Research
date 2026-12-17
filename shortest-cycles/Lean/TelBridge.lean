import TelBase
import Mathlib.Data.List.Rotate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Tauto

/-!
# From an alternating orientation to a dihedrally invariant local score

A valid word is a cyclic incidence matrix. Its rows give a closed walk.
The middle row of a wedge has the unique defect exactly when its two
outward arc indicators differ. Averaging that indicator over rotations
and reflections of the columns makes the score independent of the
choice of origin and direction on the ground cycle.
-/

open Finset
namespace Shortest.Tel
variable {g n k : ℕ}
open scoped Classical

private def ok (s : List Bool) : Prop :=
  (s ++ s.take 1).IsChain (fun x y => x = true → y = false)

private theorem ok_step {s : List Bool} (h : ok s) : ok (s.rotate 1) := by
  cases s with
  | nil => exact h
  | cons a s =>
    cases s with
    | nil => simpa using h
    | cons b s =>
      let p := fun x y : Bool => x = true → y = false
      change (a :: b :: (s ++ [a])).IsChain p at h
      obtain ⟨hab,ht⟩ := List.isChain_cons_cons.mp h
      rw [List.rotate_cons_succ,List.rotate_zero]
      change ((b :: s ++ [a]) ++ [b]).IsChain p
      rw [List.append_assoc]
      exact List.isChain_append_cons_cons.mpr ⟨ht,hab,.singleton _⟩

private theorem ok_rot {s : List Bool} (h : ok s) (m : ℕ) : ok (s.rotate m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [← List.rotate_rotate]
    exact ok_step ih

private theorem ok_rev {s : List Bool} (h : ok s) : ok s.reverse := by
  cases s with
  | nil => exact h
  | cons a s =>
    let p := fun x y : Bool => x = true → y = false
    change ((a :: s) ++ [a]).IsChain p at h
    have hr : ((a :: s) ++ [a]).reverse.IsChain p := by
      rw [List.isChain_reverse]
      apply List.IsChain.imp _ h
      intro x y
      dsimp [p]
      cases x <;> cases y <;> simp
    rw [List.reverse_append,List.reverse_singleton,List.reverse_cons] at hr
    have h' := ok_step (s := a :: s.reverse) hr
    simpa [List.reverse_cons,List.rotate_cons_succ] using h'

private theorem vrot {W : Word} (h : Valid g n k W) (m : ℕ) :
    Valid g n k (W.rotate m) where
  len := by rw [List.length_rotate,h.len]
  size j hj := by rw [(List.rotate_perm W m).countP_eq,h.size j hj]
  indep a ha := h.indep a (List.mem_rotate.mp ha)
  stable j hj := by
    rw [List.map_rotate]
    exact ok_rot (h.stable _ hj) m

private theorem vrev {W : Word} (h : Valid g n k W) :
    Valid g n k W.reverse where
  len := by rw [List.length_reverse,h.len]
  size j hj := by rw [W.reverse_perm.countP_eq,h.size j hj]
  indep a ha := h.indep a (List.mem_reverse.mp ha)
  stable j hj := by
    rw [List.map_reverse]
    exact ok_rev (h.stable _ hj)

private def supp (s : List Bool) : Finset ℕ :=
  (range s.length).filter (fun i => s[i]? = some true)

private theorem card_supp (s : List Bool) : #(supp s) = s.countP id := by
  unfold supp
  rw [card_filter]
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.length_cons,sum_range_succ']
    simp only [List.getElem?_cons_succ,ih,List.countP_cons]
    cases a <;> simp

private theorem stable_supp {s : List Bool} (h : ok s) : Stable s.length (supp s) := by
  constructor
  · intro i hi hi'
    obtain ⟨ht,he⟩ := mem_filter.mp hi
    obtain ⟨ht',he'⟩ := mem_filter.mp hi'
    have hlt := mem_range.mp ht
    have hlt' := mem_range.mp ht'
    have chain := List.isChain_iff_getElem.mp (List.IsChain.left_of_append h) i hlt'
    rw [List.getElem?_eq_getElem hlt] at he
    rw [List.getElem?_eq_getElem hlt'] at he'
    exact Bool.noConfusion ((Option.some.inj he').symm.trans (chain (Option.some.inj he)))
  · intro h0 hx
    have hp := mem_range.mp (mem_filter.mp h0).1
    have hz := (mem_filter.mp h0).2
    have he := (mem_filter.mp hx).2
    have ht : s.length-1 < s.length := by omega
    have hi : s.length-1+1 < (s ++ s.take 1).length := by simp; omega
    have e := List.isChain_iff_getElem.mp h (s.length-1) hi
    rw [List.getElem_append_left ht,List.getElem_append_right (by omega),
      List.getElem_take] at e
    rw [List.getElem?_eq_getElem hp] at hz
    rw [List.getElem?_eq_getElem ht] at he
    have he' := e (Option.some.inj he)
    have hi' : s.length-1+1-s.length = 0 := by omega
    simp only [hi',Option.some.inj hz] at he'
    contradiction

private def bits (W : Word) (j : ℕ) : List Bool := W.map fun a => a.testBit j

private theorem contains {W : Word} {j t : ℕ} (h : t ∈ supp (bits W j)) :
    ∃ ht : t < W.length, W[t].testBit j = true := by
  obtain ⟨ht,he⟩ := List.getElem?_eq_some_iff.mp (mem_filter.mp h).2
  exact ⟨by simpa [bits] using ht, by simpa [bits] using he⟩

private theorem rows {W : Word} (h : Valid g n k W) (hg : 0 < g) :
    ∃ f : ℕ → SVertex n k, Closed (sg n k) g f ∧
      ∀ i, (f i).val.val = supp (bits W (i % g)) := by
  have row : ∀ i : ℕ, ∃ A : SVertex n k, A.val.val = supp (bits W (i % g)) := by
    intro i
    have hi := Nat.mod_lt i hg
    have l : (bits W (i % g)).length = n := by rw [bits,List.length_map,h.len]
    have sub : supp (bits W (i % g)) ⊆ range n := by
      rw [← l]
      exact filter_subset _ _
    have size : #(supp (bits W (i % g))) = k := by
      rw [card_supp,bits,List.countP_map]
      exact h.size _ hi
    have st := stable_supp (s := bits W (i % g)) (h.stable _ hi)
    rw [l] at st
    exact ⟨⟨⟨_,mem_powersetCard.mpr ⟨sub,size⟩⟩,st⟩,rfl⟩
  choose f hf using row
  refine ⟨f,⟨?_,?_⟩,hf⟩
  · intro i hi
    change Disjoint (f i).val.val (f (i+1)).val.val
    rw [hf,hf,Nat.mod_eq_of_lt hi]
    refine disjoint_left.mpr ?_
    intro t ht ht'
    obtain ⟨hw,ha⟩ := contains ht
    obtain ⟨_,hb⟩ := contains ht'
    exact Bool.noConfusion (hb.symm.trans (h.indep _ (List.getElem_mem hw) i hi ha))
  · exact Subtype.ext (Subtype.ext (by rw [hf,hf,Nat.mod_self,Nat.zero_mod]))

private def edge (R : SVertex n k → SVertex n k → Prop) (x y : List Bool) : Prop :=
  ∃ A B : SVertex n k, A.val.val = supp x ∧ B.val.val = supp y ∧ R A B

private theorem edge_iff {R : SVertex n k → SVertex n k → Prop}
    {x y : List Bool} {A B : SVertex n k}
    (ha : A.val.val = supp x) (hb : B.val.val = supp y) :
    edge R x y ↔ R A B := by
  refine ⟨?_,fun h => ⟨A,B,ha,hb,h⟩⟩
  rintro ⟨a,b,hx,hy,h⟩
  rwa [← show a = A from Subtype.ext (Subtype.ext (hx.trans ha.symm)),
       ← show b = B from Subtype.ext (Subtype.ext (hy.trans hb.symm))]

private noncomputable def raw (g : ℕ) (R : SVertex n k → SVertex n k → Prop)
    (A : Wedge) : ZMod g :=
  if ¬ (edge R (A.map fun a => a.2.1) (A.map fun a => a.1) ↔
        edge R (A.map fun a => a.2.1) (A.map fun a => a.2.2)) then 1 else 0

private theorem raw_flip (g : ℕ) (R : SVertex n k → SVertex n k → Prop) (A : Wedge) :
    raw g R (A.map swap) = raw g R A := by
  simp only [raw,List.map_map,Function.comp_def,swap]
  split <;> split <;> tauto

private theorem shift {M : Type*} [AddCommGroup M] (p : ℕ → M) (d : ℕ) (h : p d = p 0) :
    (∑ i ∈ range d, p (i+1)) = ∑ i ∈ range d, p i := by
  apply add_right_cancel (b := p 0)
  rw [← sum_range_succ',sum_range_succ,h]

private theorem prev {i : ℕ} (hi : i < g) : ((i+1)%g+g-1)%g = i := by
  by_cases h : i+1 < g
  · rw [Nat.mod_eq_of_lt h,show i+1+g-1=i+g by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
  · rw [show i+1=g by omega,Nat.mod_self,zero_add,Nat.mod_eq_of_lt (by omega)]
    omega

private theorem single {W : Word} (h : Valid g n k W)
    (short : ∃ f, MinimumOdd (sg n k) g f)
    {R : SVertex n k → SVertex n k → Prop} (ori : Orientation (sg n k) R)
    (good : ∀ m f, MinimumOdd (sg n k) m f → Targets.Alternates R m f) :
    score (raw g R) W = 1 := by
  obtain ⟨_,ho,_,hm⟩ := short
  obtain ⟨f,hf,ha⟩ := rows h (by omega)
  obtain ⟨a,⟨ha',hd⟩,hu⟩ := good g f ⟨ho,hf,hm⟩
  let p := fun i => raw g R (proj g (i%g) W)
  have hdef (i : ℕ) (hi : i < g) : p (i+1) =
      if R (f i) (f ((i+1)%g)) ↔ R (f ((i+1)%g)) (f ((i+2)%g)) then 1 else 0 := by
    have hl := ha i
    rw [Nat.mod_eq_of_lt hi] at hl
    have hc := ha ((i+1)%g)
    rw [Nat.mod_mod] at hc
    have hr := ha ((i+2)%g)
    rw [Nat.mod_mod] at hr
    have x : f (i+1) = f ((i+1)%g) := Subtype.ext (Subtype.ext ((ha _).trans hc.symm))
    have hx := hf.1 i hi
    rw [x] at hx
    have hiff : ¬(R (f ((i+1)%g)) (f i) ↔ R (f ((i+1)%g)) (f ((i+2)%g))) ↔
        (R (f i) (f ((i+1)%g)) ↔ R (f ((i+1)%g)) (f ((i+2)%g))) := by
      have e := (ori.cover _ _).mp hx
      have j := ori.asymm (f i) (f ((i+1)%g))
      tauto
    simp only [p,raw,proj,List.map_map,Function.comp_def,prev hi,Nat.mod_add_mod]
    unfold bits at hl hc hr
    simp only [edge_iff hc hl,edge_iff hc hr,hiff]
  have he : score (raw g R) W = ∑ i ∈ range g, p i := by
    refine sum_congr rfl ?_
    intro i hi
    dsimp [p]
    rw [Nat.mod_eq_of_lt (mem_range.mp hi)]
  rw [he,← shift p g (by simp [p]),sum_eq_single a]
  · rw [hdef a ha',ite_eq_left hd]
  · intro i hi hx
    have lt := mem_range.mp hi
    rw [hdef i lt,ite_eq_right (fun E => hx (hu i ⟨lt,E⟩))]
  · intro hn
    exact (hn (mem_range.mpr ha')).elim

private noncomputable def orbit (D : Wedge → ZMod g) (A : Wedge) : ZMod g :=
  ∑ i ∈ range A.length, D (A.rotate i)

private theorem orbit_step (D : Wedge → ZMod g) (A : Wedge) :
    orbit D (A.rotate 1) = orbit D A := by
  unfold orbit
  simp only [List.length_rotate,List.rotate_rotate,Nat.add_comm 1]
  exact shift (fun i => D (A.rotate i)) A.length (by simp)

private theorem orbit_rot (D : Wedge → ZMod g) (A : Wedge) (i : ℕ) :
    orbit D (A.rotate i) = orbit D A := by
  induction i with
  | zero => simp
  | succ i ih => rw [← List.rotate_rotate,orbit_step,ih]

private theorem orbit_app (D : Wedge → ZMod g) (A B : Wedge) :
    orbit D (A++B) = orbit D (B++A) := by
  rw [← List.rotate_append_length_eq A B,orbit_rot]

private theorem avg {D : Wedge → ZMod g} (h : ∀ W, Valid g n k W → score D W = 1)
    {W : Word} (hw : Valid g n k W) :
    score (orbit D) W = (n : ZMod g) := by
  unfold score orbit
  simp only [proj,List.length_map,hw.len]
  rw [sum_comm]
  calc
    _ = ∑ _i ∈ range n, (1 : ZMod g) := by
      refine sum_congr rfl ?_
      intro i _
      have q := h _ (vrot hw i)
      simpa only [score,proj,List.map_rotate] using q
    _ = _ := by simp

theorem bridge (good : SGGood n k) (short : ∃ f, MinimumOdd (sg n k) g f) :
    ∃ D : Wedge → ZMod g, Inv D ∧ ∀ W, Valid g n k W → score D W = 2 * (n : ZMod g) := by
  obtain ⟨R,ori,ha⟩ := good
  let F := raw g R
  have hF : ∀ W, Valid g n k W → score F W = 1 := fun _ h => single h short ori ha
  have flip (A : Wedge) : orbit F (A.map swap) = orbit F A := by
    unfold orbit F
    simp only [List.length_map,← List.map_rotate,raw_flip]
  refine ⟨fun A => orbit F A + orbit F A.reverse,⟨?_,?_,?_⟩,?_⟩
  · intro A B
    simp only [List.reverse_append]
    rw [orbit_app F A B,orbit_app F B.reverse A.reverse]
  · intro A
    simp only [List.reverse_reverse,add_comm]
  · intro A
    simp only [← List.map_reverse,flip]
  · intro W hw
    have r := avg hF (vrev hw)
    have q := avg hF hw
    simp only [score,proj,List.map_reverse] at r q
    simp only [score,proj,sum_add_distrib,r,q,two_mul]

#print axioms bridge
end Shortest.Tel

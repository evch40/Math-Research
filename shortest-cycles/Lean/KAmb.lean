import KOmit
import KWalk
import CapBase
import TargetBase

/-!
# Ambiguity of omitted-subset signs

An edge between two suitably chosen vertices would have to face both
ways if each endpoint supported both signs in the prescribed neighborhood.
We use this first with two even walks, then with two single steps.
-/

open Finset Targets
namespace Shortest
variable {α : Type*} [LinearOrder α] {U V : Finset α} {k d t e : ℕ}
  {R : Vertex U k → Vertex U k → Prop} {W X Z : Vertex U k}

private def Both (R : Vertex U k → Vertex U k → Prop) (W : Vertex U k)
    (P : Vertex U k → Prop) : Prop :=
  ∃ A B, R A W ∧ R W B ∧ P A ∧ P B

private theorem both_of_signs (hu : U.card = 2*k+d) (hV : V = U \ W.val)
    (ho : Orientation (kg U k) R) {P : Vertex U k → Prop}
    {T S : Finset α} (hT : T ∈ V.powersetCard d) (hS : S ∈ V.powersetCard d)
    (split : c R W T ≠ c R W S)
    (reach : ∀ A : Vertex U k, A.val = V \ T ∨ A.val = V \ S → P A) :
    Both R W P := by
  obtain ⟨A,a,aw,h⟩ := omission (R:=R) hu hV hT
  obtain ⟨B,b,bw,g⟩ := omission (R:=R) hu hV hS
  have pa := reach A (.inl a)
  have pb := reach B (.inr b)
  cases i : c R W T <;> cases j : c R W S
  · exact (split (i.trans j.symm)).elim
  · exact ⟨B,A,g.mp j,((ho.cover _ _).mp aw).resolve_left
      (fun y => Bool.false_ne_true (i.symm.trans (h.mpr y))),pb,pa⟩
  · exact ⟨A,B,h.mp i,((ho.cover _ _).mp bw).resolve_left
      (fun y => Bool.false_ne_true (j.symm.trans (g.mpr y))),pa,pb⟩
  · exact (split (i.trans j.symm)).elim

private theorem even_edge (hu : U.card = 2*k+d)
    (hn : ∀ p, ¬ Bad (kg U k) R (t+1) p p)
    {a b : ℕ} (ab : a+b=t) (xz : R X Z)
    (s : Both R W (fun A => k - (X.val ∩ A.val).card ≤ a*d))
    (q : Both R W (fun A => k - (Z.val ∩ A.val).card ≤ b*d)) : False := by
  obtain ⟨_,B,_,wb,_,hB⟩ := s
  obtain ⟨A,_,aw,_,hA,_⟩ := q
  rw [inter_comm] at hB
  exact hn X ⟨Z,A,W,B,b,a,by omega,xz,close_even hu Z A hA,aw,wb,close_even hu B X hB⟩

omit [LinearOrder α] in
private theorem no_three (hn : ∀ p, ¬ Bad (kg U k) R 2 p p)
    {A B C D E : Vertex U k}
    (ab : R A B) (bc : R B C) (cd : R C D) (de : kg U k D E) (ea : kg U k E A) :
    False := by
  let g : ℕ → Vertex U k
    | 0 => D
    | 1 => E
    | _+2 => A
  refine hn A ⟨B,B,C,D,0,1,rfl,ab,⟨fun _ => B,rfl,rfl,fun _ h => by omega⟩,
    bc,cd,g,rfl,rfl,?_⟩
  intro i hi
  match i with
  | 0 => exact de
  | 1 => exact ea
  | _+2 => omega

omit [LinearOrder α] in
private theorem no_mixed_pentagon (ho : Orientation (kg U k) R)
    (hn : ∀ p, ¬ Bad (kg U k) R 2 p p) (xz : R X Z)
    (s : Both R W (kg U k X)) (q : Both R W (kg U k Z)) : False := by
  obtain ⟨A,_,aw,_,xa,_⟩ := s
  obtain ⟨_,B,_,wb,_,zb⟩ := q
  rcases (ho.cover _ _).mp xa with h|h
  · exact no_three hn h aw wb (Disjoint.symm zb) (Disjoint.symm ((ho.cover _ _).mpr (.inl xz)))
  rcases (ho.cover _ _).mp zb with z|z
  · exact no_three hn h xz z ((ho.cover _ _).mpr (.inr wb)) ((ho.cover _ _).mpr (.inr aw))
  · exact no_three hn aw wb z ((ho.cover _ _).mpr (.inr xz)) xa

/-- Complete two disjoint parts of V to adjacent vertices by padding
with disjoint parts of W. -/
private theorem frame (hV : V = U \ W.val) {P Q : Finset α}
    (hp : P ⊆ V) (hq : Q ⊆ V) (hpq : Disjoint P Q)
    (cp : P.card ≤ k) (cq : Q.card ≤ k) (sum : k ≤ P.card+Q.card) :
    ∃ X Z : Vertex U k, kg U k X Z ∧ X.val ∩ V = P ∧ Z.val ∩ V = Q := by
  obtain ⟨wp,wc⟩ := mem_powersetCard.mp W.property
  obtain ⟨D,hd,cd⟩ := exists_subset_card_eq (show k-P.card ≤ W.val.card by omega)
  obtain ⟨E,he,ce⟩ := exists_subset_card_eq (show k-Q.card ≤ (W.val \ D).card by
    rw [card_sdiff_of_subset hd]; omega)
  have hew := he.trans (show W.val \ D ⊆ W.val from sdiff_subset)
  have uv : V ⊆ U := by rw [hV]; exact sdiff_subset
  have vw : Disjoint V W.val := by rw [hV]; exact sdiff_disjoint
  have pD := Disjoint.mono hp hd vw
  have qE := Disjoint.mono hq hew vw
  let X : Vertex U k := ⟨P ∪ D,mem_powersetCard.mpr ⟨union_subset
    (hp.trans uv) (hd.trans wp),by rw [card_union_of_disjoint pD,cd]; omega⟩⟩
  let Z : Vertex U k := ⟨Q ∪ E,mem_powersetCard.mpr ⟨union_subset
    (hq.trans uv) (hew.trans wp),by rw [card_union_of_disjoint qE,ce]; omega⟩⟩
  have both {A B : Finset α} (a : A ⊆ V) (b : B ⊆ W.val) : (A ∪ B) ∩ V = A := by
    apply Subset.antisymm
    · intro i hi
      obtain ⟨hab,hv⟩ := mem_inter.mp hi
      exact (mem_union.mp hab).resolve_right fun hb => disjoint_left.mp vw hv (b hb)
    · exact subset_inter subset_union_left a
  refine ⟨X,Z,?_,both hp hd,both hq hew⟩
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr
    ⟨hpq,Disjoint.mono hp hew vw⟩,disjoint_union_right.mpr
    ⟨Disjoint.mono hd hq vw.symm,Disjoint.mono_right he disjoint_sdiff⟩⟩

private theorem large_reach (hu : U.card = 2*k+d) (hV : V = U \ W.val)
    (ho : Orientation (kg U k) R) {H : Finset α} (hH : H ∈ V.powersetCard (d+1))
    (amb : Caps.AmbLarge (c R W) H) {a : ℕ}
    (h : k - ((X.val ∩ V) \ H).card ≤ a*d) :
    Both R W (fun A => k - (X.val ∩ A.val).card ≤ a*d) := by
  obtain ⟨i,hi,j,hj,split⟩ := amb
  obtain ⟨sh,ch⟩ := mem_powersetCard.mp hH
  have er (u) (h : u ∈ H) : H.erase u ∈ V.powersetCard d :=
    mem_powersetCard.mpr ⟨(erase_subset _ _).trans sh, by rw [card_erase_of_mem h,ch]; omega⟩
  apply both_of_signs hu hV ho (er i hi) (er j hj) split
  intro A hA
  have inc : (X.val ∩ V) \ H ⊆ X.val ∩ A.val := by
    intro y hy
    obtain ⟨p,q⟩ := mem_sdiff.mp hy
    obtain ⟨x,v⟩ := mem_inter.mp p
    refine mem_inter.mpr ⟨x,?_⟩
    rcases hA with l|l <;> rw [l] <;>
      exact mem_sdiff.mpr ⟨v,fun z => q (erase_subset _ _ z)⟩
  exact (Nat.sub_le_sub_left (card_le_card inc) _).trans h

/-- If t ≥ 2, two ambiguous (d+1)-sets meet in at least e+1 points. -/
theorem amb_large (hu : U.card = 2*k+d) (hV : V = U \ W.val)
    (ho : Orientation (kg U k) R) (hn : ∀ p, ¬ Bad (kg U k) R (t+1) p p)
    (ht : 2 ≤ t) (he : e < d) (hk : k+e = (t+1)*d) :
    ∀ H ∈ V.powersetCard (d+1), ∀ K ∈ V.powersetCard (d+1),
    Caps.AmbLarge (c R W) H → Caps.AmbLarge (c R W) K → e+1 ≤ (H ∩ K).card := by
  intro H hH K hK aH aK
  by_contra b
  obtain ⟨sh,ch⟩ := mem_powersetCard.mp hH
  obtain ⟨sk,ck⟩ := mem_powersetCard.mp hK
  obtain ⟨sw,cw⟩ := mem_powersetCard.mp W.property
  have cv : V.card = k+d := by rw [hV,card_sdiff_of_subset sw,hu,cw]; omega
  rw [Nat.succ_mul] at hk
  have td := Nat.mul_le_mul_right d ht
  have h1 : (K \ H).card ≤ k-d :=
    (card_le_card sdiff_subset).trans (by omega)
  have h2 : k-d ≤ (V \ H).card := by rw [card_sdiff_of_subset sh]; omega
  obtain ⟨P,inc,sub,cp⟩ := exists_subsuperset_card_eq
    (sdiff_subset_sdiff sk (Subset.refl H)) h1 h2
  obtain ⟨hp,ph⟩ := Finset.subset_sdiff.mp sub
  let Q := V \ P
  have cq : Q.card = 2*d := by unfold Q; rw [card_sdiff_of_subset hp]; omega
  have qk : Q ∩ K ⊆ H ∩ K := by
    intro y hy
    obtain ⟨hq,ky⟩ := mem_inter.mp hy
    refine mem_inter.mpr ⟨?_,ky⟩
    by_contra nh
    exact (mem_sdiff.mp hq).2 (inc (mem_sdiff.mpr ⟨ky,nh⟩))
  obtain ⟨X,Z,xz,p,q⟩ := frame hV hp (show Q ⊆ V from sdiff_subset) disjoint_sdiff
    (by omega) (by omega) (by omega)
  have x := large_reach (X:=X) (a:=1) hu hV ho hH aH (by
    rw [p,sdiff_eq_self_of_disjoint ph,cp,one_mul]; omega)
  have z := large_reach (X:=Z) (a:=t-1) hu hV ho hK aK (by
    rw [q]
    have hx := card_le_card qk
    have ht' := card_sdiff_add_card_inter Q K
    have hm : (t-1)*d+d = t*d := by rw [← Nat.succ_mul, show (t-1).succ = t by omega]
    omega)
  rcases (ho.cover _ _).mp xz with l|l
  · exact even_edge hu hn (by omega) l x z
  · exact even_edge hu hn (by omega) l z x

private theorem small_reach (hu : U.card = 2*k+d) (hV : V = U \ W.val)
    (ho : Orientation (kg U k) R) {H : Finset α} (hH : H ∈ V.powersetCard (d-1))
    (hd : 1 ≤ d) (amb : Caps.AmbSmall (c R W) V H)
    (h : X.val ∩ V ⊆ H) : Both R W (kg U k X) := by
  obtain ⟨i,hi,j,hj,split⟩ := amb
  obtain ⟨sh,ch⟩ := mem_powersetCard.mp hH
  have ins (u) (p : u ∈ V \ H) : insert u H ∈ V.powersetCard d :=
    mem_powersetCard.mpr ⟨insert_subset (mem_sdiff.mp p).1 sh,
      by rw [card_insert_of_notMem (mem_sdiff.mp p).2,ch]; omega⟩
  apply both_of_signs hu hV ho (ins i hi) (ins j hj) split
  intro A hA
  apply disjoint_left.mpr
  intro y xy ay
  rcases hA with l|l <;> rw [l] at ay <;>
    exact (mem_sdiff.mp ay).2 (mem_insert_of_mem (h (mem_inter.mpr ⟨xy,(mem_sdiff.mp ay).1⟩)))

/-- At t = 1 two ambiguous (d−1)-sets meet in at least e−1 points. -/
theorem amb_small (hu : U.card = 2*k+d) (hV : V = U \ W.val)
    (ho : Orientation (kg U k) R) (hn : ∀ p, ¬ Bad (kg U k) R 2 p p)
    (ht : 2 ≤ e) (he : e < d) (hk : k+e = 2*d) :
    ∀ H ∈ V.powersetCard (d-1), ∀ K ∈ V.powersetCard (d-1),
    Caps.AmbSmall (c R W) V H → Caps.AmbSmall (c R W) V K → e-1 ≤ (H ∩ K).card := by
  intro H hH K hK aH aK
  by_contra b
  obtain ⟨sh,ch⟩ := mem_powersetCard.mp hH
  obtain ⟨sk,ck⟩ := mem_powersetCard.mp hK
  have c1 := card_sdiff_add_card_inter K H
  rw [inter_comm] at c1
  obtain ⟨X,Z,xz,p,q⟩ := frame hV sh
    (show K \ H ⊆ V from sdiff_subset.trans sk) disjoint_sdiff (by omega) (by omega) (by omega)
  have x := small_reach (X:=X) hu hV ho hH (by omega) aH p.subset
  have z := small_reach (X:=Z) hu hV ho hK (by omega) aK (q.subset.trans sdiff_subset)
  rcases (ho.cover _ _).mp xz with l|l
  · exact no_mixed_pentagon ho hn l x z
  · exact no_mixed_pentagon ho hn l z x

#print axioms amb_large
#print axioms amb_small
end Shortest

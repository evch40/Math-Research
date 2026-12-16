import KMono
import Johnson
import KOmit

/-! The sign given by intersecting exceptions cannot exist globally. -/

open Finset Targets
namespace Shortest
variable {α : Type*} [LinearOrder α] {U V : Finset α} {k d t e : ℕ}
  {R : Vertex U k → Vertex U k → Prop}

/-- Two residues replaced in one exchange have a common disjoint set.
Consequently disjointness cannot always reverse a two-coloring. -/
private theorem equal_pair {m : ℕ} (room : 2*m+1 ≤ V.card)
    (s : Vertex V m → Prop) : ∃ P Q, kg V m P Q ∧ (s P ↔ s Q) := by
  by_contra h
  have flip {P Q : Vertex V m} (pq : kg V m P Q) : ¬ (s P ↔ s Q) :=
    fun same => h ⟨P,Q,pq,same⟩
  have exchange (P Q : Vertex V m) (pq : (P.val \ Q.val).card = 1) : s P ↔ s Q := by
    obtain ⟨ps,pc⟩ := mem_powersetCard.mp P.property
    obtain ⟨qs,qc⟩ := mem_powersetCard.mp Q.property
    have a := card_sdiff_add_card_inter P.val Q.val
    have b := card_union_add_card_inter P.val Q.val
    have c : m ≤ (V \ (P.val ∪ Q.val)).card := by
      rw [card_sdiff_of_subset (union_subset ps qs)]
      omega
    obtain ⟨Z,zs,zc⟩ := exists_subset_card_eq c
    let D : Vertex V m := ⟨Z,mem_powersetCard.mpr ⟨zs.trans sdiff_subset,zc⟩⟩
    have sep := disjoint_union_right.mp (subset_sdiff.mp zs).2
    have p := flip (show kg V m D P from sep.1)
    have q := flip (show kg V m D Q from sep.2)
    by_cases l : s D <;> simp_all
  obtain ⟨P,ps,pc⟩ := exists_subset_card_eq (show m ≤ V.card by omega)
  obtain ⟨Q,qs,qc⟩ := exists_subset_card_eq
    (show m ≤ (V \ P).card by rw [card_sdiff_of_subset ps,pc]; omega)
  let X : Vertex V m := ⟨P,mem_powersetCard.mpr ⟨ps,pc⟩⟩
  let Y : Vertex V m := ⟨Q,mem_powersetCard.mpr ⟨qs.trans sdiff_subset,qc⟩⟩
  exact flip (show kg V m Y X from (subset_sdiff.mp qs).2) (Caps.sync s exchange Y X)

private theorem signs_of_exceptions (hu : U.card = 2*k+d) (hk : k+e = (t+1)*d)
    (b : Vertex U k → Bool)
    (hb : ∀ W : Vertex U k, Caps.Exceptions (U \ W.val) d e (c R W) (b W)) :
    LocalSigns R t d (fun W => b W = true) := by
  intro W A B aw bw small
  let L := U \ W.val
  obtain ⟨ws,wc⟩ := mem_powersetCard.mp W.property
  have lc : L.card = k+d := by
    dsimp [L]
    rw [card_sdiff_of_subset ws,wc,hu]
    omega
  have sub {X : Vertex U k} (x : kg U k X W) : X.val ⊆ L :=
    subset_sdiff.mpr ⟨(mem_powersetCard.mp X.property).1,x⟩
  have mem {X : Vertex U k} (x : kg U k X W) : L \ X.val ∈ L.powersetCard d := by
    apply mem_powersetCard.mpr
    refine ⟨sdiff_subset,?_⟩
    rw [card_sdiff_of_subset (sub x),lc,(mem_powersetCard.mp X.property).2]
    omega
  have cap : ((L \ A.val) ∩ (L \ B.val)).card ≤ e := by
    have eq : (L \ A.val) ∩ (L \ B.val) = L \ (A.val ∪ B.val) := by
      ext a
      simp only [mem_inter,mem_sdiff,mem_union]
      grind
    rw [eq,card_sdiff_of_subset (union_subset (sub aw) (sub bw)),lc]
    have ac := (mem_powersetCard.mp A.property).2
    have bc := (mem_powersetCard.mp B.property).2
    have u := card_union_add_card_inter A.val B.val
    rw [Nat.succ_mul] at hk
    omega
  by_cases h : c R W (L \ A.val) = b W
  · left
    rw [← c_iff (R := R) (V:=L) rfl aw,h]
  · have q : c R W (L \ B.val) = b W :=
      Classical.byContradiction fun n => (Nat.not_lt_of_ge cap) (hb W _ (mem aw) _ (mem bw) h n)
    right
    rw [← c_iff (R := R) (V:=L) rfl bw,q]

/-- A pair of equal-color neighbors can close through either W or W'.
Hence W and W' both have the opposite color. -/
private theorem exchanges (hu : U.card = 2*k+d) (ht : 1 ≤ t)
    (hd : 1 ≤ d) (dk : d < k) (bound : k-d+1 ≤ t*d)
    (o : Orientation (kg U k) R) (hn : ∀ p, ¬ Bad (kg U k) R (t+1) p p)
    {s : Vertex U k → Prop} (loc : LocalSigns R t d s)
    (W W' : Vertex U k) (dist : (W.val \ W'.val).card ≤ 1) :
    ∃ A, ¬ (s A ↔ s W) ∧ ¬ (s A ↔ s W') := by
  obtain ⟨ws,wc⟩ := mem_powersetCard.mp W.property
  obtain ⟨vs,vc⟩ := mem_powersetCard.mp W'.property
  have room : k+d-1 ≤ (U \ (W.val ∪ W'.val)).card := by
    have a := card_sdiff_add_card_inter W.val W'.val
    have b := card_union_add_card_inter W.val W'.val
    rw [card_sdiff_of_subset (union_subset ws vs),hu]
    omega
  obtain ⟨L,ls,lc⟩ := exists_subset_card_eq room
  have left := (subset_sdiff.mp ls).1
  have right := disjoint_union_right.mp (subset_sdiff.mp ls).2
  let F (P : Vertex L (d-1)) : Vertex U k :=
    ⟨L \ P.val,mem_powersetCard.mpr ⟨sdiff_subset.trans left,by
      obtain ⟨ps,pc⟩ := mem_powersetCard.mp P.property
      rw [card_sdiff_of_subset ps,lc,pc]
      omega⟩⟩
  obtain ⟨P,Q,pq,same⟩ := equal_pair (show 2*(d-1)+1 ≤ L.card by omega) (fun P => s (F P))
  have small : ((F P).val ∩ (F Q).val).card ≤ t*d := by
    have eq : (F P).val ∩ (F Q).val = L \ (P.val ∪ Q.val) := by
      ext a
      simp only [F,mem_inter,mem_sdiff,mem_union]
      grind
    obtain ⟨ps,pc⟩ := mem_powersetCard.mp P.property
    obtain ⟨qs,qc⟩ := mem_powersetCard.mp Q.property
    rw [eq,card_sdiff_of_subset (union_subset ps qs),card_union_of_disjoint pq,pc,qc,lc]
    omega
  refine ⟨F P,?_,?_⟩
  · intro h
    exact no_triple hu ht o hn loc (A:=F P) (B:=F Q)
      (Disjoint.mono_left sdiff_subset right.1)
      (Disjoint.mono_left sdiff_subset right.1) small h (same.symm.trans h)
  · intro h
    exact no_triple hu ht o hn loc (A:=F P) (B:=F Q)
      (Disjoint.mono_left sdiff_subset right.2)
      (Disjoint.mono_left sdiff_subset right.2) small h (same.symm.trans h)

theorem no_exceptions (hu : U.card = 2*k+d) (ht : 1 ≤ t)
    (he : 1 ≤ e) (hed : e < d) (hk : k+e = (t+1)*d)
    (o : Orientation (kg U k) R) (hn : ∀ p, ¬ Bad (kg U k) R (t+1) p p)
    (exc : ∀ W : Vertex U k, ∃ b, Caps.Exceptions (U \ W.val) d e (c R W) b) : False := by
  choose b hb using exc
  have loc := signs_of_exceptions hu hk b hb
  have hdk : d ≤ t*d := by simpa only [one_mul] using Nat.mul_le_mul_right d ht
  rw [Nat.succ_mul] at hk
  have step := exchanges hu ht (by omega) (by omega) (by omega) o hn loc
  let s : Vertex U k → Prop := fun W => b W = true
  have edge (A B : Vertex U k) (dist : (A.val \ B.val).card = 1) : s A ↔ s B := by
    obtain ⟨C,h,g⟩ := step A B dist.le
    change ¬ (s C ↔ s A) at h
    change ¬ (s C ↔ s B) at g
    by_cases l : s C <;> simp [l] at h g <;> simp [h,g]
  obtain ⟨W,ws,wc⟩ := exists_subset_card_eq (show k ≤ U.card by omega)
  let X : Vertex U k := ⟨W,mem_powersetCard.mpr ⟨ws,wc⟩⟩
  obtain ⟨A,h,_⟩ := step X X (by simp)
  exact h (Caps.sync s edge A X)

#print axioms no_exceptions
end Shortest

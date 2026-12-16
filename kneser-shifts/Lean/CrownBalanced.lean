import CrownLocal
open Finset
namespace Crown
noncomputable section
variable {α : Type*} [DecidableEq α] {T P Q : Finset α}
  {i j k l : α} {x y h g : α → ℕ}

def Balanced (T : Finset α) (x : α → ℕ) : Prop :=
  ∃ i j k l, Four T i j k l ∧ x i = x j ∧ x k = x l ∧ x i ≠ x k

theorem F_balanced (q : Four T i j k l) (edge : Adj T x h y g)
    (nf : F T x y ≠ 0) (bi : binary (x i) (x j) (x k) (x l)) :
    Balanced T x := by
  have qijlk : Four T i j l k :=
    ⟨q.ij, q.il, q.ik, q.jl, q.jk, q.kl.symm, by
      ext z; simp [q.eq]; tauto⟩
  have qiklj : Four T i k l j :=
    ⟨q.ik, q.il, q.ij, q.kl, q.jk.symm, q.jl.symm, by
      ext z; simp [q.eq]; tauto⟩
  have qjkli : Four T j k l i :=
    ⟨q.jk, q.jl, q.ij.symm, q.kl, q.ik.symm, q.il.symm, by
      ext z; simp [q.eq]; tauto⟩
  have qikjl : Four T i k j l :=
    ⟨q.ik, q.ij, q.il, q.jk.symm, q.kl, q.jl, by
      ext z; simp [q.eq]; tauto⟩
  have qiljk : Four T i l j k :=
    ⟨q.il, q.ij, q.ik, q.jl.symm, q.kl.symm, q.jk, by
      ext z; simp [q.eq]; tauto⟩
  have a : ¬(x i = x j ∧ x i = x k) := fun z => nf (F_triple q edge z.1 z.2)
  have b : ¬(x i = x j ∧ x i = x l) := fun z => nf (F_triple qijlk edge z.1 z.2)
  have c : ¬(x i = x k ∧ x i = x l) := fun z => nf (F_triple qiklj edge z.1 z.2)
  have d : ¬(x j = x k ∧ x j = x l) := fun z => nf (F_triple qjkli edge z.1 z.2)
  have p : (x i = x j ∧ x k = x l ∧ x i ≠ x k) ∨
      (x i = x k ∧ x j = x l ∧ x i ≠ x j) ∨
      (x i = x l ∧ x j = x k ∧ x i ≠ x j) := by
    unfold binary at bi
    grind
  rcases p with u | u | u
  · exact ⟨_,_,_,_,q,u⟩
  · exact ⟨_,_,_,_,qikjl,u⟩
  · exact ⟨_,_,_,_,qiljk,u⟩

omit [DecidableEq α] in
theorem pair_subset (mi : i ∈ P) (mk : k ∈ P) (x : α → ℕ) :
    ({x i, x k} : Finset ℕ) ⊆ P.image x := by
  intro t mt
  simp only [mem_insert,mem_singleton] at mt
  rcases mt with rfl|rfl
  · exact mem_image.mpr ⟨_,mi,rfl⟩
  · exact mem_image.mpr ⟨_,mk,rfl⟩

theorem rect_palette (q : Four T i j k l) (hp : T ⊆ P) (ht : Twins P x h)
    (a : x i = x j) (b : x k = x l) (c : x i ≠ x k)
    (hr : rect (x i) (x k) (h i) (h j) (h k) (h l) ≠ 0) :
    (P.image x).card = 2 := by
  obtain ⟨mi,mj,mk,ml⟩ := q.mem
  obtain ⟨s,t,u,v⟩ := rect_ne hr
  refine card_eq_two.mpr ⟨_,_,c,subset_antisymm ?_ (pair_subset (hp mi) (hp mk) x)⟩
  intro z hz
  obtain ⟨r,mr,rfl⟩ := mem_image.mp hz
  simp only [mem_insert,mem_singleton]
  by_contra! ne
  obtain ⟨ri,rk⟩ := ne
  have rj : x r ≠ x j := a ▸ ri
  have rl : x r ≠ x l := b ▸ rk
  have hik := ht _ mr _ (hp mi) _ (hp mk) ri rk c
  have hil := ht _ mr _ (hp mi) _ (hp ml) ri rl (by rw [← b]; exact c)
  have hjk := ht _ mr _ (hp mj) _ (hp mk) rj rk (by rw [← a]; exact c)
  have hjl := ht _ mr _ (hp mj) _ (hp ml) rj rl (by rw [← a,← b]; exact c)
  grind

theorem rect_not_palette (q : Four T i j k l) (hq : T ⊆ Q)
    {a c : ℕ} (hr : rect a c (y i) (y j) (y k) (y l) ≠ 0) :
    (Q.image y).card ≠ 2 := by
  intro hh
  obtain ⟨mi,mj,mk,ml⟩ := q.mem
  obtain ⟨s,t,u,v⟩ := rect_ne hr
  obtain ⟨p,r,_,he⟩ := card_eq_two.mp hh
  have aux : ∀ z ∈ T, y z = p ∨ y z = r := by
    intro z mz
    have hz : y z ∈ Q.image y := mem_image.mpr ⟨_,hq mz,rfl⟩
    simpa only [he,mem_insert,mem_singleton] using hz
  have pi := aux _ mi
  have pj := aux _ mj
  have pk := aux _ mk
  have pl := aux _ ml
  grind

theorem G_zero_of_palette (nc : (P.image x).card ≠ 2) : G T P x h = 0 := by
  simp [G, Shore.g, weight, nc]

theorem G_balanced (hp : T ⊆ P) (ng : G T P x h ≠ 0) :
    Balanced T x ∧ (P.image x).card = 2 := by
  have hc : (P.image x).card = 2 := by
    by_contra nc
    exact ng (G_zero_of_palette nc)
  refine ⟨?_,hc⟩
  have hs : (T ∩ lows P x).card = 2 ∧ (T \ lows P x).card = 2 := by
    by_contra hn
    exact ng (by simp [G, Shore.g, hn])
  obtain ⟨i,j,ij,eij⟩ := card_eq_two.mp hs.1
  obtain ⟨k,l,kl,ekl⟩ := card_eq_two.mp hs.2
  obtain ⟨ti,mi⟩ := mem_inter.mp (show i ∈ T ∩ lows P x by simp [eij])
  obtain ⟨tj,mj⟩ := mem_inter.mp (show j ∈ T ∩ lows P x by simp [eij])
  obtain ⟨tk,mk⟩ := mem_sdiff.mp (show k ∈ T \ lows P x by simp [ekl])
  obtain ⟨tl,ml⟩ := mem_sdiff.mp (show l ∈ T \ lows P x by simp [ekl])
  have eq : T = {i,j,k,l} := by
    ext z
    have hu : z ∈ T ↔ z ∈ T ∩ lows P x ∨ z ∈ T \ lows P x := by
      simp only [mem_inter, mem_sdiff]; tauto
    simpa only [eij,ekl,mem_insert,mem_singleton,or_assoc] using hu
  have q : Four T i j k l := ⟨ij,by grind,by grind,by grind,by grind,kl,eq⟩
  have li := (mem_filter.mp mi).2
  have lj := (mem_filter.mp mj).2
  have ae : x i = x j := le_antisymm (li _ (hp tj)) (lj _ (hp ti))
  have ne : ∀ u ∈ T, u ∉ lows P x → x i ≠ x u := by
    intro u mt nl v
    exact nl (mem_filter.mpr ⟨hp mt,by rw [← v]; exact li⟩)
  have ik := ne _ tk mk
  have il := ne _ tl ml
  have he : ({x i,x k} : Finset ℕ) = P.image x :=
    eq_of_subset_of_card_le (pair_subset (hp ti) (hp tk) x) (by simp [hc,ik])
  have ml' : x l ∈ P.image x := mem_image.mpr ⟨_,hp tl,rfl⟩
  simp only [← he, mem_insert, mem_singleton] at ml'
  exact ⟨_,_,_,_, q, ae, (ml'.resolve_left il.symm).symm, ik⟩

theorem G_rect (q : Four T i j k l) (hp : T ⊆ P)
    (hc : (P.image x).card = 2)
    (a : x i = x j) (b : x k = x l) (c : x i < x k) :
    G T P x h = rect (x i) (x k) (h i) (h j) (h k) (h l) := by
  obtain ⟨ti,tj,tk,tl⟩ := q.mem
  have he : ({x i,x k} : Finset ℕ) = P.image x :=
    eq_of_subset_of_card_le (pair_subset (hp ti) (hp tk) x) (by simp [hc,c.ne])
  have hi : ∀ u ∈ P, x i ≤ x u := by
    intro u mu
    have hu : x u ∈ P.image x := mem_image.mpr ⟨_,mu,rfl⟩
    simp only [← he, mem_insert, mem_singleton] at hu
    rcases hu with hu|hu
    · exact le_of_eq hu.symm
    · exact c.le.trans_eq hu.symm
  have mi : i ∈ lows P x := mem_filter.mpr ⟨hp ti,hi⟩
  have mj : j ∈ lows P x := mem_filter.mpr ⟨hp tj,by rw [← a]; exact hi⟩
  have mk : k ∉ lows P x := fun e => c.not_ge ((mem_filter.mp e).2 _ (hp ti))
  have ml : l ∉ lows P x := fun e => c.not_ge (b.le.trans ((mem_filter.mp e).2 _ (hp ti)))
  have eij : T ∩ lows P x = {i,j} := by
    ext z
    simp only [q.eq,mem_inter,mem_insert,mem_singleton]
    grind
  have ekl : T \ lows P x = {k,l} := by
    ext z
    simp only [q.eq,mem_sdiff,mem_insert,mem_singleton]
    grind
  simp [G, Shore.g, eij, ekl, weight, hc, q.ij, q.kl, ← a, ← b, rect]

theorem G_eq_F (bl : Balanced T x) (hp : T ⊆ P) (hc : (P.image x).card = 2)
    (edge : Adj T x h y g) : G T P x h = F T x y := by
  obtain ⟨i,j,k,l,q,a,b,c⟩ := bl
  rcases lt_or_gt_of_ne c with m|m
  · exact (G_rect q hp hc a b m).trans (F_eq_hrect q edge a b c).symm
  · exact (G_rect q.rev hp hc b a m).trans (F_eq_hrect q.rev edge b a c.symm).symm

end
end Crown

import NineCoreBase

/-!
# Shortest cycles and dense cores

A colour graph on seventeen vertices with no odd closed walk shorter
than nine and at least 67 ordered incidences either maps to a nine-cycle
or contains an induced nine-cycle with a bipartite eight-vertex exterior.
-/

namespace FourColours
open Finset
open scoped Classical
set_option maxHeartbeats 1500000
variable {E : Graph} {n : ℕ}

/-- A shortest closed walk of odd length. We retain its initial vertex. -/
private structure Circuit (E : Graph) (n : ℕ) (f : ℕ → V) : Prop where
  odd : n % 2 = 1
  minimal : ∀ m, m % 2 = 1 → closedWalk E m → n ≤ m
  eq : f 0 = f n
  step : ∀ i < n, E (f i) (f (i+1))

private theorem bicolour (h : large E)
    (no : ¬ ∃ n, n % 2 = 1 ∧ closedWalk E n) :
    ∃ B : V → Bool, ∀ v w, E v w → B v ≠ B w := by
  let reach (v : V) := univ.filter fun w => ∃ n, walk E n v w
  have ne (v : V) : (reach v).Nonempty :=
    ⟨v,mem_filter.mpr ⟨mem_univ _,0,walk_nil _⟩⟩
  let root (v : V) := (reach v).min' (ne v)
  have exists_walk (v : V) : ∃ n, walk E n v (root v) :=
    (mem_filter.mp ((reach v).min'_mem (ne v))).2
  let dist (v : V) := Nat.find (exists_walk v)
  have sub (v w : V) (e : E v w) : reach v ⊆ reach w := by
    intro a ha
    obtain ⟨_,n,path⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_univ _,1+n,walk_append (walk_step (h.1 _ _ e)) path⟩
  refine ⟨fun v => decide (dist v % 2 = 0), ?_⟩
  intro v w e same
  have eq : root v = root w := by
    exact le_antisymm (min'_le _ _ (sub w v (h.1 _ _ e) ((reach w).min'_mem _)))
      (min'_le _ _ (sub v w e ((reach v).min'_mem _)))
  have l : walk E (dist v) v (root v) := Nat.find_spec (exists_walk v)
  have r : walk E (dist w) w (root w) := Nat.find_spec (exists_walk w)
  rw [eq] at l
  apply no
  refine ⟨dist v + dist w + 1, ?_, walk_closed (walk_append
    (walk_append l (walk_reverse h r)) (walk_step (h.1 _ _ e)))⟩
  have t := decide_eq_decide.mp same
  omega

private theorem extract (h : large E) :
    (∃ B : V → Bool, ∀ v w, E v w → B v ≠ B w) ∨
    ∃ n f, Circuit E n f := by
  by_cases any : ∃ n, n % 2 = 1 ∧ closedWalk E n
  · obtain ⟨odd, f, eq, step⟩ := Nat.find_spec any
    exact Or.inr ⟨Nat.find any,f,odd,fun _ hm walk => Nat.find_min' any ⟨hm,walk⟩,eq,step⟩
  · exact Or.inl (bicolour h any)

private theorem from_bip (B : V → Bool) (b : ∀ v w, E v w → B v ≠ B w) : chart E := by
  refine ⟨fun v => if B v then 1 else 0, ?_⟩
  intro v w e
  have h := b v w e
  cases hv : B v <;> cases hw : B w <;> simp only [hv,hw] at h
  all_goals first | contradiction | simp only [hv,hw,contact]; decide

namespace Circuit
variable {f : ℕ → V} (c : Circuit E n f)
include c

private theorem lower (h : large E) : 9 ≤ n := by
  have odd := c.odd
  by_contra not9
  by_cases he : n=1
  · subst n
    have loop := c.step 0 (by decide)
    exact h.2.1 _ (c.eq.symm ▸ loop : E (f 0) (f 0))
  exact h.2.2 n (by simp;omega) ⟨f,c.eq,c.step⟩

private theorem segment (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) :
    walk E (j-i) (f i) (f j) := by
  refine ⟨fun k => f (i+k),rfl,congrArg f (Nat.add_sub_of_le hij),?_⟩
  intro k hk
  exact c.step (i+k) (by omega)

private theorem bound_from_left (h : large E) {i j m : ℕ} (hi : i < j) (hj : j < n)
    (p : walk E m (f i) (f j)) :
    (j-i ≤ m ∧ (j-i)%2=m%2) ∨ (n-(j-i) ≤ m ∧ (n-(j-i))%2=m%2) := by
  have l := c.segment i j hi.le hj.le
  have r := c.segment j n hj.le (le_refl _)
  rw [← c.eq] at r
  have r' := walk_append r (c.segment 0 i (Nat.zero_le i) (by omega))
  have odd := c.odd
  by_cases a : (j-i+m)%2=1
  · have t := c.minimal _ a (walk_closed (walk_append l (walk_reverse h p)))
    omega
  · have t := c.minimal _ (show (m+(n-j+(i-0)))%2=1 by omega) (walk_closed (walk_append p r'))
    omega

private theorem inj (h : large E) : Function.Injective (fun i : Fin n => f i.val) := by
  have left (i j : ℕ) (hi : i<j) (hj : j<n) (he : f i = f j) : False := by
    have b := c.bound_from_left h hi hj (show walk E 0 (f i) (f j) by rw [he];exact walk_nil _)
    omega
  intro i j eq
  change f i.val = f j.val at eq
  rcases lt_trichotomy i.val j.val with l|e|r
  · exact (left _ _ l j.isLt eq).elim
  · exact Fin.ext e
  · exact (left _ _ r i.isLt eq.symm).elim

private theorem neigh (h : large E) (v : V) (i j : Fin n) (a : E v (f i.val)) (b : E v (f j.val))
    (d : i ≠ j) : i.val+2=j.val ∨ j.val+2=i.val ∨ i.val+2=j.val+n ∨ j.val+2=i.val+n := by
  rcases lt_trichotomy i.val j.val with l|e|r
  · have e := c.bound_from_left h l j.isLt (walk_append (walk_step (h.1 _ _ a)) (walk_step b))
    omega
  · exact (d (Fin.ext e)).elim
  · have e := c.bound_from_left h r i.isLt (walk_append (walk_step (h.1 _ _ b)) (walk_step a))
    omega

private theorem cap (h : large E) (v : V) : #(univ.filter fun i : Fin n => E v (f i.val)) ≤ 2 := by
  by_contra! hc
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := two_lt_card_iff.mp hc
  have ei := (mem_filter.mp hi).2
  have ej := (mem_filter.mp hj).2
  have ek := (mem_filter.mp hk).2
  have a := c.neigh h v i j ei ej ij
  have b := c.neigh h v i k ei ek ik
  have e := c.neigh h v j k ej ek jk
  have low := c.lower h
  omega

private theorem all_in {U : Finset V} (hU : ∀ v w, E v w → v ∈ U) :
    univ.image (fun i : Fin n => f i.val) ⊆ U := by
  intro v hv
  rcases mem_image.mp hv with ⟨i,_,rfl⟩
  exact hU _ _ (c.step _ i.isLt)

private theorem card_le (h : large E) {U : Finset V} (hU : ∀ v w, E v w → v ∈ U) : n ≤ #U := by
  have sub := card_le_card (c.all_in hU)
  rwa [card_image_of_injective _ (c.inj h),card_fin] at sub

end Circuit

private theorem induced_bip (h : large E) {S : Finset V} (s : #S ≤ 8) :
    ∃ B : V → Bool, ∀ v ∈ S, ∀ w ∈ S, E v w → B v ≠ B w := by
  let H : Graph := fun v w => v ∈ S ∧ w ∈ S ∧ E v w
  have hg : large H := by
    refine ⟨fun v w e => ⟨e.2.1,e.1,h.1 _ _ e.2.2⟩,fun v e => h.2.1 v e.2.2,?_⟩
    rintro n mem ⟨f,eq,steps⟩
    exact h.2.2 n mem ⟨f,eq,fun i hi => (steps i hi).2.2⟩
  rcases extract hg with ⟨B,b⟩|⟨n,f,c⟩
  · exact ⟨B,fun v hv w hw e => b v w ⟨hv,hw,e⟩⟩
  · have t := c.card_le hg (U:=S) fun _ _ e => e.1
    have l := c.lower hg
    omega

private theorem exterior_bound (h : large E) {S : Finset V} (s : #S ≤ 6) :
    (∑ v ∈ S, #(S.filter (E v))) ≤ 18 := by
  obtain ⟨B,b⟩ := induced_bip h (S:=S) (by omega)
  let X := S.filter (fun v => B v = true)
  let Y := S.filter (fun v => ¬ B v = true)
  have cx : #X + #Y = #S := card_filter_add_card_filter_not _
  have ax : (∑ v ∈ X, #(S.filter (E v))) ≤ #X * #Y := by
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ ?_
    intro v hv
    obtain ⟨vs,vb⟩ := mem_filter.mp hv
    apply card_le_card
    intro w hw
    obtain ⟨ws,e⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨ws,fun wb => b v vs w ws e (vb.trans wb.symm)⟩
  have ay : (∑ v ∈ Y, #(S.filter (E v))) ≤ #Y * #X := by
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ ?_
    intro v hv
    obtain ⟨vs,vb⟩ := mem_filter.mp hv
    apply card_le_card
    intro w hw
    obtain ⟨ws,e⟩ := mem_filter.mp hw
    have vne := b v vs w ws e
    exact mem_filter.mpr ⟨ws,by cases av : B v <;> cases aw : B w <;> simp_all⟩
  have prod : #X * #Y ≤ 9 :=
    (show ∀ i j : Fin 7, i.val+j.val ≤ 6 → i.val*j.val ≤ 9 by decide +kernel)
      ⟨#X,by omega⟩ ⟨#Y,by omega⟩ (by dsimp;omega)
  have eq : (∑ v ∈ X, #(S.filter (E v))) + (∑ v ∈ Y, #(S.filter (E v))) =
      ∑ v ∈ S, #(S.filter (E v)) := sum_filter_add_sum_filter_not _ _ _
  rw [Nat.mul_comm] at ay
  omega

namespace Circuit
variable {f : ℕ → V} (c : Circuit E 9 f)
include c

private theorem nine_edge (i : Z) : E (f i.val) (f (i+1:Z).val) := by
  have t := c.step i.val i.isLt
  by_cases last : i.val=8
  · have l : (i+1:Z).val=0 := by rw [Fin.val_add,last];rfl
    rw [l,c.eq]
    rwa [show i.val+1=9 by omega] at t
  · rw [Fin.val_add, Nat.mod_eq_of_lt (show i.val+(1:Z).val<9 by
      change i.val+1<9;omega)]
    exact t

private theorem nine_chord (h : large E) (i j : Z) (e : E (f i.val) (f j.val)) : contact i j := by
  have ord : ∀ i j : Z, i.val+1=j.val ∨ j.val+1=i.val ∨ i.val+8=j.val ∨ j.val+8=i.val →
      (j=i+1 ∨ j=i+8) := by decide +kernel
  apply ord
  rcases lt_trichotomy i.val j.val with l|eq|r
  · have a := c.bound_from_left h l j.isLt (walk_step e)
    omega
  · exact (h.2.1 _ (eq ▸ e : E (f j.val) (f j.val))).elim
  · have a := c.bound_from_left h r i.isLt (walk_step (h.1 _ _ e))
    omega

private theorem nine_touch (h : large E) (v : V) (i j : Z)
    (a : E v (f i.val)) (b : E v (f j.val)) : i=j ∨ i=j+2 ∨ j=i+2 := by
  by_cases eq : i=j
  · exact Or.inl eq
  have val := c.neigh h v i j a b eq
  exact (show ∀ i j : Z, i.val+2=j.val ∨ j.val+2=i.val ∨ i.val+2=j.val+9 ∨ j.val+2=i.val+9 →
    i=j ∨ i=j+2 ∨ j=i+2 by decide +kernel) i j val

end Circuit

theorem chart_lt_ten {U : Finset V} (h : large E) (hs : #U ≤ 9)
    (hU : ∀ v w, E v w → v ∈ U) : chart E := by
  rcases extract h with ⟨B,b⟩|⟨n,f,c⟩
  · exact from_bip B b
  have t := c.card_le h hU
  have l := c.lower h
  have eq : n = 9 := by omega
  subst n
  let G (i : Z) := f i.val
  have inj : Function.Injective G := c.inj h
  have full : univ.image G = U := eq_of_subset_of_card_le (c.all_in hU)
    (by rw [card_image_of_injective _ inj,card_fin]; exact hs)
  refine ⟨Function.invFun G,?_⟩
  intro v w e
  obtain ⟨i,_,rfl⟩ := mem_image.mp (show v ∈ univ.image G by rw [full];exact hU v w e)
  obtain ⟨j,_,rfl⟩ := mem_image.mp (show w ∈ univ.image G by rw [full];exact hU _ _ (h.1 _ _ e))
  rw [Function.leftInverse_invFun inj, Function.leftInverse_invFun inj]
  exact c.nine_chord h i j e

private theorem sum_cross (h : large E) (A B : Finset V) :
    (∑ v ∈ A, #(B.filter (E v))) = ∑ w ∈ B, #(A.filter (E w)) := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun v _ => ?_
  exact if_congr ⟨h.1 v w,h.1 w v⟩ rfl rfl

private theorem incidence (h : large E) (A S : Finset V) (eq : S = univ \ A) :
    volume E = (∑ v, #(A.filter (E v))) + (∑ v ∈ S, #(A.filter (E v))) +
      (∑ v ∈ S, #(S.filter (E v))) := by
  have spl (v : V) : deg E v = #(A.filter (E v)) + #(S.filter (E v)) := by
    have sub := subset_univ A
    have decomp : A ∪ S = univ := by rw [eq,union_comm,sdiff_union_of_subset sub]
    have disj : Disjoint (A.filter (E v)) (S.filter (E v)) := by
      refine disjoint_left.mpr fun x hx hy => ?_
      rw [eq] at hy
      exact (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_filter.mp hx).1
    unfold deg nbr
    rw [← card_union_of_disjoint disj, ← filter_union, decomp]
  unfold volume
  simp only [spl,sum_add_distrib]
  rw [sum_cross h univ S]
  have back : (∑ v ∈ S, #(univ.filter (E v))) =
      ∑ v ∈ S, (#(A.filter (E v)) + #(S.filter (E v))) := sum_congr rfl (fun v _ => spl v)
  rw [back,sum_add_distrib,add_assoc]

private theorem total_le (f : V → ℕ) (S : Finset V) (ub : ∀ i, f i ≤ 2) :
    ∑ i ∈ S, f i ≤ #S*2 := sum_le_card_nsmul _ _ _ (fun i _ => ub i)

private theorem total_strict (f : V → ℕ) (S : Finset V) (ub : ∀ i, f i ≤ 2)
    (v : V) (hv : v ∈ S) (w : V) (hw : w ∈ S) (ne : v ≠ w)
    (sv : f v ≤ 1) (sw : f w ≤ 1) : (∑ i ∈ S, f i) + 2 ≤ #S*2 := by
  have sub : ({v,w} : Finset V) ⊆ S := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  have hs := sum_sdiff (f:=f) sub
  have hc := card_sdiff_add_card_eq_card sub
  have cap := total_le f (S \ {v,w}) ub
  rw [card_pair ne] at hc
  rw [sum_insert (by simpa using ne),sum_singleton] at hs
  omega

namespace Circuit
variable {f : ℕ → V} (c : Circuit E n f)
include c

private theorem col_cap (h : large E) (v : V) :
    #((univ.image (fun i : Fin n => f i.val)).filter (E v)) ≤ 2 := by
  rw [filter_image]
  exact card_image_le.trans (c.cap h v)

private theorem dense_length (h : large E) (hm : 67 ≤ volume E) : n = 9 := by
  have l := c.lower h
  have odd := c.odd
  by_contra hn
  have gl : 11 ≤ n := by omega
  let A := univ.image (fun i : Fin n => f i.val)
  let S := univ \ A
  have cs : #S ≤ 6 := by
    unfold S A
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ (c.inj h),card_fin,card_fin]
    omega
  have ext := exterior_bound h cs
  have c1 := total_le _ univ (c.col_cap h)
  have c2 := total_le _ S (c.col_cap h)
  rw [card_fin] at c1
  rw [incidence h A S rfl] at hm
  unfold A at hm
  omega

end Circuit

/-- In the non-chart case, 67 incidences force the dense nine-cycle decomposition. -/
theorem nine_core (h : large E) (hm : 67 ≤ volume E) (hn : ¬chart E) :
    ∃ c S, Core E c S := by
  rcases extract h with ⟨B,b⟩|⟨n,f,c⟩
  · exact (hn (from_bip B b)).elim
  have eq := c.dense_length h hm
  subst n
  let G (i : Z) := f i.val
  let A := univ.image G
  let S := univ \ A
  have size : #S = 8 := by
    unfold S A
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ (c.inj h),card_fin,card_fin]
  have ub : ∀ v, #(A.filter (E v)) ≤ 2 := c.col_cap h
  have cmp := incidence h A S rfl
  refine ⟨G,S,c.inj h,c.nine_edge,c.nine_chord h,c.nine_touch h,rfl,size,
      induced_bip h size.le,fun v _ => c.cap h v,?_,?_⟩
  · have c1 := total_le _ univ ub
    have c2 := total_le _ S ub
    rw [card_fin] at c1
    omega
  · intro v hv w hw ne sv sw
    have sv' : #(A.filter (E v)) ≤ 1 := by
      rw [show A = univ.image G from rfl,filter_image]
      exact card_image_le.trans sv
    have sw' : #(A.filter (E w)) ≤ 1 := by
      rw [show A = univ.image G from rfl,filter_image]
      exact card_image_le.trans sw
    have c1 := total_strict _ univ ub v (mem_univ _) w (mem_univ _) ne sv' sw'
    have c2 := total_strict _ S ub v hv w hw ne sv' sw'
    rw [card_fin] at c1
    omega

#print axioms chart_lt_ten
#print axioms nine_core

end FourColours


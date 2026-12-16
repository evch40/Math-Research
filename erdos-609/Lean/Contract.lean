import FourUpper
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Finset.Prod

/-!
# Swapping two exceptional vertices

Suppose three colours cover a nine-set except possibly one pair.
If no colour contains a short odd walk and the local charts are available,
the endpoints of the missed pair have a common neighbour in every colour.
Consequently a fourth chart cannot have three consecutive singleton fibres.
-/

namespace FourColours
open Finset
open scoped Classical

private def arc (T : Finset V) (X : V → Z) :=
  (T ×ˢ T).filter fun p => X p.2 = X p.1 + 1

private def hit (T : Finset V) (X : V → Z) :=
  arc T X ∪ (arc T X).image Prod.swap

private theorem mem_hit {T : Finset V} {X : V → Z} {v w : V}
    (hv : v ∈ T) (hw : w ∈ T) (c : contact (X v) (X w)) : (v,w) ∈ hit T X := by
  rcases c with h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hv,hw⟩,h⟩)
  · apply mem_union_right
    refine mem_image.mpr ⟨(w,v), mem_filter.mpr ⟨mem_product.mpr ⟨hw,hv⟩, ?_⟩,rfl⟩
    exact (show ∀ i j : Z, j = i+8 → i = j+1 by decide +kernel) _ _ h

open Fin.NatCast in
private theorem hit_bound {S : Finset V} {X : V → Z}
    (hi : Set.InjOn X ↑S) (hp : 0 < #S) :
    #(hit S X) ≤ 2 * #S ∧ (#S < 9 → #(hit S X) ≤ 2 * (#S - 1)) := by
  have eq : #((arc S X).image Prod.fst) = #(arc S X) := by
    apply card_image_iff.mpr
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd (e : a = c)
    subst c
    obtain ⟨p,h⟩ := mem_filter.mp hab
    obtain ⟨q,g⟩ := mem_filter.mp hcd
    have t := hi (mem_product.mp p).2 (mem_product.mp q).2 (h.trans g.symm)
    exact Prod.ext rfl t
  have le : (arc S X).image Prod.fst ⊆ S := by
    intro v hv
    obtain ⟨p,m,rfl⟩ := mem_image.mp hv
    exact (mem_product.mp (mem_filter.mp m).1).1
  have h₁ := card_le_card le
  have h₂ : #(hit S X) ≤ #(arc S X) + #((arc S X).image Prod.swap) := card_union_le _ _
  have h₃ : #((arc S X).image Prod.swap) ≤ #(arc S X) := card_image_le
  refine ⟨by omega, fun hS => ?_⟩
  by_cases hlt : #(arc S X) < #S
  · omega
  have he := eq_of_subset_of_card_le le (by omega)
  obtain ⟨x,hx⟩ := card_pos.mp hp
  have step : ∀ i ∈ S.image X, i+1 ∈ S.image X := by
    intro i hi'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi'
    rw [← he] at hv
    obtain ⟨⟨a,b⟩,m,(rfl : a = v)⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨b,(mem_product.mp (mem_filter.mp m).1).2,(mem_filter.mp m).2⟩
  have full : (univ : Finset Z) ⊆ S.image X := by
    intro i _
    have induction' : ∀ n : ℕ, X x + (n : Z) ∈ S.image X := by
      intro n
      induction n with
      | zero => simpa using mem_image_of_mem X hx
      | succ n ih => simpa only [Nat.cast_succ, add_assoc] using step _ ih
    simpa only [Fin.cast_val_eq_self, add_sub_cancel] using induction' (i - X x).val
  have g := (card_le_card full).trans card_image_le
  rw [card_fin] at g
  omega

private def hole (v w a b : V) : Prop :=
  a = b ∨ (a = v ∧ b = w) ∨ (a = w ∧ b = v)

private theorem pair_count {S : Finset V} {v w : V} {T : Finset (V × V)}
    (h : ∀ a ∈ S, ∀ b ∈ S, hole v w a b ∨ (a,b) ∈ T) : #S * #S ≤ #S + 2 + #T := by
  let L := S.image (fun x => (x,x))
  let K := ({(v,w),(w,v)} : Finset (V × V))
  have sub : S ×ˢ S ⊆ L ∪ K ∪ T := by
    rintro ⟨a,b⟩ m
    obtain ⟨ma,mb⟩ := mem_product.mp m
    rcases h a ma b mb with (rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩)|e
    · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ ma))
    · exact mem_union_left _ (mem_union_right _ (mem_insert_self _ _))
    · exact mem_union_left _ (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)))
    · exact mem_union_right _ e
  have h1 := (card_le_card sub).trans (card_union_le _ _)
  rw [card_product] at h1
  have h2 := card_union_le L K
  have h3 : #L ≤ #S := card_image_le
  have h4 : #K ≤ 2 := by
    unfold K
    exact (card_insert_le _ _).trans (by simp)
  omega

private theorem small_other {S : Finset V} {v w : V} {X Y Z' : V → Z}
    (hs : #S = 9)
    (h : ∀ a ∈ S, ∀ b ∈ S, hole v w a b ∨ contact (X a) (X b) ∨
      contact (Y a) (Y b) ∨ contact (Z' a) (Z' b)) :
    #(S.image Y) < 9 ∨ #(S.image Z') < 9 := by
  by_contra! bad
  have iY : Set.InjOn Y ↑S := card_image_iff.mp
    (le_antisymm card_image_le (hs.trans_le bad.1))
  have iZ : Set.InjOn Z' ↑S := card_image_iff.mp
    (le_antisymm card_image_le (hs.trans_le bad.2))
  by_cases hx : #(S.image X) < 9
  · obtain ⟨A,hA,ha,m⟩ := lost X (q:=4) (S:=S) (by omega) hx
    have hv := pair_count (S:=A) (v:=v) (w:=w) (T:=hit A Y ∪ hit A Z') (by
      intro a ea b eb
      rcases h a (hA ea) b (hA eb) with e|e|e|e
      · exact Or.inl e
      · exact absurd e (m a ea b eb)
      · exact Or.inr (mem_union_left _ (mem_hit ea eb e))
      · exact Or.inr (mem_union_right _ (mem_hit ea eb e)))
    have he := card_union_le (hit A Y) (hit A Z')
    have my := (hit_bound (S:=A) (iY.mono hA) (by omega)).2 (by omega)
    have mz := (hit_bound (S:=A) (iZ.mono hA) (by omega)).2 (by omega)
    rw [ha] at hv
    omega
  · have iX : Set.InjOn X ↑S := card_image_iff.mp
      (le_antisymm card_image_le (by omega))
    have hv := pair_count (S:=S) (v:=v) (w:=w) (T:=hit S X ∪ hit S Y ∪ hit S Z') (by
      intro a ea b eb
      rcases h a ea b eb with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (mem_union_left _ (mem_union_left _ (mem_hit ea eb e)))
      · exact Or.inr (mem_union_left _ (mem_union_right _ (mem_hit ea eb e)))
      · exact Or.inr (mem_union_right _ (mem_hit ea eb e)))
    have he := card_union_le (hit S X ∪ hit S Y) (hit S Z')
    have hd := card_union_le (hit S X) (hit S Y)
    have mx := (hit_bound iX (by omega)).1
    have my := (hit_bound iY (by omega)).1
    have mz := (hit_bound iZ (by omega)).1
    rw [hs] at hv
    omega

private theorem triple {B : Graph} {R : Finset V} {v w : V}
    (hb : large B) (hr : #R = 3)
    (h : ∀ a ∈ R, ∀ b ∈ R, hole v w a b ∨ B a b) :
    ∃ z, B v z ∧ B w z := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp hr
  have h1 := h a (by simp) b (by simp)
  have h2 := h b (by simp) c (by simp)
  have h3 := h c (by simp) a (by simp)
  have nt : ¬(B a b ∧ B b c ∧ B c a) := by
    rintro ⟨e,f,g⟩
    refine hb.2.2 3 (by simp)
      ⟨fun i => if i = 1 then b else if i = 2 then c else a, rfl, ?_⟩
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl
    · exact e
    · exact f
    · exact g
  have sy := hb.1
  suffices B v a ∧ B w a ∨ B v b ∧ B w b ∨ B v c ∧ B w c by
    rcases this with p | p | p
    · exact ⟨a,p⟩
    · exact ⟨b,p⟩
    · exact ⟨c,p⟩
  unfold hole at *
  grind

private theorem single {S : Finset V} {v w : V} {Y Z' : V → Z} {B : Graph}
    (hs : #S = 9) (hb : large B) (yc : #(S.image Y) < 9)
    (h : ∀ a ∈ S, ∀ b ∈ S, hole v w a b ∨ B a b ∨
      contact (Y a) (Y b) ∨ contact (Z' a) (Z' b)) :
    ∃ z, B v z ∧ B w z := by
  obtain ⟨T,t,ht,y⟩ := lost Y (q:=4) (S:=S) (by omega) yc
  obtain ⟨R,r,hr,z⟩ := lost Z' (q:=2) (S:=T) (by omega)
    (card_image_le.trans_lt (by omega))
  apply triple (R:=R) hb hr
  intro a ea b eb
  rcases h a (t (r ea)) b (t (r eb)) with e|e|e|e
  · exact Or.inl e
  · exact Or.inr e
  · exact absurd e (y a (r ea) b (r eb))
  · exact absurd e (z a ea b eb)

private theorem common {B C D : Graph} {S : Finset V} {v w : V}
    (hg : StructureInput) (hb : large B) (hc : large C) (hd : large D)
    (hs : #S = 9) (h : ∀ a ∈ S, ∀ b ∈ S, hole v w a b ∨ B a b ∨ C a b ∨ D a b) :
    ∃ z, B v z ∧ B w z := by
  obtain ⟨X,hx⟩ := local_chart hg hs hb
  obtain ⟨Y,hy⟩ := local_chart hg hs hc
  obtain ⟨Z',hz⟩ := local_chart hg hs hd
  have h' (a) (ea : a ∈ S) (b) (eb : b ∈ S) :
      hole v w a b ∨ B a b ∨ contact (Y a) (Y b) ∨ contact (Z' a) (Z' b) := by
    exact (h a ea b eb).imp_right (Or.imp_right (Or.imp (hy a ea b eb) (hz a ea b eb)))
  rcases small_other (X:=X) (Y:=Y) (Z':=Z') (v:=v) (w:=w) hs
      (fun a ea b eb => (h' a ea b eb).imp_right (Or.imp_left (hx a ea b eb))) with m|m
  · exact single hs hb m h'
  · exact single (Z':=Y) hs hb m fun a ea b eb =>
      (h' a ea b eb).imp_right (Or.imp_right Or.symm)

private def zone (i j : Z) : Prop :=
  j = i ∨ j = i+1 ∨ j = i+3 ∨ j = i+5 ∨ j = i+7

set_option maxHeartbeats 1800000 in
private theorem meet {A B C D : Graph} {X : V → Z} {i : Z} {v w : V}
    (hg : StructureInput) (h : covers A B C D)
    (ha : small A) (hb : large B) (hc : large C) (hd : large D)
    (hx : ∀ a b, A a b → contact (X a) (X b))
    (hv : ∀ a, X a = i → a = v) (hw : ∀ b, X b = i+1 → b = w) :
    ∃ z, B v z ∧ B w z := by
  have out : ∀ i j k : Z, ¬zone i j → ¬zone i k → ¬ contact j k := by
    unfold zone contact
    decide +kernel
  have inside : ∀ i j k : Z, zone i j → zone i k → contact j k →
      (j = i ∧ k = i+1) ∨ (k = i ∧ j = i+1) := by
    unfold zone contact
    decide +kernel
  let P (a : V) := zone i (X a)
  have size := ha (univ.filter fun a => ¬P a) (by
    intro a ea b eb e
    exact out i _ _ (mem_filter.mp ea).2 (mem_filter.mp eb).2 (hx a b e))
  have u := card_filter_add_card_filter_not (s:=univ) P
  rw [card_fin] at u
  obtain ⟨S,t,hs⟩ := exists_subset_card_eq (s:=univ.filter P) (show 9 ≤ _ by omega)
  apply common hg hb hc hd hs
  intro a ea b eb
  by_cases ne : a = b
  · exact Or.inl (Or.inl ne)
  rcases h a b ne with e|e
  · rcases inside i _ _ (mem_filter.mp (t ea)).2 (mem_filter.mp (t eb)).2 (hx _ _ e) with
      ⟨xa,xb⟩|⟨xb,xa⟩
    · exact Or.inl (Or.inr (Or.inl ⟨hv a xa, hw b xb⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨hw a xa, hv b xb⟩))
  · exact Or.inr e

private theorem one {X : V → Z} {i : Z} (h : mult X i = 1) :
    ∃ a, X a = i ∧ ∀ b, X b = i → b = a := by
  obtain ⟨a,e⟩ := card_eq_one.mp h
  refine ⟨a,(mem_filter.mp (e.symm ▸ mem_singleton_self a :
    a ∈ univ.filter fun v => X v = i)).2, ?_⟩
  intro b hb
  have he : b ∈ univ.filter fun v => X v = i := mem_filter.mpr ⟨mem_univ _,hb⟩
  rw [e] at he
  exact mem_singleton.mp he


/-- Bipartiteness tested one five-set at a time. -/
private def five (E : Graph) : Prop :=
  ∀ T : Finset V, #T ≤ 5 → ∃ g : V → Prop,
    ∀ a ∈ T, ∀ b ∈ T, E a b → ¬ (g a ↔ g b)

private def flex (E : Graph) (u v : V) : Graph :=
  fun a b => E a b ∨ (a = v ∧ E u b) ∨ (b = v ∧ E a u)

/-- The labels of u,v agree in any bipartition containing their common
neighbour. Hence one extra representative preserves the five-set property. -/
private theorem flex_five {E : Graph} {u v z : V}
    (hg : StructureInput) (he : large E) (hu : E u z) (hv : E v z) :
    five (flex E u v) := by
  intro T ht
  let S := insert u (insert v (insert z T))
  have vs : #S < 9 := by
    have p := card_insert_le z T
    have q := card_insert_le v (insert z T)
    have r := card_insert_le u (insert v (insert z T))
    unfold S
    omega
  obtain ⟨R,s,_,hr⟩ := exists_subsuperset_card_eq (subset_univ S)
    (le_of_lt vs) (by simp)
  obtain ⟨X,hx⟩ := local_chart hg hr he
  have sl : #(S.image X) < 9 := card_image_le.trans_lt vs
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card
    (s:=S.image X) (t:=(univ : Finset Z)) (by simpa only [card_fin] using sl)
  let p (i j : Z) := j ∈ ({i+1,i+3,i+5,i+7} : Finset Z)
  have proj : ∀ i j k : Z, j ≠ i → k ≠ i → contact j k → ¬(p i j ↔ p i k) := by
    unfold contact p
    decide +kernel
  let g (a : V) := p i (X a)
  have t : T ⊆ S := by intro a m; simp [S,m]
  have ne (x) (m : x ∈ S) : X x ≠ i := fun e => hi (mem_image.mpr ⟨x,m,e⟩)
  have ok (a) (ma : a ∈ S) (b) (mb : b ∈ S) (e : E a b) : ¬ (g a ↔ g b) :=
    proj i _ _ (ne _ ma) (ne _ mb) (hx a (s ma) b (s mb) e)
  have uv : g u ↔ g v := by
    have p₁ := ok u (by simp [S]) z (by simp [S]) hu
    have p₂ := ok v (by simp [S]) z (by simp [S]) hv
    tauto
  refine ⟨g,?_⟩
  intro a ma b mb h
  rcases h with e|⟨rfl,e⟩|⟨rfl,e⟩
  · exact ok a (t ma) b (t mb) e
  · exact fun h' => ok u (by simp [S]) b (t mb) e (uv.trans h')
  · exact fun h' => ok a (t ma) u (by simp [S]) e (h'.trans uv.symm)

set_option maxHeartbeats 900000 in
private theorem five_hole {E F : Graph} {v w : V} {S : Finset V}
    (he : five E) (hf : five F) (hs : #S = 5)
    (h : ∀ a ∈ S, ∀ b ∈ S, hole v w a b ∨ E a b ∨ F a b) :
    ∃ z ∈ S, E v z ∧ E w z := by
  obtain ⟨f,cf⟩ := hf S hs.le
  obtain ⟨g,cg⟩ := he S hs.le
  have ex : ∃ T ⊆ S, #T = 3 ∧ ∀ a ∈ T, ∀ b ∈ T, ¬ F a b := by
    have ht := card_filter_add_card_filter_not (s:=S) f
    by_cases ha : 3 ≤ #(S.filter f)
    · obtain ⟨T,hT,ct⟩ := exists_subset_card_eq ha
      refine ⟨T,Subset.trans hT (filter_subset _ _),ct,?_⟩
      intro a ma b mb e
      rcases mem_filter.mp (hT ma) with ⟨sa,xa⟩
      rcases mem_filter.mp (hT mb) with ⟨sb,xb⟩
      exact cf a sa b sb e (iff_of_true xa xb)
    · have hb : 3 ≤ #(S.filter fun a => ¬ f a) := by omega
      obtain ⟨T,hT,ct⟩ := exists_subset_card_eq hb
      refine ⟨T,Subset.trans hT (filter_subset _ _),ct,?_⟩
      intro a ma b mb e
      rcases mem_filter.mp (hT ma) with ⟨sa,xa⟩
      rcases mem_filter.mp (hT mb) with ⟨sb,xb⟩
      exact cf a sa b sb e (iff_of_false xa xb)
  obtain ⟨T,st,ct,m⟩ := ex
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp ct
  have ma := st (show a ∈ ({a,b,c} : Finset V) by simp)
  have mb := st (show b ∈ ({a,b,c} : Finset V) by simp)
  have mc := st (show c ∈ ({a,b,c} : Finset V) by simp)
  have h1 := h a ma b mb
  have h2 := h b mb c mc
  have h3 := h c mc a ma
  have m1 := m a (by simp) b (by simp)
  have m2 := m b (by simp) c (by simp)
  have m3 := m c (by simp) a (by simp)
  have n1 := h b mb a ma
  have n2 := h c mc b mb
  have n3 := h a ma c mc
  have r1 := m b (by simp) a (by simp)
  have r2 := m c (by simp) b (by simp)
  have r3 := m a (by simp) c (by simp)
  have nt : ¬(E a b ∧ E b c ∧ E c a) := by
    rintro ⟨e,x,y⟩
    have u := cg a ma b mb e
    have i := cg b mb c mc x
    have j := cg c mc a ma y
    exact (show ∀ A B C : Prop, ¬ (A ↔ B) → ¬ (B ↔ C) → ¬ (C ↔ A) → False by
      intro A B C h₁ h₂ h₃; grind) _ _ _ u i j
  suffices E v a ∧ E w a ∨ E v b ∧ E w b ∨ E v c ∧ E w c by
    rcases this with p | p | p
    · exact ⟨a,ma,p⟩
    · exact ⟨b,mb,p⟩
    · exact ⟨c,mc,p⟩
  clear * - h1 h2 h3 m1 m2 m3 n1 n2 n3 r1 r2 r3 nt ab ac bc
  unfold hole at *
  grind (splits := 20)

private theorem no_five {E : Graph} {a b c d e : V}
    (h : five E) (x : E a b) (y : E c b) (z : E c d) (u : E e d) (v : E a e) : False := by
  let T := ({a,b,c,d,e} : Finset V)
  have ht : #T ≤ 5 := by
    unfold T
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ
       ((card_insert_le _ _).trans (by simp)))))))
  obtain ⟨p,hp⟩ := h T ht
  have h1 := hp a (by simp [T]) b (by simp [T]) x
  have h2 := hp c (by simp [T]) b (by simp [T]) y
  have h3 := hp c (by simp [T]) d (by simp [T]) z
  have h4 := hp e (by simp [T]) d (by simp [T]) u
  have h5 := hp a (by simp [T]) e (by simp [T]) v
  grind

/- A chart on nine vertices cannot coexist with two colours that are
bipartite on every five-subset. -/
set_option maxHeartbeats 1600000 in
private theorem no_nine {E F : Graph} {S : Finset V} {X : V → Z}
    (he : five E) (hf : five F) (hs : #S = 9)
    (g : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → contact (X a) (X b) ∨ E a b ∨ F a b) :
    False := by
  have inj : Set.InjOn X ↑S := by
    rw [← card_image_iff]
    by_contra ne
    obtain ⟨T,ts,ht,t⟩ := lost X (S:=S) (q:=4) (by omega)
      (by have : #(S.image X) ≤ #S := card_image_le; omega)
    obtain ⟨l,hl⟩ := he T ht.le
    obtain ⟨r,hr⟩ := hf T ht.le
    let bit (a : V) := (decide (l a), decide (r a))
    have hi : Set.InjOn bit ↑T := by
      intro a ma b mb e
      by_contra neq
      have hu : l a ↔ l b := by simpa [bit] using congrArg Prod.fst e
      have hv : r a ↔ r b := by simpa [bit] using congrArg Prod.snd e
      rcases g a (ts ma) b (ts mb) neq with h|h|h
      · exact t a ma b mb h
      · exact hl a ma b mb h hu
      · exact hr a ma b mb h hv
    have q := card_le_card_of_injOn (s:=T) (t:=(univ : Finset (Bool × Bool)))
      bit (fun _ _ => mem_univ _) hi
    rw [ht] at q
    exact (show ¬ 5 ≤ #(univ : Finset (Bool × Bool)) by decide +kernel) q
  have full : S.image X = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [card_image_iff.mpr inj, hs, card_fin])
  have ex (i : Z) : ∃ u ∈ S, X u = i := mem_image.mp (full.symm ▸ mem_univ i)
  obtain ⟨a,ma,xa⟩ := ex 0
  obtain ⟨b,mb,xb⟩ := ex 1
  obtain ⟨c,mc,xc⟩ := ex 2
  have adj (i : Z) (x y : V) (xi : X x = i) (yi : X y = i+1)
      {G H : Graph} (hG : five G) (hH : five H)
      (f : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → contact (X v) (X w) ∨ G v w ∨ H v w)
      (mx : x ∈ S) (my : y ∈ S) : ∃ p, G x p ∧ G y p := by
    let T := S.filter fun a => zone i (X a)
    have hT : #T = 5 := by
      have t : T.image X = univ.filter (zone i) := by
        ext k
        constructor
        · intro mk
          obtain ⟨u,mu,rfl⟩ := mem_image.mp mk
          exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp mu).2⟩
        · intro mk
          obtain ⟨u,mu,rfl⟩ := ex k
          exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mu,(mem_filter.mp mk).2⟩,rfl⟩
      rw [← card_image_iff.mpr (inj.mono (show (↑T : Set V) ⊆ ↑S from
        fun _ h' => (mem_filter.mp h').1)),t]
      rw [show univ.filter (zone i) = {i,i+1,i+3,i+5,i+7} by
        ext j
        simp only [mem_filter,mem_univ,true_and,zone,mem_insert,mem_singleton]]
      exact (show ∀ i : Z, #({i,i+1,i+3,i+5,i+7} : Finset Z) = 5 by decide +kernel) i
    obtain ⟨p,_,ep⟩ := five_hole (v:=x) (w:=y) hG hH hT (by
      intro u mu v mv
      obtain ⟨us,uz⟩ := mem_filter.mp mu
      obtain ⟨vs,vz⟩ := mem_filter.mp mv
      by_cases q : u = v
      · exact Or.inl (Or.inl q)
      rcases f u us v vs q with h|h
      · have inside : ∀ i j k : Z, zone i j → zone i k → contact j k →
            (j = i ∧ k = i+1) ∨ (k = i ∧ j = i+1) := by
          unfold zone contact
          decide +kernel
        rcases inside i _ _ uz vz h with ⟨a₁,a₂⟩|⟨a₂,a₁⟩
        · exact Or.inl (Or.inr (Or.inl
            ⟨inj us mx (a₁.trans xi.symm),inj vs my (a₂.trans yi.symm)⟩))
        · exact Or.inl (Or.inr (Or.inr
            ⟨inj us my (a₁.trans yi.symm),inj vs mx (a₂.trans xi.symm)⟩))
      · exact Or.inr h)
    exact ⟨p,ep⟩
  have ne : a ≠ c := by rintro rfl; rw [xa] at xc; contradiction
  rcases g a ma c mc ne with e|e|e
  · rw [xa,xc] at e
    exact (show ¬contact 0 2 by unfold contact; decide +kernel) e
  · obtain ⟨p,x,y⟩ := adj 0 a b xa xb he hf g ma mb
    obtain ⟨q,z,u⟩ := adj 1 b c xb xc he hf g mb mc
    exact no_five he x y z u e
  · have r := fun v hv w hw ne' => (g v hv w hw ne').imp_right Or.symm
    obtain ⟨p,x,y⟩ := adj 0 a b xa xb hf he r ma mb
    obtain ⟨q,z,u⟩ := adj 1 b c xb xc hf he r mb mc
    exact no_five hf x y z u e

private def side (i j : Z) : Prop :=
  j = i+1 ∨ j = i+2 ∨ j = i+4 ∨ j = i+6 ∨ j = i+8

set_option maxHeartbeats 2200000 in
private theorem alone {A B C D : Graph} {X : V → Z} {i : Z} {u v : V}
    (hg : StructureInput) (h : covers A B C D)
    (ha : small A) (hb : large B) (hc : large C) (hd : large D)
    (hx : ∀ a b, A a b → contact (X a) (X b))
    (hu : ∀ a, X a = i → a = u) (hv : ∀ b, X b = i+1 → b = v) (xu : X u = i) :
    ∃ w, X w = i+2 ∧ B u w ∧ ¬C u w ∧ ¬D u w := by
  have hC : covers A C B D := by
    intro a b ne
    have := h a b ne
    tauto
  have hD : covers A D B C := by
    intro a b ne
    have := h a b ne
    tauto
  obtain ⟨p,up,vp⟩ := meet hg hC ha hc hb hd hx hu hv
  obtain ⟨q,uq,vq⟩ := meet hg hD ha hd hb hc hx hu hv
  have out : ∀ i j k : Z, ¬side i j → ¬side i k → ¬ contact j k := by
    unfold side contact
    decide +kernel
  have inside : ∀ i j k : Z, side i j → side i k → contact j k →
      (j = i+1 ∧ k = i+2) ∨ (k = i+1 ∧ j = i+2) := by
    unfold side contact
    decide +kernel
  let P (a : V) := side i (X a)
  have size := ha (univ.filter fun a => ¬P a) (by
    intro a ea b eb e
    exact out i _ _ (mem_filter.mp ea).2 (mem_filter.mp eb).2 (hx a b e))
  have ct := card_filter_add_card_filter_not (s:=univ) P
  rw [card_fin] at ct
  obtain ⟨S,t,hs⟩ := exists_subset_card_eq (s:=univ.filter P) (show 9 ≤ _ by omega)
  obtain ⟨Y,hy⟩ := local_chart hg hs hb
  by_contra no
  have other (a : V) (xa : X a = i+2) : C u a ∨ D u a := by
    have ne : u ≠ a := by
      intro eq
      rw [eq,xa] at xu
      exact (show ∀ j : Z, j+2 ≠ j by decide +kernel) i xu
    rcases h u a ne with e|e|e
    · have z := hx _ _ e
      rw [xu,xa] at z
      exact (show ∀ j : Z, ¬ contact j (j+2) by unfold contact; decide +kernel) i z |>.elim
    · by_contra! nn
      exact no ⟨a,xa,e,nn⟩
    · exact e
  apply no_nine (X:=Y) (flex_five hg hc up vp) (flex_five hg hd uq vq) hs
  intro a ea b eb ne
  rcases h _ _ ne with e|e|e|e
  · rcases inside i _ _ (mem_filter.mp (t ea)).2 (mem_filter.mp (t eb)).2 (hx _ _ e) with
      ⟨xa,xb⟩|⟨xb,xa⟩
    · rcases other b xb with f|f
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hv a xa,f⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hv a xa,f⟩)))
    · rcases other a xa with f|f
      · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨hv b xb,hc.1 _ _ f⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hv b xb,hd.1 _ _ f⟩)))
  · exact Or.inl (hy a ea b eb e)
  · exact Or.inr (Or.inl (Or.inl e))
  · exact Or.inr (Or.inr (Or.inl e))

def clean2 (X : V → Z) : Prop :=
  ∀ i : Z, mult X i = 1 → mult X (i+1) = 1 → 3 ≤ mult X (i+2)

/-- Adjacent singleton fibres force three distinct, uniquely coloured
witnesses in the following fibre. -/
theorem switch2 {A B C D : Graph} {X : V → Z}
    (hg : StructureInput) (hc : covers A B C D) (ha : small A)
    (hB : large B) (hC : large C) (hD : large D)
    (hx : ∀ v w, A v w → contact (X v) (X w)) : clean2 X := by
  intro i m n
  obtain ⟨u,xu,hu⟩ := one m
  obtain ⟨v,_,hv⟩ := one n
  have c' : covers A C B D := by
    intro a b ne
    have := hc a b ne
    tauto
  have d' : covers A D B C := by
    intro a b ne
    have := hc a b ne
    tauto
  obtain ⟨b,xb,ub,bc,bd⟩ := alone hg hc ha hB hC hD hx hu hv xu
  obtain ⟨c,xc,uc,_,cd⟩ := alone hg c' ha hC hB hD hx hu hv xu
  obtain ⟨d,xd,ud,_⟩ := alone hg d' ha hD hB hC hx hu hv xu
  have ne1 : b ≠ c := by rintro rfl; exact bc uc
  have ne2 : b ≠ d := by rintro rfl; exact bd ud
  have ne3 : c ≠ d := by rintro rfl; exact cd ud
  have sub : ({b,c,d} : Finset V) ⊆ univ.filter (fun y => X y = i+2) := by
    intro a ma
    simp only [mem_insert,mem_singleton] at ma
    rcases ma with rfl|rfl|rfl <;> simp [xb,xc,xd]
  have h := card_le_card sub
  rw [show #({b,c,d} : Finset V) = 3 from card_eq_three.mpr ⟨b,c,d,ne1,ne2,ne3,rfl⟩] at h
  exact h

#print axioms switch2
end FourColours

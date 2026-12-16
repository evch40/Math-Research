import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
/-!
An elementary calculation of the independence number of the third
strong power of the complement of the seven-cycle. The large
five-coordinate enumerations are not assumed or formalized here.
-/
open Finset
namespace Triple
abbrev Row := Fin 9
abbrev Letter := Fin 7
abbrev Axis := Fin 3
abbrev Col := Row → Letter
abbrev Code := Axis → Col

/-- The separating pairs, i.e. nonedges of the antihole. -/
def adj (x y : Letter) : Prop := x + 1 = y ∨ y + 1 = x
instance (x y : Letter) : Decidable (adj x y) := by unfold adj; infer_instance

/-- Three-letter windows contain no separating pair. -/
def win (t x : Letter) : Prop := x = t ∨ x = t+2 ∨ x = t+4
instance (t x : Letter) : Decidable (win t x) := by unfold win; infer_instance

def Good (C : Code) : Prop := ∀ x y, x ≠ y → ∃ i, adj (C i x) (C i y)
def occ (c : Col) (t : Letter) := #{x | c x = t}
def wc (s : Finset Row) (c : Col) (t : Letter) := #{x ∈ s | win t (c x)}

lemma adj_sym (x y : Letter) : adj x y → adj y x := Or.symm

lemma noTriangle : ∀ x y z : Letter, adj x y → adj y z → ¬adj x z := by decide +kernel
lemma winConflict : ∀ t x y, win t x → win t y → ¬adj x y := by decide +kernel

lemma cap_one (s : Finset Row) (c : Col)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → adj (c x) (c y)) :
    #s ≤ 2 := by
  by_cases e : 0 < #s
  · obtain ⟨x,hx⟩ := card_pos.mp e
    have h' : #(s.erase x) ≤ 1 := by
      refine card_le_one.mpr ?_
      intro y hy z hz
      obtain ⟨hyx,hys⟩ := mem_erase.mp hy
      obtain ⟨hzx,hzs⟩ := mem_erase.mp hz
      by_contra ne
      exact noTriangle (c y) (c x) (c z) (h y hys x hx hyx)
        (h x hx z hzs (Ne.symm hzx)) (h y hys z hzs ne)
    have := card_erase_add_one hx
    omega
  · omega

lemma wc_sum (s : Finset Row) (c : Col) :
    ∑ t : Letter, wc s c t = #s * 3 := by
  have local_count : ∀ a : Letter, (∑ t : Letter, if win t a then 1 else 0 : ℕ) = 3 :=
    by decide +kernel
  simp only [wc, card_filter]
  rw [sum_comm]
  simp only [local_count, sum_const, Nat.nsmul_eq_mul]

lemma cap_two (s : Finset Row) (b c : Col)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → adj (b x) (b y) ∨ adj (c x) (c y)) :
    #s ≤ 4 := by
  have hw (t : Letter) : wc s b t ≤ 2 := by
    apply cap_one _ c
    intro x hx y hy ne
    obtain ⟨hs,ht⟩ := mem_filter.mp hx
    obtain ⟨hu,hv⟩ := mem_filter.mp hy
    exact (h x hs y hu ne).resolve_left (winConflict _ _ _ ht hv)
  have hle := sum_le_sum (s := (univ : Finset Letter)) (fun t _ => hw t)
  rw [wc_sum, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at hle
  omega

lemma cap_window (C : Code) (h : Good C) (i : Axis) (t : Letter) :
    wc univ (C i) t ≤ 4 := by
  apply cap_two _ (C (i+1)) (C (i+2))
  intro x hx y hy ne
  obtain ⟨j,hj⟩ := h x y ne
  have cases3 : ∀ i j : Axis, j=i ∨ j=i+1 ∨ j=i+2 := by decide
  rcases cases3 i j with e|e|e
  · subst j
    exact False.elim (winConflict _ _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2 hj)
  · exact Or.inl (e ▸ hj)
  · exact Or.inr (e ▸ hj)

/-- Translate a deficient window to the one starting at 2. -/
def shift (t x : Letter) := x - t + 2
lemma shift_adj : ∀ t x y, adj x y → adj (shift t x) (shift t y) := by decide +kernel
lemma shift_win : ∀ t x, win 2 (shift t x) ↔ win t x := by decide +kernel

lemma normalize (C : Code) (h : Good C) :
    ∃ D : Code, Good D ∧ ∀ i, wc univ (D i) 2 < 4 := by
  have pick (i : Axis) : ∃ t : Letter, wc univ (C i) t < 4 := by
    have hlt : (∑ t : Letter, wc univ (C i) t) < ∑ _ : Letter, (4 : ℕ) := by
      rw [wc_sum, sum_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin,
          Nat.nsmul_eq_mul]
      decide
    obtain ⟨t,_,p⟩ := exists_lt_of_sum_lt hlt
    exact ⟨t,p⟩
  choose t ht using pick
  refine ⟨fun i x => shift (t i) (C i x), ?_, ?_⟩
  · intro x y ne
    obtain ⟨i,hi⟩ := h _ _ ne
    exact ⟨i,shift_adj _ _ _ hi⟩
  · intro i
    simpa only [wc, shift_win] using ht i

lemma occ_sum (c : Col) : ∑ t : Letter, occ c t = 9 := by
  simp only [occ, card_filter]
  rw [sum_comm]
  simp [Row]

lemma wc_eq (c : Col) (t : Letter) :
    wc univ c t = occ c t + occ c (t+2) + occ c (t+4) := by
  have e : ∀ a t : Letter, (if win t a then 1 else 0 : ℕ) =
      (if a=t then 1 else 0) + (if a=t+2 then 1 else 0) +
        (if a=t+4 then 1 else 0) := by decide +kernel
  simp only [wc,occ,card_filter,e,sum_add_distrib]

def Profile (c : Col) : Prop := ∀ t : Letter, occ c t = if t.val < 2 then 2 else 1

lemma profile (C : Code) (h : Good C) (i : Axis) (e : wc univ (C i) 2 < 4) :
    Profile (C i) := by
  let p := occ (C i)
  have sum : p 0 + (p 1 + (p 2 + (p 3 + (p 4 + (p 5 + (p 6 + 0)))))) = 9 := by
    have := occ_sum (C i)
    simp only [Letter,Fin.sum_univ_succ,Finset.sum_empty,Finset.univ_eq_empty] at this
    exact this
  have bound (t : Letter) := cap_window C h i t
  simp only [wc_eq] at e bound
  change p 2 + p 4 + p 6 < 4 at e
  have h0 : p 0 + p 2 + p 4 ≤ 4 := bound 0
  have h1 : p 1 + p 3 + p 5 ≤ 4 := bound 1
  have h3 : p 3 + p 5 + p 0 ≤ 4 := bound 3
  have h4 : p 4 + p 6 + p 1 ≤ 4 := bound 4
  have h5 : p 5 + p 0 + p 2 ≤ 4 := bound 5
  have h6 : p 6 + p 1 + p 3 ≤ 4 := bound 6
  intro t
  have hcases : ∀ t : Letter, t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 := by decide
  change p t = _
  rcases hcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp +decide only [ite_true,ite_false] <;> omega

/-- Low-degree letter classes. -/
def low (x : Letter) : Prop := x=3 ∨ x=4 ∨ x=5
instance (x : Letter) : Decidable (low x) := by unfold low; infer_instance

def ind (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

lemma profile_sum {c : Col} (h : Profile c) (f : Letter → ℕ) :
    (∑ x, f (c x)) = ∑ t : Letter, (if t.val < 2 then 2 else 1 : ℕ) * f t := by
  rw [← sum_fiberwise univ c (fun x => f (c x))]
  apply sum_congr rfl
  intro t _
  calc
    (∑ x with c x = t, f (c x)) = ∑ x with c x = t, f t :=
      sum_congr rfl fun _ hx => congrArg f (mem_filter.mp hx).2
    _ = (if t.val < 2 then 2 else 1 : ℕ) * f t := by
      rw [sum_const, Nat.nsmul_eq_mul, ← h t]
      rfl

lemma degree {c : Col} (h : Profile c) (x : Row) :
    (∑ y, ind (adj (c x) (c y))) + ind (low (c x)) = 3 := by
  rw [profile_sum h (fun t => ind (adj (c x) t))]
  have e : ∀ u : Letter,
      (∑ t : Letter, (if t.val < 2 then 2 else 1 : ℕ) * ind (adj u t)) + ind (low u) = 3 :=
    by decide +kernel
  exact e _

lemma degree_total {C : Code} (p : ∀ i, Profile (C i)) (x : Row) :
    (∑ i, ∑ y, ind (adj (C i x) (C i y))) + (∑ i, ind (low (C i x))) = 9 := by
  rw [← sum_add_distrib]
  simp only [degree (p _),sum_const, card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]

lemma low_total {C : Code} (p : ∀ i, Profile (C i)) :
    (∑ x, ∑ i, ind (low (C i x))) = 9 := by
  rw [sum_comm]
  have e (i : Axis) : (∑ x, ind (low (C i x))) = 3 := by
    rw [profile_sum (p i) (fun t => ind (low t))]
    decide +kernel
  simp only [e,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]

lemma uniq_of_sum {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p]
    (h : ∑ x, ind (p x) = 1) : ∃! x, p x := by
  have ec : #{x | p x} = 1 := by rw [card_filter]; exact h
  obtain ⟨a,ha⟩ := card_eq_one.mp ec
  have e (b : α) : p b ↔ b=a := by
    have t := mem_filter (s:=univ) (p:=p) (a:=b)
    simpa only [ha,mem_singleton,mem_univ,true_and] using t.symm
  exact ⟨a,(e a).mpr rfl,fun b hb => (e b).mp hb⟩

lemma opposite_count {C : Code} (h : Good C) (x y : Row) :
    ind (x ≠ y) ≤ ∑ i, ind (adj (C i x) (C i y)) := by
  by_cases ne : x ≠ y
  · obtain ⟨i,hi⟩ := h _ _ ne
    have one : ind (x ≠ y) = ind (adj (C i x) (C i y)) := by simp [ind,ne,hi]
    rw [one]
    exact single_le_sum (f:=fun i => ind (adj (C i x) (C i y))) (fun _ _ => Nat.zero_le _) (mem_univ i)
  · simp [ind,ne]

lemma neighbor_count (x : Row) : (∑ y : Row, ind (x ≠ y)) = 8 := by
  have e : ∀ z : Row, (∑ y : Row, ind (z ≠ y)) = 8 := by decide +kernel
  exact e x

lemma uniq_all {C : Code} (h : Good C) (p : ∀ i, Profile (C i)) :
    (∀ x, ∃! i, low (C i x)) ∧ (∀ x y, x ≠ y → ∃! i, adj (C i x) (C i y)) := by
  have hw (x) := degree_total p x
  have hb (x : Row) : (∑ i, ind (low (C i x))) ≤ 1 := by
    have hx := sum_le_sum (s:=univ) (fun y _ => opposite_count h x y)
    rw [neighbor_count,sum_comm] at hx
    have := hw x
    omega
  have he : (∑ x, ∑ i, ind (low (C i x))) = ∑ _x : Row, (1 : ℕ) := by
    rw [low_total p,sum_const,card_univ,Fintype.card_fin]
    rfl
  have ho (x) := (sum_eq_sum_iff_of_le (fun x _ => hb x)).mp he x (mem_univ _)
  constructor
  · exact fun x => uniq_of_sum _ (ho x)
  · intro x y ne
    have eq1 : (∑ z : Row, ind (x ≠ z)) =
        ∑ z, ∑ i, ind (adj (C i x) (C i z)) := by
      rw [neighbor_count,sum_comm]
      have := hw x
      have := ho x
      omega
    have heq := (sum_eq_sum_iff_of_le (fun z _ => opposite_count h x z)).mp eq1 y (mem_univ _)
    exact uniq_of_sum _ (heq.symm.trans (by simp [ind,ne]))

lemma occurrences {c : Col} (h : Profile c) (t : Letter) (ht : 2 ≤ t.val) :
    ∃! x, c x = t := by
  apply uniq_of_sum
  have := h t
  rw [ite_eq_right (Nat.not_lt.mpr ht)] at this
  simpa only [occ,card_filter,ind] using this

lemma outside_pair {c : Col} (h : Profile c) (t : Letter) (ht : t.val < 2)
    {x y : Row} (ne : c x ≠ c y) : ∃ z, c z = t ∧ z ≠ x ∧ z ≠ y := by
  have := h t
  rw [ite_eq_left ht] at this
  have h2 : 1 < #{z | c z = t} := by change 1 < occ c t; omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp h2
  have aeq := (mem_filter.mp ha).2
  have beq := (mem_filter.mp hb).2
  by_cases ax : a = x
  · subst a
    refine ⟨b,beq,Ne.symm hab,?_⟩
    intro by'
    exact ne (aeq.trans (by' ▸ beq.symm))
  by_cases ay : a = y
  · subst a
    refine ⟨b,beq,?_,Ne.symm hab⟩
    intro bx
    subst b
    exact ne (beq.trans aeq.symm)
  exact ⟨a,aeq,ax,ay⟩

lemma irref : ∀ a, ¬adj a a := by decide
lemma low_ends : ∀ a b, low a → low b → a ≠ b → ¬adj a b →
    (a=3 ∧ b=5) ∨ (a=5 ∧ b=3) := by decide +kernel

/-- Within a low triple, only the pair 3,5 can have an edge of another color. -/
lemma inner {C : Code} (p : ∀ i, Profile (C i))
    (uniq : ∀ x y, x ≠ y → ∃! i, adj (C i x) (C i y))
    {i j : Axis} (hne : i ≠ j) {x y : Row} (hx : low (C i x)) (hy : low (C i y))
    (hj : adj (C j x) (C j y))
    {r s : Row} (hr : C i r = 3) (hs : C i s = 5) :
    (x = r ∧ y = s) ∨ (x = s ∧ y = r) := by
  have xy : x ≠ y := by
    intro eq
    subst y
    exact irref _ hj
  have hi : ¬adj (C i x) (C i y) := fun ha => hne ((uniq _ _ xy).unique ha hj)
  have ne : C i x ≠ C i y := by
    intro eq
    have h2 : 2 ≤ (C i x).val := (by decide : ∀ a : Letter, low a → 2 ≤ a.val) _ hx
    exact xy ((occurrences (p _) _ h2).unique rfl eq.symm)
  have h3 := occurrences (p i) 3 (by decide)
  have h5 := occurrences (p i) 5 (by decide)
  rcases low_ends _ _ hx hy ne hi with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨h3.unique a hr,h5.unique b hs⟩
  · exact Or.inr ⟨h5.unique a hs,h3.unique b hr⟩

lemma singleton_color : ∀ φ : Axis → Axis, (∀ i, φ i ≠ i) →
    ∃ i, ∀ k, φ k = φ i → k = i := by decide +kernel

lemma third_color : ∀ i j k l : Axis, i ≠ j → k ≠ i → k ≠ j → l ≠ i → l ≠ j → k=l :=
  by decide +kernel

lemma high_path : ∀ x y : Letter, ¬low x → ¬low y → adj x y →
    (adj x 1 ∧ adj y 0) ∨ (adj x 0 ∧ adj y 1) := by decide +kernel

/-- The six high vertices carry a K₃,₃ with a single missing edge.
The other two low triples cannot cut all but just one edge. -/
lemma parity_obstruction {C : Code} (h : Good C) (p : ∀ i, Profile (C i)) : False := by
  obtain ⟨owners,colors⟩ := uniq_all h p
  choose r hr using (fun i => (occurrences (p i) 3 (by decide)).exists)
  choose s hs using (fun i => (occurrences (p i) 5 (by decide)).exists)
  have disj (i : Axis) : r i ≠ s i := by
    intro e
    have := hr i
    rw [e,hs i] at this
    exact (by decide : (5 : Letter) ≠ 3) this
  choose φ hφ using fun i => h _ _ (disj i)
  have nf (i) : φ i ≠ i := by
    intro e
    have hi := hφ i
    rw [e,hr i,hs i] at hi
    exact (by decide : ¬adj 3 5) hi
  obtain ⟨i,hi⟩ := singleton_color φ nf
  let j := φ i
  have ij : i ≠ j := Ne.symm (nf i)
  have rlow : low (C i (r i)) := by rw [hr i]; decide
  have slow : low (C i (s i)) := by rw [hs i]; decide
  have rhi : ¬low (C j (r i)) := fun t => ij ((owners _).unique rlow t)
  have shi : ¬low (C j (s i)) := fun t => ij ((owners _).unique slow t)
  have edge : adj (C j (r i)) (C j (s i)) := hφ i
  have ne : C j (r i) ≠ C j (s i) := by
    intro e
    rw [e] at edge
    exact irref _ edge
  -- Complete the exceptional edge to a four-cycle through two distinct
  -- high vertices, one labeled 0 and the other labeled 1.
  obtain ⟨a,ha,ar',as'⟩ := outside_pair (p j) 0 (by decide) ne
  obtain ⟨b,hb,br',bs'⟩ := outside_pair (p j) 1 (by decide) ne
  have incident {z} (n1 : z ≠ r i) (n2 : z ≠ s i)
      (hinc : adj (C j (r i)) (C j z) ∨ adj (C j (s i)) (C j z)) :
      ¬low (C i z) := by
    intro hz
    rcases hinc with e|e
    · rcases inner p colors ij rlow hz e (hr i) (hs i) with ⟨_,h'⟩|⟨_,h'⟩
      · exact n2 h'
      · exact n1 h'
    · rcases inner p colors ij slow hz e (hr i) (hs i) with ⟨_,h'⟩|⟨_,h'⟩
      · exact n2 h'
      · exact n1 h'
  have path := high_path _ _ rhi shi edge
  have aout : ¬low (C i a) := by
    apply incident ar' as'
    rw [ha]
    exact path.elim (fun u => Or.inr u.2) (fun u => Or.inl u.1)
  have bout : ¬low (C i b) := by
    apply incident br' bs'
    rw [hb]
    exact path.elim (fun u => Or.inl u.1) (fun u => Or.inr u.2)
  obtain ⟨k,hk⟩ := (owners a).exists
  obtain ⟨l,hl⟩ := (owners b).exists
  have ki : k ≠ i := fun e => aout (e ▸ hk)
  have li : l ≠ i := fun e => bout (e ▸ hl)
  have kj : k ≠ j := by
    intro e
    rw [e,ha] at hk
    exact (by decide : ¬low 0) hk
  have lj : l ≠ j := by
    intro e
    rw [e,hb] at hl
    exact (by decide : ¬low 1) hl
  have kl := third_color _ _ _ _ ij ki kj li lj
  subst l
  have ab : adj (C j a) (C j b) := by rw [ha,hb]; decide
  have ek : adj (C j (r k)) (C j (s k)) := by
    rcases inner p colors kj hk hl ab (hr k) (hs k) with ⟨e,f⟩|⟨e,f⟩
    · rw [← e,← f]
      exact ab
    · rw [← e,← f]
      exact adj_sym _ _ ab
  exact ki (hi k ((colors _ _ (disj k)).unique (hφ k) ek))

/-- No nine length-three words over ℤ/7 can separate pairwise. -/
theorem no_nine (C : Code) : ¬Good C := by
  intro h
  obtain ⟨D,hD,e⟩ := normalize C h
  exact parity_obstruction hD (fun i => profile D hD i (e i))

#print axioms no_nine

/-- Independent sets in the strong power are presented by a pairwise
separating list of words. The condition already forces injectivity. -/
def ExistsCode (n : ℕ) : Prop :=
  ∃ f : Fin n → (Fin 3 → Fin 7), ∀ x y, x ≠ y → ∃ i, adj (f x i) (f y i)

def cube (x : Fin 8) (i : Fin 3) : Fin 7 := ⟨(x.val / (2 ^ i.val)) % 2, by omega⟩

theorem three_uses_exact (n : ℕ) : ExistsCode n ↔ n ≤ 8 := by
  constructor
  · rintro ⟨f,hf⟩
    by_contra h
    let g : Fin 9 → Fin n := fun r => ⟨r.val,by omega⟩
    apply no_nine (fun i x => f (g x) i)
    intro x y ne
    exact hf _ _ (fun e => ne (Fin.ext (congrArg (@Fin.val n) e)))
  · intro h
    have wit : ∀ x y : Fin 8, x ≠ y → ∃ i, adj (cube x i) (cube y i) := by decide +kernel
    let g : Fin n → Fin 8 := fun x => ⟨x.val,by omega⟩
    exact ⟨fun x => cube (g x),fun _ _ ne => wit _ _ (fun e => ne (Fin.ext (congrArg (@Fin.val 8) e)))⟩

#print axioms three_uses_exact
end Triple


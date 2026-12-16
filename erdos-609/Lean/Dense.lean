import NineCoreBase
import Outside

/-!
# Short distances in a dense eight-vertex exterior

The measure of a set of ordered pairs is kept as a directed sum;
no edge counts are divided by two.
-/
namespace FourColours
open Finset
open scoped Classical

variable {E : Graph} {S : Finset V} {B : V → Bool}

private noncomputable def arcs (E : Graph) (T U : Finset V) : ℕ := ∑ v ∈ T, #(U.filter (E v))

private theorem flip_arcs (he : large E) (T U : Finset V) :
    arcs E T U = arcs E U T := by
  unfold arcs
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  exact if_congr ⟨he.1 _ _,he.1 _ _⟩ rfl rfl

private theorem split_arcs {P : Finset V} (he : large E) (hp : P ⊆ S) :
    arcs E S S = arcs E P P + 2 * arcs E (S \ P) P + arcs E (S \ P) (S \ P) := by
  have split (U : Finset V) : arcs E (S \ P) U + arcs E P U = arcs E S U :=
    sum_sdiff hp
  have a := split S
  rw [flip_arcs he (S\P) S,flip_arcs he P S,← split P,← split (S\P),
      flip_arcs he P (S\P)] at a
  omega

private theorem arcs_le {T U : Finset V} {m : ℕ} (h : ∀ v ∈ T, #(U.filter (E v)) ≤ m) :
    arcs E T U ≤ #T * m := by
  simpa only [arcs,smul_eq_mul] using sum_le_card_nsmul T (fun v => #(U.filter (E v))) m h

private theorem inside_le (he : large E) (T : Finset V) :
    arcs E T T ≤ #T * (#T-1) := by
  refine arcs_le fun x hx => ?_
  rw [← card_erase_of_mem hx]
  apply card_le_card
  intro y hy
  obtain ⟨a,b⟩ := mem_filter.mp hy
  exact mem_erase.mpr ⟨fun h => he.2.1 _ (h ▸ b),a⟩

private theorem geo {n : ℕ} {v w : V}
    (hm : ∀ t, walk E t v w → n ≤ t) {f : ℕ → V}
    (hf : f 0 = v) (hg : f n = w) (he : ∀ i < n, E (f i) (f (i+1)))
    {i j t : ℕ} (hi : i ≤ n) (hj : j ≤ n) (h : walk E t (f i) (f j)) :
    j ≤ i+t := by
  have a : walk E i v (f i) := ⟨f,hf,rfl,fun k hk => he _ (by omega)⟩
  have b : walk E (n-j) (f j) w := by
    refine ⟨fun k => f (j+k), by simp, ?_, ?_⟩
    · simpa only [Nat.add_sub_of_le hj] using hg
    · intro k hk
      dsimp only
      rw [← Nat.add_assoc]
      exact he _ (by omega)
  have := hm _ (walk_append (walk_append a h) b)
  omega

private theorem triangle_bool {a b c : Bool} (ab : a ≠ b) (ac : a ≠ c) : b = c := by
  revert ab ac
  decide +revert

/-- A geodesic prefix of length five or six leaves two or one other vertices.
Any vertex has at most two neighbors on the prefix, and each endpoint at most one. -/
private theorem path_bound (he : large E) (hs : #S = 8)
    (hb : ∀ v ∈ S, ∀ w ∈ S, E v w → B v ≠ B w) {v w : V} (hw : w ∈ S)
    {n m : ℕ} (hm : ∀ t, walk (outside E S) t v w → n ≤ t)
    (hf : walk (outside E S) n v w) (hp : 0 < m) (hlen : m ≤ n) :
    (∑ x ∈ S, #(S.filter (E x))) ≤ 2*m + 4*(7-m) + (7-m)*(7-m-1) := by
  obtain ⟨f,a,b,e⟩ := hf
  let P := (range (m+1)).image f
  have vf (i : ℕ) (hi : i ≤ m) : f i ∈ S := by
    rcases (le_trans hi hlen).lt_or_eq with h | h
    · exact (e i h).2.1
    · rwa [h,b]
  have inj {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) (h : f i = f j) : i = j := by
    have c := geo hm a b e (hi.trans hlen) (hj.trans hlen) (t:=0) (by rw [h];exact walk_nil _)
    have d := geo hm a b e (hj.trans hlen) (hi.trans hlen) (t:=0) (by rw [h];exact walk_nil _)
    omega
  have get {x : V} (h : x ∈ P) : ∃ i ≤ m, f i = x := by
    obtain ⟨i,hi,r⟩ := mem_image.mp h
    exact ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),r⟩
  have cp : #P = m+1 := by
    rw [show P = (range (m+1)).image f from rfl,card_image_iff.mpr,card_range]
    intro i hi j hj hij
    exact inj (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj)) hij
  have sub : P ⊆ S := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := get hx
    exact vf i hi
  have two {x : V} (hx : x ∈ S) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m)
      (h : E x (f i)) (h' : E x (f j)) (hneq : f i ≠ f j) :
      i+2 = j ∨ j+2 = i := by
    have u := geo hm a b e (hi.trans hlen) (hj.trans hlen)
      (walk_append (walk_step ⟨he.1 _ _ h,vf _ hi,hx⟩) (walk_step ⟨h',hx,vf _ hj⟩))
    have u' := geo hm a b e (hj.trans hlen) (hi.trans hlen)
      (walk_append (walk_step ⟨he.1 _ _ h',vf _ hj,hx⟩) (walk_step ⟨h,hx,vf _ hi⟩))
    have p := triangle_bool (hb _ hx _ (vf _ hi) h) (hb _ hx _ (vf _ hj) h')
    have q : i+1 ≠ j := by
      rintro rfl
      exact hb _ (vf _ hi) _ (vf _ hj) (e _ (by omega)).1 p
    have r : j+1 ≠ i := by
      rintro rfl
      exact hb _ (vf _ hj) _ (vf _ hi) (e _ (by omega)).1 p.symm
    have : i ≠ j := fun hij => hneq (congrArg f hij)
    omega
  have deg (x : V) (hx : x ∈ S) : #(P.filter (E x)) ≤ 2 := by
    by_contra! hc
    obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp hc
    obtain ⟨i',a',rfl⟩ := get (mem_filter.mp hi).1
    obtain ⟨j',b',rfl⟩ := get (mem_filter.mp hj).1
    obtain ⟨k',c',rfl⟩ := get (mem_filter.mp hk).1
    have p := two hx a' b' (mem_filter.mp hi).2 (mem_filter.mp hj).2 hij
    have q := two hx a' c' (mem_filter.mp hi).2 (mem_filter.mp hk).2 hik
    have r := two hx b' c' (mem_filter.mp hj).2 (mem_filter.mp hk).2 hjk
    omega
  have ends (i : ℕ) (hi : i = 0 ∨ i = m) : #(P.filter (E (f i))) ≤ 1 := by
    let j := if i = 0 then 1 else m-1
    suffices (P.filter (E (f i))) ⊆ {f j} by
      exact le_trans (card_le_card this) (by simp)
    intro z hz
    obtain ⟨l,hl,rfl⟩ := get (mem_filter.mp hz).1
    have edge := (mem_filter.mp hz).2
    have u := geo hm a b e (i:=i) (by omega) (hl.trans hlen)
      (walk_step ⟨edge,vf _ (by omega),vf _ hl⟩)
    have v' := geo hm a b e (hl.trans hlen) (j:=i) (by omega)
      (walk_step ⟨he.1 _ _ edge,vf _ hl,vf _ (by omega)⟩)
    have : i ≠ l := by rintro rfl; exact he.2.1 _ edge
    rw [mem_singleton]
    exact congrArg f (by dsimp [j];split <;> omega)
  have zP : f 0 ∈ P := mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩
  have mP : f m ∈ P.erase (f 0) := mem_erase.mpr
    ⟨fun h => (ne_of_gt hp) (inj le_rfl (by omega) h),
      mem_image.mpr ⟨m,mem_range.mpr (by omega),rfl⟩⟩
  have inside : arcs E P P ≤ 2*m := by
    let D (x : V) := #(P.filter (E x))
    have p := sum_erase_add P D zP
    have q := sum_erase_add _ D mP
    have r := sum_le_card_nsmul ((P.erase (f 0)).erase (f m)) D 2
      (fun x hx => deg _ (sub (mem_erase.mp (mem_erase.mp hx).2).2))
    rw [card_erase_of_mem mP,card_erase_of_mem zP,cp,smul_eq_mul] at r
    change ∑ x ∈ (P.erase (f 0)).erase (f m), D x ≤ (m+1-1-1)*2 at r
    have h₀ : D (f 0) ≤ 1 := ends 0 (Or.inl rfl)
    have hₘ : D (f m) ≤ 1 := ends m (Or.inr rfl)
    change ∑ x ∈ P, D x ≤ 2*m
    omega
  have cross : arcs E (S \ P) P ≤ #(S \ P) * 2 :=
    arcs_le (fun x hx => deg x (mem_sdiff.mp hx).1)
  have rem := inside_le he (S \ P)
  have sz : #(S \ P) = 7-m := by rw [card_sdiff_of_subset sub,hs,cp];omega
  rw [sz] at rem cross
  change arcs E S S ≤ _
  rw [split_arcs he sub]
  omega

/-- Every connected pair in the exterior is joined within five steps;
above twenty directed incidences, four suffice. -/
theorem dense (he : large E) (hs : #S = 8)
    (hb : ∀ v ∈ S, ∀ w ∈ S, E v w → B v ≠ B w)
    (hm : 17 ≤ ∑ v ∈ S, #(S.filter (E v))) {v w : V} {k : ℕ}
    (hv : v ∈ S) (hw : w ∈ S) (h : walk (outside E S) k v w) :
    ∃ n ≤ 5, walk (outside E S) n v w ∧ (21 ≤ ∑ v ∈ S, #(S.filter (E v)) → n ≤ 4) := by
  have hw' : w ∈ S := by
    rcases h with ⟨f,a,b,e⟩
    cases k with
    | zero => rwa [← b,a]
    | succ l => exact hw
  have ex : ∃ t, walk (outside E S) t v w := ⟨k,h⟩
  have opt : ∀ t, walk (outside E S) t v w → Nat.find ex ≤ t := fun _ => Nat.find_min' ex
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex, ?_⟩
  · by_contra! hh
    have := path_bound he hs hb hw' opt (Nat.find_spec ex) (m:=6) (by decide) hh
    omega
  · intro h'
    by_contra! hh
    have := path_bound he hs hb hw' opt (Nat.find_spec ex) (m:=5) (by decide) hh
    omega

private theorem far {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (he : large E) (h : ∀ n, walk (outside E S) n x y → 4 ≤ n) :
    x ≠ y ∧ ∀ v ∈ S, E v x → E v y → False := by
  constructor
  · rintro rfl
    exact (by decide : ¬ 4 ≤ 0) (h _ (walk_nil _))
  · intro v hv a b
    have := h _ (walk_append (walk_step ⟨he.1 _ _ a,hx,hv⟩) (walk_step ⟨b,hv,hy⟩))
    omega

private theorem independent_arcs {P : Finset V} (hsub : P ⊆ S)
    (hb : ∀ v ∈ S, ∀ w ∈ S, E v w → B v ≠ B w)
    (same : ∀ v ∈ P, ∀ w ∈ P, B v = B w) : arcs E P P = 0 := by
  refine sum_eq_zero fun v hv => card_eq_zero.mpr ?_
  ext w
  simp only [mem_filter,notMem_empty,iff_false]
  exact fun h => hb _ (hsub hv) _ (hsub h.1) h.2 (same _ hv _ h.1)

/-- Three vertices on the same shore cannot all be at distance at least four
when there are at least twenty-one directed incidences. -/
theorem no_three (he : large E) (hs : #S = 8)
    (hb : ∀ v ∈ S, ∀ w ∈ S, E v w → B v ≠ B w)
    (hm : 21 ≤ ∑ v ∈ S, #(S.filter (E v))) {x y z : V}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (ha : ∀ n, walk (outside E S) n x y → 4 ≤ n)
    (hb' : ∀ n, walk (outside E S) n y z → 4 ≤ n)
    (hc : ∀ n, walk (outside E S) n z x → 4 ≤ n)
    (hxy : B x = B y) (hyz : B y = B z) : False := by
  obtain ⟨a,p⟩ := far hx hy he ha
  obtain ⟨b,q⟩ := far hy hz he hb'
  obtain ⟨c,r⟩ := far hz hx he hc
  let P := S.filter (fun v => B v = B x)
  let Q := S \ P
  have sub : P ⊆ S := filter_subset _ _
  have sub' : Q ⊆ S := sdiff_subset
  have opp (v : V) (hv : v ∈ Q) : B x ≠ B v :=
    fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨sub' hv,h.symm⟩)
  have iP : arcs E P P = 0 := independent_arcs sub hb
    (fun _ hv _ hw => (mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm)
  have iQ : arcs E Q Q = 0 := independent_arcs sub' hb
    (fun _ hv _ hw => triangle_bool (opp _ hv) (opp _ hw))
  have px : x ∈ P := mem_filter.mpr ⟨hx,rfl⟩
  have py : y ∈ P := mem_filter.mpr ⟨hy,hxy.symm⟩
  have pz : z ∈ P := mem_filter.mpr ⟨hz,(hxy.trans hyz).symm⟩
  let T : Finset V := {x,y,z}
  have tq : #T = 3 := card_eq_three.mpr ⟨x,y,z,a,c.symm,b,rfl⟩
  have tp : T ⊆ P := by
    intro v hv
    simp only [T,mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have pq : arcs E Q P ≤ #Q * (#P-2) := by
    refine arcs_le fun v hv => ?_
    have hh : #((P.filter (E v)) ∩ T) ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨fi,ti⟩ := mem_inter.mp hi
      obtain ⟨fj,tj⟩ := mem_inter.mp hj
      have h₁ := (mem_filter.mp fi).2
      have h₂ := (mem_filter.mp fj).2
      have h₃ := p v (sub' hv)
      have h₄ := q v (sub' hv)
      have h₅ := r v (sub' hv)
      simp only [T,mem_insert,mem_singleton] at ti tj
      rcases ti with rfl | rfl | rfl <;> rcases tj with rfl | rfl | rfl <;> first | rfl | tauto
    have h' := card_union_add_card_inter (P.filter (E v)) T
    have h'' := card_le_card (union_subset (filter_subset (E v) P) tp)
    omega
  have sz : #Q + #P = 8 := (card_sdiff_add_card_eq_card sub).trans hs
  have bf : #Q * (#P - 2) ≤ 9 := by
    have aux : ∀ p q : Fin 9, p.val + q.val = 8 → q.val * (p.val - 2) ≤ 9 := by decide
    exact aux ⟨#P,by omega⟩ ⟨#Q,by omega⟩ (by simp only; omega)
  change 21 ≤ arcs E S S at hm
  have split : arcs E S S = arcs E P P + 2 * arcs E Q P + arcs E Q Q := split_arcs he sub
  omega

#print axioms dense
#print axioms no_three
end FourColours


import Johnson

/-! Exchange paths from a cap of d-subsets to a fixed avoiding set. -/
open Finset
namespace Caps
variable {α : Type*} [DecidableEq α]
variable {V D T U : Finset α} {f : Finset α → Bool} {d b : ℕ}

/-- A move adds a point outside D. If a point of D is available, it must
remove one such point: there are no moves at fixed positive overlap. -/
def Moves (V : Finset α) (d : ℕ) (f : Finset α → Bool) (D : Finset α) (b : ℕ) : Prop :=
  ∀ T ∈ V.powersetCard d, (T ∩ D).card ≤ b →
  ∀ x ∈ T, ∀ y ∈ V \ (T ∪ D), (x ∈ D ∨ Disjoint T D) → f T = f (insert y (T.erase x))

def Cap (V : Finset α) (d : ℕ) (f : Finset α → Bool)
    (D : Finset α) (b : ℕ) (s : Bool) : Prop :=
  ∀ T ∈ V.powersetCard d, (T ∩ D).card ≤ b → f T = s

theorem travel (move : Moves V d f D b) (hu : U ∈ (V \ D).powersetCard d) :
    Cap V d f D b (f U) := by
  obtain ⟨us,uc⟩ := mem_powersetCard.mp hu
  intro T hT hD
  induction e : (T \ U).card using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    obtain ⟨ts,tc⟩ := mem_powersetCard.mp hT
    by_cases hn : n=0
    · have tu := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (e.trans hn))
      rw [eq_of_subset_of_card_le tu (by omega)]
    have ex : ∃ x ∈ T \ U, x ∈ D ∨ Disjoint T D := by
      by_cases ht : Disjoint T D
      · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (T \ U).card by omega)
        exact ⟨x,hx,.inr ht⟩
      obtain ⟨x,xt,xd⟩ := not_disjoint_iff.mp ht
      exact ⟨x,mem_sdiff.mpr ⟨xt,fun z => (mem_sdiff.mp (us z)).2 xd⟩,.inl xd⟩
    obtain ⟨x,hx,huse⟩ := ex
    obtain ⟨xt,xu⟩ := mem_sdiff.mp hx
    have ec := card_sdiff_comm (tc.trans uc.symm)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (U \ T).card by omega)
    obtain ⟨yu,yt⟩ := mem_sdiff.mp hy
    obtain ⟨yv,yd⟩ := mem_sdiff.mp (us yu)
    have hnew : y ∈ V \ (T ∪ D) := mem_sdiff.mpr ⟨yv,by simp [yt,yd]⟩
    have step := move T hT hD x xt y hnew huse
    let S := insert y (T.erase x)
    have ms : S ∈ V.powersetCard d := by
      refine mem_powersetCard.mpr ⟨insert_subset yv (Subset.trans (erase_subset _ _) ts), ?_⟩
      unfold S
      rw [card_insert_of_notMem (by simp [yt]), card_erase_add_one xt, tc]
    have bs : (S ∩ D).card ≤ b := by
      refine Nat.le_trans (card_le_card ?_) hD
      intro z hz
      simp only [S,mem_inter,mem_insert,mem_erase] at hz ⊢
      grind
    have next : S \ U = (T \ U).erase x := by
      ext z
      simp only [S,mem_sdiff,mem_insert,mem_erase]
      grind
    apply step.trans
    refine ih (S \ U).card ?_ S ms bs rfl
    rw [next,card_erase_of_mem hx]
    omega

theorem cap_exists (move : Moves V d f D b) (h : d + D.card ≤ V.card) :
    ∃ s, Cap V d f D b s := by
  have hi := card_le_card (inter_subset_left (s₁:=D) (s₂:=V))
  have hv : d ≤ (V \ D).card := by rw [card_sdiff]; omega
  obtain ⟨U,hu⟩ := powersetCard_nonempty.mpr hv
  exact ⟨_,travel move hu⟩

theorem hit {E : Finset α} (h₁ : d+D.card ≤ V.card)
    (h₂ : d + (D ∪ E).card ≤ V.card + b) :
    ∃ T ∈ V.powersetCard d, (T ∩ D).card=0 ∧ (T ∩ E).card ≤ b := by
  have hv : d ≤ (V \ D).card := by
    have h := card_le_card (inter_subset_left (s₁:=D) (s₂:=V))
    rw [card_sdiff]; omega
  have h₃ : d-b ≤ (V \ (D ∪ E)).card := by
    have h := card_le_card (inter_subset_left (s₁:=D ∪ E) (s₂:=V))
    rw [card_sdiff]; omega
  obtain ⟨S,ss,sc⟩ := exists_subset_card_eq h₃
  have hs : S ⊆ V \ D := by
    intro z hz
    have h := mem_sdiff.mp (ss hz)
    exact mem_sdiff.mpr ⟨h.1,fun z => h.2 (mem_union_left _ z)⟩
  obtain ⟨T,st,ts,tc⟩ := exists_subsuperset_card_eq hs (by omega) hv
  refine ⟨T,mem_powersetCard.mpr ⟨fun _ h => (mem_sdiff.mp (ts h)).1,tc⟩, ?_, ?_⟩
  · apply card_eq_zero.mpr
    ext z
    simp only [mem_inter,notMem_empty,iff_false]
    exact fun h => (mem_sdiff.mp (ts h.1)).2 h.2
  · have sub : T ∩ E ⊆ T \ S := by
      intro z hz
      obtain ⟨zt,ze⟩ := mem_inter.mp hz
      exact mem_sdiff.mpr ⟨zt,fun s => (mem_sdiff.mp (ss s)).2 (mem_union_right _ ze)⟩
    have h := card_le_card sub
    rw [card_sdiff_of_subset st] at h
    omega

theorem agree {E : Finset α} {a : Nat} {u v : Bool} (c : Cap V d f D a u)
    (c' : Cap V d f E b v) (h₁ : d+D.card ≤ V.card)
    (h₂ : d + (D ∪ E).card ≤ V.card+b) : u=v := by
  obtain ⟨T,hT,hD,hE⟩ := hit h₁ h₂
  exact (c T hT (by omega)).symm.trans (c' T hT hE)

/-- If there are no ambiguous sets, we travel freely to any fixed d-set. -/
theorem trivial_caps {e : Nat} (hd : d ≤ V.card)
    (h : Moves V d f ∅ 0) : ∃ s, Exceptions V d e f s := by
  obtain ⟨s,hs⟩ := cap_exists h (by simpa using hd)
  exact ⟨s,fun T ht _ _ he => (he (hs T ht (by simp))).elim⟩

theorem large_moves
    (h : ∀ H ∈ V.powersetCard (d+1), AmbLarge f H → b < (H ∩ D).card) :
    Moves V d f D b := by
  intro T ht hu x hx y hy _
  obtain ⟨yv,ny⟩ := mem_sdiff.mp hy
  have yt : y ∉ T := fun z => ny (mem_union_left _ z)
  have yd : y ∉ D := fun z => ny (mem_union_right _ z)
  obtain ⟨ts,tc⟩ := mem_powersetCard.mp ht
  let H := insert y T
  have mh : H ∈ V.powersetCard (d+1) := mem_powersetCard.mpr
    ⟨insert_subset yv ts, (card_insert_of_notMem yt).trans (by omega)⟩
  by_contra hne
  have xy : x ≠ y := by rintro rfl; exact yt hx
  have ha : AmbLarge f H := by
    refine ⟨y,mem_insert_self _ _,x,mem_insert_of_mem hx,?_⟩
    simpa only [H,erase_insert yt,erase_insert_of_ne xy.symm] using hne
  have heq : H ∩ D = T ∩ D := by
    ext z
    simp only [H,mem_inter,mem_insert]
    grind
  have hh := h H mh ha
  rw [heq] at hh
  omega

theorem large {e : Nat} (_hd : 1 ≤ d) (he : 1 ≤ e) (hed : e < d)
    (hv : 3*d+1 ≤ V.card)
    (h : ∀ H ∈ V.powersetCard (d+1), ∀ K ∈ V.powersetCard (d+1),
      AmbLarge f H → AmbLarge f K → e+1 ≤ (H∩K).card) :
    ∃ s, Exceptions V d e f s := by
  by_cases ex : ∃ H ∈ V.powersetCard (d+1), AmbLarge f H
  · obtain ⟨H,hm,ha⟩ := ex
    have hc := (mem_powersetCard.mp hm).2
    have caps (K : Finset α) (km : K ∈ V.powersetCard (d+1)) (ka : AmbLarge f K) :
        ∃ s, Cap V d f K e s := by
      have kc := (mem_powersetCard.mp km).2
      exact cap_exists (large_moves (fun J jm ja => h J jm K km ja ka)) (by omega)
    obtain ⟨s,cs⟩ := caps H hm ha
    refine ⟨s,?_⟩
    intro T tm U um te ue
    have tc := (mem_powersetCard.mp tm).2
    have move : Moves V d f T e := by
      apply large_moves
      intro K km ka
      have kc := (mem_powersetCard.mp km).2
      obtain ⟨v,cv⟩ := caps K km ka
      have eq : s=v := agree cs cv (by omega) (by have hh := card_union_le H K; omega)
      rw [inter_comm]
      exact Nat.lt_of_not_ge (fun z => te ((cv T tm z).trans eq.symm))
    obtain ⟨v,cv⟩ := cap_exists move (by omega)
    have eq := agree cs cv (by omega) (by have h' := card_union_le H T; omega)
    rw [inter_comm]
    exact Nat.lt_of_not_ge (fun z => ue ((cv U um z).trans eq.symm))
  · apply trivial_caps (by omega)
    exact large_moves (fun H hm ha => (ex ⟨H,hm,ha⟩).elim)

/-- Two changes across the same exchange cannot have disjoint bases. -/
def Linked (V : Finset α) (d : ℕ) (f : Finset α → Bool) : Prop :=
  ∀ H ∈ V.powersetCard (d-1), ∀ K ∈ V.powersetCard (d-1),
    ∀ i ∈ V \ (H∪K), ∀ j ∈ V \ (H∪K),
      Mixed f H i j → Mixed f K i j → 1 ≤ (H∩K).card

theorem linked_of_overlap {e : ℕ} (he : 2 ≤ e)
    (h : ∀ H ∈ V.powersetCard (d-1), ∀ K ∈ V.powersetCard (d-1),
      AmbSmall f V H → AmbSmall f V K → e-1 ≤ (H∩K).card) :
    Linked V d f := by
  intro H hh K hk i hi j hj p q
  simp only [mem_sdiff,mem_union,not_or] at hi hj
  have a : AmbSmall f V H :=
    ⟨i,mem_sdiff.mpr ⟨hi.1,hi.2.1⟩,j,mem_sdiff.mpr ⟨hj.1,hj.2.1⟩,p⟩
  have b : AmbSmall f V K :=
    ⟨i,mem_sdiff.mpr ⟨hi.1,hi.2.2⟩,j,mem_sdiff.mpr ⟨hj.1,hj.2.2⟩,q⟩
  exact Nat.le_trans (by omega) (h H hh K hk a b)

/-- For a mixed base D, the bipartition by colors of its extensions
connects all points outside D. Exchange across it directly or use an
intermediate point z. If z belongs to the moving set, the exchange is
routed through the set with z removed and both endpoints inserted. -/
theorem transfer (hm : Linked V d f) (hD : D ∈ V.powersetCard (d-1))
    (ha : AmbSmall f V D) (hT : T ∈ (V \ D).powersetCard (d-1))
    {i j : α} (hi : i ∈ (V \ D) \ T) (hj : j ∈ (V \ D) \ T) :
    f (insert i T) = f (insert j T) := by
  have step (K : Finset α) (hK : K ∈ (V \ D).powersetCard (d-1))
      (x y : α) (hx : x ∈ (V \ D) \ K) (hy : y ∈ (V \ D) \ K)
      (hxy : f (insert x D) ≠ f (insert y D)) :
      f (insert x K) = f (insert y K) := by
    obtain ⟨ks,kc⟩ := mem_powersetCard.mp hK
    obtain ⟨ks',kd⟩ := subset_sdiff.mp ks
    have hp : K ∈ V.powersetCard (d-1) := mem_powersetCard.mpr ⟨ks',kc⟩
    simp only [mem_sdiff] at hx hy
    by_contra hne
    have hh := hm D hD K hp x (by simp [hx.1.1,hx.1.2,hx.2])
      y (by simp [hy.1.1,hy.1.2,hy.2]) hxy hne
    simp [disjoint_iff_inter_eq_empty.mp kd.symm] at hh
  by_cases eq : f (insert i D) = f (insert j D)
  · obtain ⟨z,hz,hc⟩ : ∃ z ∈ V \ D, f (insert i D) ≠ f (insert z D) := by
      by_contra! hn
      obtain ⟨x,hx,y,hy,hxy⟩ := ha
      exact hxy ((hn _ hx).symm.trans (hn _ hy))
    have hd : f (insert j D) ≠ f (insert z D) := eq ▸ hc
    by_cases h : z ∈ T
    · have swap {x y : α} (hx : x ∈ (V \ D) \ T) (hy : y ∈ (V \ D) \ T)
          (hxy : x ≠ y) (ne : f (insert x D) ≠ f (insert z D)) :
          f (insert y T) = f (insert x (insert y (T.erase z))) := by
        obtain ⟨ts,tc⟩ := mem_powersetCard.mp hT
        obtain ⟨xv,xt⟩ := mem_sdiff.mp hx
        obtain ⟨yv,yt⟩ := mem_sdiff.mp hy
        have yz : y ≠ z := by rintro rfl; exact yt h
        let K := insert y (T.erase z)
        have k : K ∈ (V \ D).powersetCard (d-1) := by
          refine mem_powersetCard.mpr ⟨insert_subset yv (Subset.trans (erase_subset _ _) ts), ?_⟩
          unfold K
          rw [card_insert_of_notMem (by simp [yt]),card_erase_add_one h,tc]
        have kc := step K k x z (mem_sdiff.mpr ⟨xv,by simp [K,hxy,xt]⟩)
          (mem_sdiff.mpr ⟨hz,by simp [K,yz.symm]⟩) ne
        have he : insert z K = insert y T := by
          unfold K
          rw [insert_comm,insert_erase h]
        rw [he] at kc
        exact kc.symm
      by_cases hij : i=j
      · rw [hij]
      rw [swap hj hi (Ne.symm hij) hd, swap hi hj hij hc, insert_comm]
    · have hs := mem_sdiff.mpr ⟨hz,h⟩
      exact (step T hT i z hi hs hc).trans (step T hT j z hj hs hd).symm
  · exact step T hT i j hi hj eq

theorem small_moves (hb : 1 ≤ b)
    (h : ∀ H ∈ V.powersetCard (d-1), AmbSmall f V H → b ≤ (H ∩ D).card) :
    Moves V d f D b := by
  intro T ht hu x hx y hy huse
  obtain ⟨yv,ny⟩ := mem_sdiff.mp hy
  have yt : y ∉ T := fun z => ny (mem_union_left _ z)
  obtain ⟨ts,tc⟩ := mem_powersetCard.mp ht
  have hm : T.erase x ∈ V.powersetCard (d-1) :=
    mem_powersetCard.mpr ⟨Subset.trans (erase_subset _ _) ts,by rw [card_erase_of_mem hx,tc]⟩
  by_contra hne
  have ha : AmbSmall f V (T.erase x) := by
    refine ⟨x,mem_sdiff.mpr ⟨ts hx,by simp⟩,y,mem_sdiff.mpr ⟨yv,by simp [yt]⟩,?_⟩
    simpa only [Mixed,insert_erase hx] using hne
  have h₁ := h _ hm ha
  rcases huse with xd | ds
  · have eq : T.erase x ∩ D = (T ∩ D).erase x := by
      ext i
      simp only [mem_inter,mem_erase]
      grind
    rw [eq,card_erase_of_mem (mem_inter.mpr ⟨hx,xd⟩)] at h₁
    omega
  · have h₂ : T.erase x ∩ D = ∅ := disjoint_iff_inter_eq_empty.mp
      (Disjoint.mono_left (erase_subset _ _) ds)
    rw [h₂,card_empty] at h₁
    omega

theorem zero_moves (hm : Linked V d f) (hd : D ∈ V.powersetCard (d-1))
    (ha : AmbSmall f V D) : Moves V d f D 0 := by
  intro T ht hu x hx y hy _
  obtain ⟨ts,tc⟩ := mem_powersetCard.mp ht
  have ds := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (Nat.eq_zero_of_le_zero hu))
  have ts' := subset_sdiff.mpr ⟨ts,ds⟩
  have hm' : T.erase x ∈ (V \ D).powersetCard (d-1) :=
    mem_powersetCard.mpr ⟨Subset.trans (erase_subset _ _) ts',by rw [card_erase_of_mem hx,tc]⟩
  simp only [mem_sdiff,mem_union,not_or] at hy
  have h := transfer hm hd ha hm' (mem_sdiff.mpr ⟨ts' hx,notMem_erase _ _⟩)
    (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy.1,hy.2.2⟩,by simp [hy.2.1]⟩)
  rwa [insert_erase hx] at h

theorem small {e : Nat} (_hd : 1 ≤ d) (he : 1 ≤ e) (hed : e < d)
    (hv : 3*d ≤ V.card + e)
    (h : ∀ H ∈ V.powersetCard (d-1), ∀ K ∈ V.powersetCard (d-1),
      AmbSmall f V H → AmbSmall f V K → e-1 ≤ (H∩K).card)
    (hm : Linked V d f) :
    ∃ s, Exceptions V d e f s := by
  by_cases ex : ∃ H ∈ V.powersetCard (d-1), AmbSmall f V H
  · obtain ⟨H,hH,ha⟩ := ex
    have hc := (mem_powersetCard.mp hH).2
    have caps (K : Finset α) (km : K ∈ V.powersetCard (d-1)) (ka : AmbSmall f V K) :
        ∃ s, Cap V d f K (e-1) s := by
      have kc := (mem_powersetCard.mp km).2
      apply cap_exists _ (by omega)
      by_cases eh : e=1
      · rw [eh]
        exact zero_moves hm km ka
      · exact small_moves (by omega) (fun J jm ja => h J jm K km ja ka)
    obtain ⟨s,cs⟩ := caps H hH ha
    refine ⟨s,?_⟩
    intro T tm U um te ue
    have tc := (mem_powersetCard.mp tm).2
    have move : Moves V d f T e := by
      apply small_moves he
      intro K km ka
      have kc := (mem_powersetCard.mp km).2
      obtain ⟨v,cv⟩ := caps K km ka
      have eq : s=v := agree cs cv (by omega) (by have hh := card_union_le H K; omega)
      rw [inter_comm]
      have hh : ¬ (T ∩ K).card ≤ e-1 := fun z => te ((cv T tm z).trans eq.symm)
      omega
    obtain ⟨v,cv⟩ := cap_exists move (by omega)
    have eq := agree cs cv (by omega) (by have h' := card_union_le H T; omega)
    rw [inter_comm]
    exact Nat.lt_of_not_ge (fun z => ue ((cv U um z).trans eq.symm))
  · obtain ⟨s,hs⟩ := cap_exists (D:=∅) (small_moves he
      (fun H hH ha => (ex ⟨H,hH,ha⟩).elim)) (by simp; omega)
    exact ⟨s,fun T ht _ _ h' => (h' (hs T ht (by simp))).elim⟩

#print axioms Caps.sync
#print axioms large
#print axioms small
end Caps

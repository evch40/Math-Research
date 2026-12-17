import CFReceive

/-! Global injection of signed unit bins into permitted receiving ranks. -/
open Finset
open scoped Classical
namespace CycleFill.Metric.System
variable {n : ℕ} [NeZero n] {V : Type*} [Fintype V] {G : Metric n V} (P : G.System)

abbrev Origin (n : ℕ) := (_ : ZMod n) × (_ : ℕ) × (_ : ℕ) × Ticket
abbrev Dest (n : ℕ) (V : Type*) := (_ : ZMod n) × (_ : V) × Bool

noncomputable def froms (a b : ℕ) : Finset (Origin n) :=
  univ.sigma fun t => (range (n/2+1)).sigma fun r =>
    (emissions a b n r (P.p t r)).sigma fun j => G.tickets t (P.f t r j)

noncomputable def tos (a b : ℕ) : Finset (Dest n V) :=
  univ.sigma fun y => (P.permit a b y).sigma fun _ => univ

def go : Origin n → Dest n V
  | ⟨t,r,j,σ,u,opp⟩ => ⟨receiver t r σ u opp,P.f t r j,σ⟩

def Routing (a b : ℕ) : Prop :=
  ∀ t r j σ u opp, r ≤ n/2 → j ∈ emissions a b n r (P.p t r) →
    u < G.width t (P.f t r j) σ →
    let y := receiver t r σ u opp
    let v := P.f t r j
    (opp = true ↔ n < 4 * G.d (G.c y) v) ∧ v ∈ P.permit a b y

variable {P} {a b : ℕ}
omit [Fintype V] in
theorem froms_iff {t : ZMod n} {r j : ℕ} {σ : Bool} {u : ℕ} {opp : Bool} :
    (⟨t,r,j,σ,u,opp⟩ : Origin n) ∈ P.froms a b ↔
    r ≤ n/2 ∧ j ∈ emissions a b n r (P.p t r) ∧ u < G.width t (P.f t r j) σ := by
  simp [froms,mem_tickets]

theorem goes (H : P.Routing a b) : Set.MapsTo P.go ↑(P.froms a b) ↑(P.tos a b) := by
  rintro ⟨t,r,j,σ,u,opp⟩ h
  obtain ⟨hr,hj,hu⟩ := froms_iff.mp h
  simpa [go,tos] using (H t r j σ u opp hr hj hu).2

theorem route_inj (hn : 3 ≤ n) (H : P.Routing a b) :
    Set.InjOn P.go ↑(P.froms a b) := by
  rintro ⟨t,r,j,σ,u,opp⟩ h ⟨t',r',j',σ',u',opp'⟩ h' e
  obtain ⟨hr,hj,hu⟩ := froms_iff.mp h
  obtain ⟨hr',hj',hu'⟩ := froms_iff.mp h'
  have hy : receiver t r σ u opp = receiver t' r' σ' u' opp' := congrArg Sigma.fst e
  have hv : P.f t r j = P.f t' r' j' := congrArg (fun x : Dest n V => x.2.1) e
  have hs : σ = σ' := congrArg (fun x : Dest n V => x.2.2) e
  subst σ'
  have h1 := (H _ _ _ _ _ opp hr hj hu).1
  have h2 := (H _ _ _ _ _ opp' hr' hj' hu').1
  rw [hy,hv] at h1
  have ho : opp = opp' := by
    have eq : opp = true ↔ opp' = true := h1.trans h2.symm
    cases opp <;> cases opp' <;> simp at eq ⊢
  subst opp'
  have lj : j ≤ P.p t r := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)
  have lj' : j' ≤ P.p t' r' := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj').1)
  have dr := (P.valid _ _ hr).radial j lj
  have dr' := (P.valid _ _ hr').radial j' lj'
  rw [← hv] at hu' dr'
  obtain ⟨ht,hju⟩ := G.slot_inj (opp:=opp) hn hu hu' (by rw [dr,dr']; exact hy)
  subst t' u'
  have eq : r = r' := dr.symm.trans dr'
  clear dr dr'
  subst r'
  have := (P.valid _ _ hr).inj j j' lj lj' hv
  subst j'
  rfl

theorem route_count (hn : 3 ≤ n) (H : P.Routing a b) :
    2*(∑ t, ∑ r ∈ range (n/2+1), #(emissions a b n r (P.p t r))) ≤
       ∑ t, #(P.permit a b t) := by
  have m : #(P.froms a b) ≤ #(P.tos a b) :=
    card_le_card_of_injOn P.go (goes H) (route_inj hn H)
  simp only [froms,tos,card_sigma,card_tickets,Finset.card_univ,Fintype.card_bool,
    sum_const,smul_eq_mul,← Finset.sum_mul] at m
  omega

theorem route_budget (hn : 3 ≤ n) (H : P.Routing a b) (hb : 0 < b) :
    b*(2*(∑ t, ∑ r ∈ range (n/2+1), #(emissions a b n r (P.p t r)))) ≤
    n*(2*(a+b)*(Fintype.card V-baseline n)+(3*b+2*a)*(n/2+1)) := by
  refine (Nat.mul_le_mul_left _ (route_count hn H)).trans ?_
  rw [Finset.mul_sum]
  apply (sum_le_sum (s:=univ) (fun t _ => P.permit_count a hb t)).trans
  simp [ZMod.card]

#print axioms route_budget
end CycleFill.Metric.System

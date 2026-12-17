import BFBase

/-!
# Growing shells outside a minimum odd-cycle transversal

Recolour an entire ball by parity. The only vertices still to delete,
apart from old deletions outside the ball, lie in the following shell.
The two choices of parity delete complementary parts of that shell.
-/

namespace BFN

open Finset

variable {V : Type*} {E : V → V → Prop} {k : ℕ}

def Outside (E : V → V → Prop) (S : Finset V) (b : V → Bool) : Prop :=
  ∀ ⦃u v⦄, u ∉ S → v ∉ S → E u v → b u ≠ b v

def Best (E : V → V → Prop) (S : Finset V) : Prop :=
  ∀ T : Finset V, ∀ c : V → Bool, Outside E T c → S.card ≤ T.card

variable [Fintype V] [DecidableEq V]

theorem chooseBest (E : V → V → Prop) :
    ∃ (S : Finset V) (b : V → Bool), Outside E S b ∧ Best E S := by
  classical
  let Q := univ.powerset.filter (fun T : Finset V => ∃ b, Outside E T b)
  have h : (univ : Finset V) ∈ Q :=
    mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), fun _ => true,
      fun _ _ hx => (hx (mem_univ _)).elim⟩
  obtain ⟨S,hS,minS⟩ := exists_min_image Q card ⟨_,h⟩
  obtain ⟨b,hb⟩ := (mem_filter.mp hS).2
  exact ⟨S,b,hb,fun T c hT => minS T
    (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),c,hT⟩)⟩

noncomputable def ball (E : V → V → Prop) (x : V) (j : ℕ) : Finset V := by
  classical
  exact univ.filter (fun v => ∃ n ≤ j, Walk E n x v)

omit [DecidableEq V] in
theorem in_ball {x y : V} {j : ℕ} :
    y ∈ ball E x j ↔ ∃ n ≤ j, Walk E n x y := by
  classical
  simp [ball]

omit [DecidableEq V] in
private theorem ball_mono (x : V) (E : V → V → Prop) (j : ℕ) :
    ball E x j ⊆ ball E x (j+1) := by
  intro v hv
  obtain ⟨n,hn,p⟩ := in_ball.mp hv
  exact in_ball.mpr ⟨n,by omega,p⟩

omit [DecidableEq V] in
private theorem ball_colour (sym : ∀ ⦃x y⦄, E x y → E y x)
    (hg : OddGirth E k) (x : V) {j : ℕ} (hj : j < k) :
    ∃ c : V → Bool, ∀ ⦃u v⦄, u ∈ ball E x j → E u v → c u ≠ c v := by
  classical
  let c (v : V) := decide (∃ n ≤ j+1, Walk E n x v ∧ n%2=0)
  have val {n : ℕ} {v : V} (hn : n ≤ j+1) (p : Walk E n x v) :
      c v = true ↔ n%2=0 := by
    simp only [c,decide_eq_true_eq]
    constructor
    · rintro ⟨m,hm,q,hm0⟩
      by_contra h
      have := hg (q.append (p.reverse sym)) (by omega)
      omega
    · exact fun h => ⟨n,hn,p,h⟩
  refine ⟨c,?_⟩
  intro u v hu e eq
  obtain ⟨n,hn,p⟩ := in_ball.mp hu
  have a := val (by omega) p
  have b := val (by omega) (p.snoc e)
  rw [eq,b] at a
  omega

private theorem replace (sym : ∀ ⦃x y⦄, E x y → E y x)
    (x : V) (j : ℕ) {S : Finset V} {b : V → Bool}
    (hb : Outside E S b) (hbest : Best E S) (c : V → Bool)
    (hc : ∀ ⦃u v⦄, u ∈ ball E x j → E u v → c u ≠ c v) :
    #(S ∩ ball E x j) ≤ #(((ball E x (j+1) \ S) \ (ball E x j \ S)).filter
      (fun v => c v ≠ b v)) := by
  let A := ball E x j
  let B := ball E x (j+1)
  let L := (B \ S) \ (A \ S)
  let F := L.filter (fun v => c v ≠ b v)
  let T := (S \ A) ∪ F
  let d (v : V) := if v ∈ A then c v else b v
  have retained {u : V} (h : u ∉ T) (hu : u ∉ A) : u ∉ S :=
    fun hs => h (mem_union_left _ (mem_sdiff.mpr ⟨hs,hu⟩))
  have one {u v : V} (hu : u ∈ A) (hv : v ∉ A) (hn : v ∉ T) (e : E u v) :
      d u ≠ d v := by
    obtain ⟨n,h,p⟩ := in_ball.mp hu
    have hvb : v ∈ B := in_ball.mpr ⟨n+1,by omega,p.snoc e⟩
    have hvl : v ∈ L := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvb,retained hn hv⟩,
      fun ha => hv (mem_sdiff.mp ha).1⟩
    have vc : c v = b v := by
      by_contra ne
      exact hn (mem_union_right _ (mem_filter.mpr ⟨hvl,ne⟩))
    simpa [d,hu,hv,vc] using hc hu e
  have ht : Outside E T d := by
    intro u v hu hv e
    by_cases a : u ∈ A
    · by_cases b' : v ∈ A
      · simpa [d,a,b'] using hc a e
      · exact one a b' hv e
    · by_cases b' : v ∈ A
      · exact (one b' a hu (sym e)).symm
      · simpa [d,a,b'] using hb (retained hu a) (retained hv b') e
  have le := (hbest _ _ ht).trans (card_union_le (S \ A) F)
  have eq := card_sdiff_add_card_inter S A
  change #(S ∩ A) ≤ #F
  omega

theorem shell (sym : ∀ ⦃x y⦄, E x y → E y x) (hg : OddGirth E k)
    (x : V) {j : ℕ} (hj : j < k) {S : Finset V} {b : V → Bool}
    (hb : Outside E S b) (hbest : Best E S) :
    #(ball E x j \ S) + 2 * #(S ∩ ball E x j) ≤ #(ball E x (j+1) \ S) := by
  obtain ⟨c,hc⟩ := ball_colour sym hg x hj
  have a := replace sym x j hb hbest c hc
  have b' := replace sym x j hb hbest (fun v => !(c v))
    (fun _ _ h e eq => hc h e (Bool.not_inj eq))
  let A := ball E x j \ S
  let B := ball E x (j+1) \ S
  have inc : A ⊆ B := by
    intro v hv
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨ball_mono x E j ha,hn⟩
  have split := card_filter_add_card_filter_not (s := B \ A) (fun v => c v ≠ b v)
  have eq : ((B \ A).filter fun v => (!c v) ≠ b v) =
      ((B \ A).filter fun v => ¬ (c v ≠ b v)) := by
    ext v
    simp only [mem_filter]
    cases c v <;> cases b v <;> simp
  dsimp only [A,B] at eq
  rw [eq] at b'
  have q := card_sdiff_add_card_eq_card inc
  dsimp only [A,B] at split q
  omega


/-- Increment of the exact integral shell lower bound, with the remainder retained. -/
private theorem delta (L j : ℕ) (hL : 0<L) :
    (j+1)*(j+1) + (L-(j+1)%L)*((j+1)%L) =
      j*j + (L-j%L)*(j%L) + L*(2*(j/L)+1) := by
  have hm := Nat.mod_lt j hL
  have e := Nat.div_add_mod j L
  have a : (L - j%L) + j%L = L := Nat.sub_add_cancel hm.le
  have b : (L - (j+1)%L) + (j+1)%L = L := Nat.sub_add_cancel (Nat.mod_lt (j+1) hL).le
  have c := congrArg (· * (j%L)) a
  have d := congrArg (· * ((j+1)%L)) b
  by_cases h : j%L+1 < L
  · have hh : (j+1)%L=j%L+1 := (Nat.mod_add_mod j L 1).symm.trans (Nat.mod_eq_of_lt h)
    rw [hh] at d ⊢
    linarith only [e,c,d]
  · have q : j%L+1=L := by omega
    have hh : (j+1)%L=0 := by rw [← Nat.mod_add_mod, q, Nat.mod_self]
    rw [hh, mul_zero,add_zero]
    have eq := congrArg (· * (j%L)) q
    linarith only [e,c,q,eq]

theorem shell_lower (sym : ∀ ⦃x y⦄, E x y → E y x) (hg : OddGirth E k)
    {S : Finset V} {b : V → Bool} (hb : Outside E S b) (hbest : Best E S)
    {L : ℕ} (hL : 0<L) (x : V)
    (big : ∀ j : ℕ, j < k → ∃ U : Finset V, U ⊆ S ∧ 2*(j/L)+1 ≤ U.card ∧
        ∀ v ∈ U, ∃ n≤j, Walk E n x v) :
    2 * (k*k + (L-k%L)*(k%L)) ≤ L * #(univ \ S) := by
  have h (j : ℕ) (hj : j ≤ k) :
      2 * (j*j + (L-j%L)*(j%L)) ≤ L * #(ball E x j \ S) := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨U,hU,hu,hv⟩ := big j hj
      have hs : U ⊆ S ∩ ball E x j :=
        fun v hp => mem_inter.mpr ⟨hU hp, in_ball.mpr (hv v hp)⟩
      have a := hu.trans (card_le_card hs)
      have q := shell sym hg x hj hb hbest
      have t : #(ball E x j \ S) + 2*(2*(j/L)+1) ≤ #(ball E x (j+1) \ S) := by omega
      rw [delta L j hL]
      linarith only [ih (by omega), Nat.mul_le_mul_left L t]
  have hn : ball E x k \ S ⊆ univ \ S :=
    fun v hp => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hp).2⟩
  exact (h k le_rfl).trans (Nat.mul_le_mul_left L (card_le_card hn))

#print axioms shell_lower
end BFN

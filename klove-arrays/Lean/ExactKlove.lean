import Std

/-!
# Integer design for Kløve arrays

This file checks the integer optimization in Sections 2–4 of ExactKlove.
All arithmetic is over the integers, with nonnegativity built into feasibility.
The sensor geometry and spacing-constrained extensions are not assumed here.
-/

namespace Klove

def count (x y t : Int) := (t + 4) * x + 2 * y - 4

def aperture (x y t : Int) := x * ((t + 3) * y + t * (x - 1) + 3) - 5

def Feasible (n x y t : Int) : Prop :=
  1 ≤ x ∧ 1 ≤ y ∧ 0 ≤ t ∧ count x y t = n

def Optimal (n x y t : Int) : Prop :=
  Feasible n x y t ∧
    ∀ X Y T : Int, Feasible n X Y T → aperture X Y T ≤ aperture x y t

/-- 184 times the loss from the continuous bound. -/
def loss (n x t : Int) := (23 * x - n - 26)^2 + 23 * ((2 * t + 5) * x - n - 2)^2

theorem loss_identity {n x y t : Int} (h : Feasible n x y t) :
    24 * (n + 3)^2 - 368 - 184 * aperture x y t = loss n x t := by
  obtain ⟨_, _, _, rfl⟩ := h
  unfold count aperture loss
  grind

theorem compare {n x y t X Y T : Int}
    (a : Feasible n x y t) (b : Feasible n X Y T) :
    aperture X Y T ≤ aperture x y t ↔ loss n x t ≤ loss n X T := by
  have ha := loss_identity a
  have hb := loss_identity b
  omega

theorem sq_le {u v : Int} (l : -v ≤ u) (r : u ≤ v) : u^2 ≤ v^2 := by
  have prod := Int.mul_nonneg (show 0 ≤ v-u by omega) (show 0 ≤ v+u by omega)
  have eqn : (v-u)*(v+u) = v^2-u^2 := by grind
  omega

theorem sq_interval {u v : Int} (hv : 0 ≤ v) (h : u^2 ≤ v^2) :
    -v ≤ u ∧ u ≤ v := by
  by_cases low : u < -v
  · have a : (v + 1)^2 ≤ (-u)^2 := sq_le (by omega) (by omega)
    have b : (-u)^2 = u^2 := by grind
    have c : (v+1)^2 = v^2 + 2*v + 1 := by grind
    omega
  by_cases high : v < u
  · have a : (v + 1)^2 ≤ u^2 := sq_le (by omega) (by omega)
    have c : (v+1)^2 = v^2 + 2*v + 1 := by grind
    omega
  omega

/-- Parity rounding for the classical nine-block construction. -/
def nineX (n : Int) := n - 2 * ((22*n + 20) / 46)
def nineY (n : Int) := (n + 4 - 13 * nineX n) / 2
def residue (n : Int) := n + 3 - 23 * nineX n

theorem nine_feasible {n : Int} (h : 43 ≤ n) :
    Feasible n (nineX n) (nineY n) 9 ∧ -23 ≤ residue n ∧ residue n ≤ 23 := by
  unfold Feasible count nineY residue nineX
  omega

theorem nine_loss (n x : Int) :
    loss n x 9 = 24 * (n + 3 - 23 * x)^2 + 552 := by
  unfold loss
  grind

theorem rounded_nine_loss {n : Int} (h : 43 ≤ n) :
    loss n (nineX n) 9 ≤ 13248 := by
  obtain ⟨_, a, b⟩ := nine_feasible h
  have c := sq_le a b
  unfold residue at c
  rw [nine_loss]
  omega

theorem witness {n : Int} (h : 2 ≤ n) :
    ∃ x y t, Feasible n x y t ∧ loss n x t ≤ 13248 := by
  by_cases large : 43 ≤ n
  · exact ⟨_, _, _, (nine_feasible large).1, rounded_nine_loss large⟩
  let y := (n + 4) / 4
  let t := n - 2*y
  refine ⟨1, y, t, ?_, ?_⟩
  · unfold Feasible count
    dsimp [y,t]
    omega
  · have a : (23*1-n-26)^2 ≤ (45:Int)^2 := sq_le (by omega) (by omega)
    have b : ((2*t+5)*1-n-2)^2 ≤ (2:Int)^2 := sq_le (by dsimp [t,y]; omega) (by dsimp [t,y]; omega)
    unfold loss
    omega

theorem optimal_loss {n x y t : Int} (hn : 2 ≤ n) (h : Optimal n x y t) :
    loss n x t ≤ 13248 := by
  obtain ⟨a,b,c,d,e⟩ := witness hn
  have h' := (compare h.1 d).mp (h.2 a b c d)
  omega

theorem loss_nonneg (n x t : Int) : 0 ≤ loss n x t := by
  have a := Int.sq_nonneg (23*x-n-26)
  have b := Int.sq_nonneg ((2*t+5)*x-n-2)
  unfold loss
  omega

private theorem choose_min (P : Nat → Prop) (n : Nat) (h : P n) :
    ∃ m, P m ∧ ∀ j, P j → m ≤ j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases H : ∃ j, j < n ∧ P j
    · obtain ⟨j, hj, hp⟩ := H
      exact ih j hj hp
    · refine ⟨n, h, ?_⟩
      intro j hj
      by_cases hjn : j < n
      · exact False.elim (H ⟨j,hjn,hj⟩)
      · omega

theorem optimum_exists {n : Int} (hn : 2 ≤ n) : ∃ x y t, Optimal n x y t := by
  let P := fun j : Nat => ∃ x y t, Feasible n x y t ∧ (loss n x t).toNat = j
  obtain ⟨x,y,t,h,_⟩ := witness hn
  obtain ⟨j, ⟨X,Y,T,H,e⟩, best⟩ := choose_min P (loss n x t).toNat ⟨x,y,t,h,rfl⟩
  refine ⟨X,Y,T,H,?_⟩
  intro a b c f
  apply (compare H f).mpr
  have u := best (loss n a c).toNat ⟨a,b,c,f,rfl⟩
  have v := loss_nonneg n a c
  omega

/-- The admissible block counts at width x. -/
def Admissible (n x t : Int) : Prop :=
  0 ≤ t ∧ (t + 4)*x ≤ n + 2 ∧ (t*x) % 2 = n % 2

theorem admissible_iff {n x t : Int} (hx : 1 ≤ x) :
    Admissible n x t ↔ ∃ y, Feasible n x y t := by
  have e : (t+4)*x = t*x + 4*x := by grind
  unfold Admissible Feasible count
  constructor
  · intro h
    exact ⟨(n+4-(t+4)*x)/2, by omega⟩
  · rintro ⟨y,h⟩
    omega

/-- Integer equivalents of the width test and nearest admissible block count. -/
def Width (n x : Int) : Prop :=
  1 ≤ x ∧ 4*x ≤ n+2 ∧ -115 ≤ 23*x-n-26 ∧ 23*x-n-26 ≤ 115

def Rounded (n x t : Int) : Prop :=
  Admissible n x t ∧ ∀ v, Admissible n x v →
    ((2*t+5)*x-n-2)^2 ≤ ((2*v+5)*x-n-2)^2

def Candidate (n x y t : Int) : Prop :=
  Feasible n x y t ∧ Width n x ∧ Rounded n x t

theorem optimal_candidate {n x y t : Int} (hn : 2 ≤ n) (h : Optimal n x y t) :
    Candidate n x y t := by
  have hx := h.1.1
  have ht := h.1.2.2.1
  have adm := (admissible_iff hx).mpr ⟨y,h.1⟩
  refine ⟨h.1, ⟨hx, ?_, ?_⟩, adm, ?_⟩
  · have e : (t+4)*x = t*x + 4*x := by grind
    have p := Int.mul_nonneg ht (show 0 ≤ x by omega)
    have up := adm.2.1
    omega
  · have bound := optimal_loss hn h
    have p := Int.sq_nonneg ((2*t+5)*x-n-2)
    unfold loss at bound
    by_cases a : 116 ≤ 23*x-n-26
    · have b : (116:Int)^2 ≤ (23*x-n-26)^2 := sq_le (by omega) a
      omega
    by_cases a : 23*x-n-26 ≤ -116
    · have b : (116:Int)^2 ≤ (-(23*x-n-26))^2 := sq_le (by omega) (by omega)
      have e : (-(23*x-n-26))^2 = (23*x-n-26)^2 := by grind
      omega
    omega
  · intro v av
    obtain ⟨b,hb⟩ := (admissible_iff hx).mp av
    have c := (compare h.1 hb).mp (h.2 _ _ _ hb)
    unfold loss at c
    omega

/-- Every maximizing triple, and no other one, is obtained by minimizing
the integer score over the shortlist. -/
theorem eleven_scores {n x y t : Int} (hn : 2 ≤ n) :
    Optimal n x y t ↔ Candidate n x y t ∧
      ∀ a b c, Candidate n a b c → loss n x t ≤ loss n a c := by
  constructor
  · intro h
    exact ⟨optimal_candidate hn h, fun a b c habc =>
      (compare h.1 habc.1).mp (h.2 a b c habc.1)⟩
  · rintro ⟨h,H⟩
    obtain ⟨X,Y,T,e⟩ := optimum_exists hn
    have big := (compare h.1 e.1).mpr (H X Y T (optimal_candidate hn e))
    refine ⟨h.1, ?_⟩
    intro a b c f
    have up := e.2 a b c f
    omega

theorem width_span {n x X : Int} (a : Width n x) (b : Width n X) : X - x ≤ 10 := by
  unfold Width at *
  omega

theorem one_score_per_width {n x t T : Int}
    (a : Rounded n x t) (b : Rounded n x T) : loss n x t = loss n x T := by
  have c := a.2 T b.1
  have d := b.2 t a.1
  unfold loss
  omega

/-! ## Exact onset of the nine-block law -/

private theorem cut25 {a b : Int} (h : a^2 + 23*b^2 ≤ 13248) :
    23*b - 25*a < 3314 := by
  have h1 : (23*b-25*a)^2 + 23*(25*b+a)^2 = 648*(a^2+23*b^2) := by grind
  have h2 := Int.sq_nonneg (25*b+a)
  by_cases h3 : 3314 ≤ 23*b-25*a
  · have test : (3314:Int)^2 ≤ (23*b-25*a)^2 := sq_le (by omega) h3
    omega
  · omega

theorem eight_or_nine {n x y t : Int} (hn : 1355 ≤ n) (h : Optimal n x y t) :
    t = 8 ∨ t = 9 := by
  have hx := h.1.1
  have bound := optimal_loss (by omega) h
  have width := (optimal_candidate (by omega) h).2.1
  unfold Width at width
  unfold loss at bound
  by_cases small : t ≤ 7
  · have hsmall := Int.mul_le_mul_of_nonneg_right
      (show 2*t+5 ≤ 19 by omega) (show 0 ≤ x by omega)
    have low : (25:Int)^2 ≤ (-((2*t+5)*x-n-2))^2 := sq_le (by omega) (by omega)
    have e : (-((2*t+5)*x-n-2))^2 = ((2*t+5)*x-n-2)^2 := by grind
    have p := Int.sq_nonneg (23*x-n-26)
    omega
  by_cases big : 10 ≤ t
  · have hbig := Int.mul_le_mul_of_nonneg_right
      (show 25 ≤ 2*t+5 by omega) (show 0 ≤ x by omega)
    have u := cut25 bound
    omega
  · omega

theorem eight_loss (n x : Int) :
    464 * loss n x 8 = (2*n-500)^2 + 23*(464*x-22*n-68)^2 := by
  unfold loss
  grind

private theorem sq_lower {a k : Int} (hk : 0 ≤ k)
    (h : a ≤ -k ∨ k ≤ a) : k^2 ≤ a^2 := by
  rcases h with h | h
  · have e : k^2 ≤ (-a)^2 := sq_le (by omega) (by omega)
    have heq : (-a)^2 = a^2 := by grind
    omega
  · exact sq_le (by omega) h

private theorem eight_bound {n x y : Int} (hn : 1355 ≤ n) (h : Optimal n x y 8) :
    (2*n-500)^2 + 23*(464*x-22*n-68)^2 ≤ 464 * (24 * (residue n)^2 + 552) := by
  have hf := (nine_feasible (show 43 ≤ n by omega)).1
  have hcmp := (compare h.1 hf).mp (h.2 _ _ _ hf)
  rw [nine_loss] at hcmp
  have e := eight_loss n x
  unfold residue
  omega

private theorem eight_possible {n x y : Int} (hn : 1355 ≤ n) (h : Optimal n x y 8) :
    n = 1356 ∨ n = 1400 ∨ n = 1446 := by
  have e := eight_bound hn h
  have pp := Int.sq_nonneg (464*x-22*n-68)
  have hcount := h.1.2.2.2
  unfold count at hcount
  obtain ⟨_, le, ge⟩ := nine_feasible (show 43 ≤ n by omega)
  have lim := sq_le le ge
  have nlim : n < 1490 := by
    by_cases a : 1490 ≤ n
    · have big : (2480:Int)^2 ≤ (2*n-500)^2 := sq_lower (by decide) (by omega)
      omega
    · omega
  have far : residue n ≤ -20 ∨ 20 ≤ residue n := by
    by_cases H : -19 ≤ residue n ∧ residue n ≤ 19
    · have h1 := sq_le H.1 H.2
      have h2 : (2210:Int)^2 ≤ (2*n-500)^2 := sq_lower (by decide) (by omega)
      omega
    · omega
  have near : n < 1387 ∨ residue n ≤ -22 ∨ 22 ≤ residue n := by
    by_cases H : -21 ≤ residue n ∧ residue n ≤ 21
    · have h1 := sq_le H.1 H.2
      by_cases high : 1387 ≤ n
      · have h2 : (2274:Int)^2 ≤ (2*n-500)^2 := sq_lower (by decide) (by omega)
        omega
      · omega
    · omega
  obtain ⟨u,hu⟩ : ∃ u : Int, residue n = n+3+46*u := by
    refine ⟨(22*n+20)/46-6*x-y+2, ?_⟩
    unfold residue nineX
    omega
  have casesU : u = -30 ∨ u = -31 ∨ u = -32 := by omega
  rcases casesU with e1 | e1 | e1 <;> omega

theorem eight_unique {n x y : Int} (hn : 1355 ≤ n) (h : Optimal n x y 8) :
    n = 1446 ∧ x = 69 ∧ y = 311 := by
  have e := eight_bound hn h
  have c := h.1.2.2.2
  unfold count at c
  rcases eight_possible hn h with en | en | en <;> subst en
  · have er : residue 1356 = -21 := by decide
    rw [er] at e
    have d : (204:Int)^2 ≤ (464*x-22*1356-68)^2 := sq_lower (by decide) (by omega)
    omega
  · have er : residue 1400 = 23 := by decide
    rw [er] at e
    have d : (220:Int)^2 ≤ (464*x-22*1400-68)^2 := sq_lower (by decide) (by omega)
    omega
  · have er : residue 1446 = 23 := by decide
    rw [er] at e
    by_cases a : x = 69
    · omega
    · have d : (328:Int)^2 ≤ (464*x-22*1446-68)^2 := sq_lower (by decide) (by omega)
      omega

/-- Exactly the nine-block parity roundings, with one exceptional extra layout. -/
def Eventual (n x y t : Int) : Prop :=
  Feasible n x y t ∧
  ((t = 9 ∧ -23 ≤ n+3-23*x ∧ n+3-23*x ≤ 23) ∨
    (n = 1446 ∧ x = 69 ∧ y = 311 ∧ t = 8))

theorem optimum_eventual {n x y t : Int} (hn : 1355 ≤ n) (h : Optimal n x y t) :
    Eventual n x y t := by
  refine ⟨h.1, ?_⟩
  rcases eight_or_nine hn h with e | e <;> subst t
  · right
    obtain ⟨n0,x0,y0⟩ := eight_unique hn h
    exact ⟨n0,x0,y0,rfl⟩
  · have d := optimal_loss (by omega) h
    rw [nine_loss] at d
    left
    exact ⟨rfl,sq_interval (by decide) (by omega)⟩

theorem eventual_score {n x y t : Int} (hn : 1355 ≤ n) (h : Eventual n x y t) :
    loss n x t = 24 * (residue n)^2 + 552 := by
  obtain ⟨h1,h2⟩ := h
  rcases h2 with ⟨rfl,a,b⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · rw [nine_loss]
    obtain ⟨g,l,r⟩ := nine_feasible (show 43 ≤ n by omega)
    have c := h1.2.2.2
    have d := g.2.2.2
    unfold count at c d
    unfold residue at *
    have H : n+3-23*x = n+3-23*nineX n ∨ n+3-23*x = -(n+3-23*nineX n) := by omega
    rcases H with e | e
    · rw [e]
    · rw [e]
      grind
  · decide

/-- Sharp eventual classification, including all ties. -/
theorem nine_block_law {n x y t : Int} (hn : 1355 ≤ n) :
    Optimal n x y t ↔ Eventual n x y t := by
  refine ⟨optimum_eventual hn,?_⟩
  intro e
  obtain ⟨a,b,c,h⟩ := optimum_exists (show 2 ≤ n by omega)
  have e1 := eventual_score hn e
  have e2 := eventual_score hn (optimum_eventual hn h)
  have d := (compare e.1 h.1).mpr (by omega)
  refine ⟨e.1, ?_⟩
  intro X Y T f
  have up := h.2 X Y T f
  omega

theorem nine_attains {n : Int} (hn : 1355 ≤ n) : Optimal n (nineX n) (nineY n) 9 := by
  obtain ⟨h,a,b⟩ := nine_feasible (show 43 ≤ n by omega)
  exact (nine_block_law hn).mpr ⟨h, Or.inl ⟨rfl,a,b⟩⟩

theorem nine_necessary {n x y t : Int} (hn : 1447 ≤ n) (h : Optimal n x y t) : t = 9 := by
  rcases (optimum_eventual (by omega) h).2 with H | H <;> omega

theorem sharp_1446 : Optimal 1446 69 311 8 := by
  apply (nine_block_law (by decide)).mpr
  unfold Eventual Feasible
  decide

theorem sharp_1354 (x y : Int) : ¬ Optimal 1354 x y 9 := by
  intro h
  have c := h.1.2.2.2
  unfold count at c
  have b : Feasible 1354 64 295 8 := by unfold Feasible; decide
  have q := (compare h.1 b).mp (h.2 _ _ _ b)
  have v : loss 1354 64 8 = 11776 := by decide
  have d : (23:Int)^2 ≤ (1354+3-23*x)^2 := sq_lower (by decide) (by omega)
  rw [nine_loss, v] at q
  omega

theorem quasi_polynomial {n x y t : Int} (hn : 1355 ≤ n) (h : Optimal n x y t) :
    23 * (aperture x y t + 5) = 3 * ((n+3)^2 - (residue n)^2) := by
  have a := loss_identity h.1
  have b := eventual_score hn (optimum_eventual hn h)
  omega

/-! ## Strict interlacing and inverse design -/

/-- Width and block-count witnesses for the small range of the inverse theorem. -/
private def small (n : Int) : Int × Int :=
  if n % 2 = 0 then
    if n < 8 then (1,0) else
    if n < 16 then (1,4) else
    if n < 28 then (2,3) else
    if n < 42 then (2,6) else
    if n < 62 then (4,4) else
    if n < 80 then (4,6) else
    if n < 104 then (4,9) else
    if n < 134 then (7,6) else
    if n < 170 then (8,7) else
    if n < 208 then (9,8) else
    if n < 250 then (10,9) else
    (13,8)
  else
    if n < 11 then (1,1) else
    if n < 19 then (1,5) else
    if n < 27 then (1,9) else
    if n < 41 then (3,3) else
    if n < 55 then (3,5) else
    if n < 67 then (3,7) else
    if n < 87 then (5,5) else
    if n < 109 then (5,7) else
    if n < 129 then (5,9) else
    if n < 151 then (9,5) else
    if n < 177 then (7,9) else
    if n < 203 then (7,11) else
    if n < 229 then (11,7) else
    if n < 269 then (13,7) else
    (15,7)

private abbrev SmallValid (n : Int) : Prop :=
  2 ≤ n → 1 ≤ (small n).1 ∧ 0 ≤ (small n).2 ∧
    ((small n).2 + 4) * (small n).1 ≤ n + 2 ∧
    ((small n).2 * (small n).1) % 2 = n % 2 ∧
    loss n (small n).1 (small n).2 < 48*n+120

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem small_checked : ∀ i : Fin 274, SmallValid i.val := by decide +kernel

private theorem small_valid {n : Int} (nl : 2 ≤ n) (nu : n < 274) :
    ∃ x y t, Feasible n x y t ∧ loss n x t < 48*n+120 := by
  let i : Fin 274 := ⟨n.toNat, by omega⟩
  have checked := small_checked i
  have e : (i.val : Int) = n := by dsimp [i]; omega
  rw [e] at checked
  obtain ⟨h1,h2,h3,h4,h5⟩ := checked nl
  obtain ⟨Y,b⟩ := (admissible_iff h1).mp
    (show Admissible n (small n).1 (small n).2 from ⟨h2,h3,h4⟩)
  exact ⟨_,Y,_,b,h5⟩

theorem interlacing {n x y t : Int} (hn : 2 ≤ n) (h : Optimal n x y t) :
    3*(n+2)^2 < 23*(aperture x y t + 2) ∧
    23*(aperture x y t + 2) ≤ 3*(n+3)^2 := by
  have up : loss n x t < 48*n + 120 := by
    by_cases small : n < 274
    · obtain ⟨a,b,c,f,g⟩ := small_valid hn small
      have q := (compare h.1 f).mp (h.2 a b c f)
      omega
    · have q := optimal_loss hn h
      omega
  have p := loss_nonneg n x t
  have l := loss_identity h.1
  have d : (n+3)^2 = (n+2)^2 + 2*n + 5 := by grind
  omega

theorem strict_growth {n m x y t X Y T : Int}
    (hn : 2 ≤ n) (hm : n < m) (a : Optimal n x y t) (b : Optimal m X Y T) :
    aperture x y t < aperture X Y T := by
  have q := (interlacing hn a).2
  have r := (interlacing (by omega) b).1
  have step : (n+3)^2 ≤ (m+2)^2 := sq_le (by omega) (by omega)
  omega

def Reaches (n H : Int) : Prop :=
  2 ≤ n ∧ ∃ x y t, Feasible n x y t ∧ H ≤ aperture x y t

def Least (n H : Int) : Prop := Reaches n H ∧ ∀ m, Reaches m H → n ≤ m

/-- Exactly ceil(sqrt(23*(H+2)/3))-3, computed with one integer square root. -/
def initial (H : Int) : Int := (Nat.sqrt ((23*(H+2)-1)/3).toNat : Int) - 2

theorem initial_bounds {H : Int} (h : 1 ≤ H) :
    2 ≤ initial H ∧ 3*(initial H + 2)^2 < 23*(H+2) ∧
      23*(H+2) ≤ 3*(initial H + 3)^2 := by
  let j := ((23*(H+2)-1)/3).toNat
  let k : Int := j.sqrt
  have lo := Int.ofNat_le.mpr (Nat.sqrt_le j)
  have hi := Int.ofNat_lt.mpr (Nat.lt_succ_sqrt j)
  rw [Int.natCast_mul] at lo hi
  have ps : 0 ≤ k := by dsimp [k]; omega
  have e1 : k^2 = (j.sqrt : Int) * j.sqrt := by dsimp [k]; grind
  have e2 : (k+1)^2 = (j.sqrt.succ : Int) * j.sqrt.succ := by dsimp [k]; grind
  have je : (j : Int) = (23*(H+2)-1)/3 := by dsimp [j]; omega
  have init : initial H = k-2 := rfl
  have a : (initial H + 2)^2 = k^2 := by rw [show initial H + 2 = k by omega]
  have b : (initial H + 3)^2 = (k+1)^2 := by rw [show initial H + 3 = k+1 by omega]
  have r : 4 ≤ k := by
    by_cases c : k < 4
    · have d : (k+1)^2 ≤ (4:Int)^2 := sq_le (by omega) (by omega)
      omega
    · omega
  omega

theorem two_counts {H x y t : Int} (h : 1 ≤ H) (a : Optimal (initial H) x y t) :
    (H ≤ aperture x y t ∧ Least (initial H) H) ∨
    (aperture x y t < H ∧ Least (initial H + 1) H) := by
  obtain ⟨hn,lo,hi⟩ := initial_bounds h
  have necessary : ∀ m, Reaches m H → initial H ≤ m := by
    rintro m ⟨hm,X,Y,T,f,L⟩
    by_cases small : m < initial H
    · have cmp : (m+3)^2 ≤ (initial H+2)^2 := sq_le (by omega) (by omega)
      have bound := loss_identity f
      have p := loss_nonneg m X T
      omega
    · omega
  by_cases ok : H ≤ aperture x y t
  · exact Or.inl ⟨ok,⟨hn,x,y,t,a.1,ok⟩,necessary⟩
  right
  obtain ⟨X,Y,T,g⟩ := optimum_exists (show 2 ≤ initial H+1 by omega)
  have b := (interlacing (by omega) g).1
  rw [show initial H + 1 + 2 = initial H + 3 by omega] at b
  refine ⟨by omega, ⟨by omega,X,Y,T,g.1,by omega⟩, ?_⟩
  intro m R
  have nbound := necessary m R
  by_cases eq : m = initial H
  · subst m
    obtain ⟨_,xx,yy,tt,ff,ll⟩ := R
    have up := a.2 xx yy tt ff
    omega
  · omega

#print axioms loss_identity
#print axioms optimum_exists
#print axioms eleven_scores
#print axioms width_span
#print axioms one_score_per_width
#print axioms nine_block_law
#print axioms nine_attains
#print axioms nine_necessary
#print axioms sharp_1446
#print axioms sharp_1354
#print axioms quasi_polynomial
#print axioms interlacing
#print axioms strict_growth
#print axioms initial_bounds
#print axioms two_counts

end Klove


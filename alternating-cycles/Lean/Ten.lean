import FourGrowth

/-!
# A ten-coordinate ordered code on nine letters

The four small lists form a substitution for the positive part
of the directed pentagon. This improves the seed for all m ≥ 4.
-/

namespace OddCycle
namespace Ten

open Substitution

def A : Rows :=
  [[3,1,7,5,7],[3,3,7,5,8],[3,3,8,7,5],[3,1,5,6,7],
   [3,3,6,8,5],[1,2,5,3,7],[2,5,5,1,7],[4,5,7,3,8],
   [3,4,7,3,8],[1,2,6,3,5],[1,2,3,2,5],[2,5,6,1,5],
   [2,5,1,2,5],[2,4,1,5,5],[5,5,8,3,6],[5,5,1,4,6]]

def B : Rows :=
  [[2,6,3,6,5],[2,6,2,3,5],[4,5,2,2,5],[5,4,4,4,5],
   [6,4,4,4,5],[4,6,5,5,6],[6,5,6,5,4],[5,6,6,5,4],
   [6,6,6,5,4],[5,5,2,4,6],[6,5,5,4,6],[5,6,5,4,6],
   [4,6,5,4,6],[5,6,6,4,6],[6,5,6,4,6],[4,6,6,4,6]]

def C : Rows :=
  [[7,7,7,3,5],[6,7,7,3,5],[3,6,7,5,5],[5,7,6,5,5],
   [5,7,5,4,5],[5,7,7,5,4],[6,7,7,3,6],[7,7,6,3,6],
   [6,7,6,3,3],[3,6,6,5,3],[5,5,6,4,7],[6,5,3,4,5],
   [4,6,3,7,5],[3,6,5,6,5],[3,6,7,5,4],[7,7,3,4,6]]

def D : Rows :=
  [[7,7,4,4,8],[4,6,5,8,5],[4,8,4,5,3],[4,8,7,5,4],
   [7,6,8,7,4],[7,8,5,6,6],[7,6,6,6,1],[6,1,4,4,3],
   [6,1,5,4,4],[6,1,6,7,4],[7,6,6,8,2],[6,3,6,8,4],
   [6,2,8,5,4],[8,2,5,4,6],[6,2,4,4,1],[8,4,6,6,2]]

def edge (x y : Nat) : Bool :=
  decide (x % 2 = 1 ∧ (y = x+1 ∨ y+1 = x) ∧ 0 < y)

def hit : Word → Word → Bool
  | a :: u, b :: v => edge a b || hit u v
  | _, _ => false

def valid (w : Word) : Bool :=
  w.length == 5 && w.all fun a => 0 < a && a ≤ 8

def check : Rows → Bool
  | [] => true
  | w :: R => valid w && R.all (hit w) && check R

def exposed (R : Rows) : Bool := R.all fun w => w.any fun a => a == 1 || a == 8

theorem check_hit {u v : Word} (h : hit u v = true) : Hits 4 u v := by
  induction u generalizing v with
  | nil => simp [hit] at h
  | cons a u ih =>
    cases v with
    | nil => simp [hit] at h
    | cons b v =>
      rw [Hits]
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact Or.inl (Or.inr (of_decide_eq_true h))
      · exact Or.inr (ih h)

theorem checked {R : Rows} (h : check R = true) : Code 4 5 R := by
  induction R with
  | nil => simp [Code]
  | cons u L ih =>
    simp only [check, Bool.and_eq_true, valid, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
    have hl := ih h4
    exact ⟨List.forall_mem_cons.mpr ⟨⟨h1,h2⟩, hl.1⟩,
      List.pairwise_cons.mpr ⟨fun v hv => check_hit (h3 v hv), hl.2⟩⟩

theorem marked {R : Rows} (h : exposed R = true) : ∀ w ∈ R, Marked 4 w := by
  simpa [exposed, Marked, Mark] using h

set_option maxHeartbeats 1000000 in
theorem seed : check (A ++ B) = true ∧ check (C ++ B) = true ∧
    check (C ++ D) = true ∧ exposed A = true ∧ exposed D = true ∧
    A.length = 16 ∧ B.length = 16 ∧ C.length = 16 ∧ D.length = 16 := by
  decide +kernel

variable {U V W Z : Rows}

def forward (U V : Rows) : Prop := ∀ u ∈ U, ∀ v ∈ V, Hits 4 u v

theorem split {U V : Rows} (h : Code 4 5 (U ++ V)) :
    Code 4 5 U ∧ Code 4 5 V ∧ forward U V := by
  obtain ⟨hu,hv⟩ := List.forall_mem_append.mp h.1
  obtain ⟨pu,pv,f⟩ := List.pairwise_append.mp h.2
  exact ⟨⟨hu,pu⟩, ⟨hv,pv⟩, f⟩

theorem L (h : forward U W) : forward (cart U V) (cart W Z) := by
  intro x hx y hy
  obtain ⟨u,hu,v,_,rfl⟩ := of_cart hx
  obtain ⟨w,hw,z,_,rfl⟩ := of_cart hy
  exact left (h u hu w hw) v z

theorem R (hu : Code 4 5 U) (hw : Code 4 5 W) (h : forward V Z) :
    forward (cart U V) (cart W Z) := by
  intro x hx y hy
  obtain ⟨u,hu',v,hv,rfl⟩ := of_cart hx
  obtain ⟨w,hw',z,hz,rfl⟩ := of_cart hy
  exact right (h v hv z hz) ((hu.1 u hu').1.trans (hw.1 w hw').1.symm)

theorem both (h₁ : forward U V) (h₂ : forward U W) : forward U (V ++ W) := by
  intro x hx y hy
  exact (List.mem_append.mp hy).elim (h₁ x hx y) (h₂ x hx y)

def TenList : Rows :=
  cart A C ++ (cart C D ++ (cart B A ++ cart D B))

theorem ten : Three.Maximal 4 10 TenList := by
  obtain ⟨hab,hcb,hcd,ha,hd,ea,eb,ec,ed⟩ := seed
  obtain ⟨ca,cb,ab⟩ := split (checked hab)
  obtain ⟨cc,_,cb'⟩ := split (checked hcb)
  obtain ⟨_,cd,cd'⟩ := split (checked hcd)
  constructor
  · exact Gate.join (cart_code ca cc)
      (Gate.join (cart_code cc cd)
        (Gate.join (cart_code cb ca) (cart_code cd cb) (R cb cd ab))
        (both (L cb') (L cd')))
      (both (R ca cc cd') (both (L ab) (R ca cd cb')))
  · intro x hx
    unfold TenList at hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨u,hu,v,_,rfl⟩ := of_cart h
      obtain ⟨a,ha',he⟩ := marked ha u hu
      exact ⟨a, List.mem_append.mpr (.inl ha'), he⟩
    rcases List.mem_append.mp h with h | h
    · obtain ⟨u,_,v,hv,rfl⟩ := of_cart h
      obtain ⟨a,ha',he⟩ := marked hd v hv
      exact ⟨a, List.mem_append.mpr (.inr ha'), he⟩
    rcases List.mem_append.mp h with h | h
    · obtain ⟨u,_,v,hv,rfl⟩ := of_cart h
      obtain ⟨a,ha',he⟩ := marked ha v hv
      exact ⟨a, List.mem_append.mpr (.inr ha'), he⟩
    · obtain ⟨u,hu,v,_,rfl⟩ := of_cart h
      obtain ⟨a,ha',he⟩ := marked hd u hu
      exact ⟨a, List.mem_append.mpr (.inl ha'), he⟩
  · rw [TenList, ← mass_one]
    simp only [mass_append, mass_cart, mass_one, ea, eb, ec, ed]
    rfl
def lengthAt (m : Nat) := 10 * 3^(m-4)

theorem length_pos (m : Nat) : 0 < lengthAt m :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

theorem length_step {m : Nat} (hm : 4 ≤ m) : lengthAt (m+1) = lengthAt m * 3 := by
  unfold lengthAt
  rw [show m+1-4 = m-4+1 by omega, Nat.pow_succ, Nat.mul_assoc]

theorem exists_family (m : Nat) (hm : 4 ≤ m) : ∃ P : Rows, Three.Maximal m (lengthAt m) P := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : 4 ≤ m
    · obtain ⟨P,hp⟩ := ih h
      obtain ⟨S,hs⟩ := makeEqualKit (show 2 ≤ m by omega)
      rw [length_step h]
      exact ⟨_, Three.substitute hp hs⟩
    · have : m = 3 := by omega
      subst m
      exact ⟨_, ten⟩

/-- Every alternating odd cycle beats the binary count at a finite length. -/
theorem all_odd (m : Nat) (hm : 4 ≤ m) :
    ∃ P : Rows, Ordered m (lengthAt m) P ∧ P.length = 2 ^ lengthAt m + 1 := by
  obtain ⟨P, hp⟩ := exists_family m hm
  refine ⟨List.replicate (lengthAt m) 0 :: P, ⟨?_, ?_⟩, ?_⟩
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · simp
    obtain ⟨hl, hg⟩ := hp.code.1 _ hw
    exact ⟨hl, fun a ha => (hg a ha).2⟩
  · apply List.pairwise_cons.mpr
    refine ⟨?_, hp.code.2⟩
    intro w hw
    have e := (hp.code.1 _ hw).1
    have h := Substitution.origin w (hp.marked w hw)
    rwa [e] at h
  · rw [List.length_cons, hp.size]

theorem lower {m : Nat} (hm : 4 ≤ m) :
    ((2:ℝ) ^ lengthAt m + 1) ^ (lengthAt m : ℝ)⁻¹ ≤ capacity m := by
  obtain ⟨P,hP,hL⟩ := all_odd m hm
  apply le_csSup (rates_bounded (by omega))
  exact ⟨lengthAt m, length_pos m, P, hP, by rw [hL]; push_cast; rfl⟩

theorem ten_witness : ∃ P : Rows, Ordered 4 10 P ∧ P.length = 1025 :=
  all_odd 4 (by decide)

theorem decimal :
    2000195226722359 / 1000000000000000 < capacity 4 := by
  apply lt_of_lt_of_le _ (lower (by decide : 4 ≤ 4))
  apply lt_of_pow_lt_pow_left₀ (lengthAt 4) (by positivity)
  rw [Real.rpow_inv_natCast_pow (by positivity) (length_pos 4).ne']
  norm_num [lengthAt]

#print axioms seed
#print axioms ten
#print axioms all_odd
#print axioms lower
#print axioms ten_witness
#print axioms decimal

end Ten
end OddCycle

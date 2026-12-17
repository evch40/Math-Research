import PacketBalance

/-! ## Projection cancellation under the packet equalities -/

namespace Shortest.Tel.Master
open Finset

variable {h : ℕ} {D : Wedge → ZMod (gir h)}

def elem (D : Wedge → ZMod (gir h)) (N : ℕ) (t : Tag) (r j : ℕ) : ZMod (gir h) :=
  (coef h r : ZMod (gir h)) *
    val D (if t = .L then N else N+1) (piece h r j t)

def acc (D : Wedge → ZMod (gir h)) (N : ℕ) (t : Tag) (r k : ℕ) : ZMod (gir h) :=
  ∑ j ∈ range k, elem D N t r j

theorem add_split (H : Inv D) (N r j : ℕ) (hn : ¬single r) :
    elem D N .U r j = elem D N .L r j + elem D N .C r j := by
  simp only [elem,piece,raw,hn,ite_false,ite_true,refineTile,
    show Tag.U ≠ .L by decide,show Tag.C ≠ .L by decide]
  rw [← mul_add]
  split
  · exact congrArg _ (split_left H _ _ _ _ _)
  · exact congrArg _ (split_right D _ _ _ _ _)

theorem acc_edge (H : Inv D) (N r k : ℕ) (t : Tag) :
    edge (acc D N .U) (acc D N .L) t r k = acc D N t r k := by
  cases t with
  | U | L => rfl
  | C =>
    by_cases hs : single r
    · simp only [edge,hs,ite_true,acc,elem,piece,raw,refineTile,
        show Tag.U ≠ .L by decide,show Tag.C ≠ .L by decide,ite_false]
    · simp only [edge,hs,ite_false,acc,add_split H _ _ _ hs,sum_add_distrib]
      abel

def runSum (D : Wedge → ZMod (gir h)) (N : ℕ) (t : Tag) (x : Ray) : ZMod (gir h) :=
  ∑ i ∈ range x.len, elem D N t x.r (x.idx i)

theorem run_eq (H : Inv D) (N : ℕ) (t : Tag) (x : Ray) :
    contribution (acc D N .U) (acc D N .L) (t,x) = runSum D N t x := by
  simp only [contribution,acc_edge H,acc,sum_range_add,runSum,add_sub_cancel_left]
  by_cases hv : x.rev
  · simp only [Ray.idx,hv,ite_true]
    refine sum_bij' (fun i _ => x.len-1-i) (fun i _ => x.len-1-i) ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [mem_range] at *; omega
    · intro i hi; rw [mem_range] at *; omega
    · intro i hi; rw [mem_range] at hi; omega
    · intro i hi; rw [mem_range] at hi; omega
    intro i hi
    rw [mem_range] at hi
    rw [show x.len-1-(x.len-1-i)=i by omega]
  · simp only [Ray.idx,hv,Bool.false_eq_true,ite_false]

def anchorAt (D : Wedge → ZMod (gir h)) (N : ℕ) (p : Packet) (i : ℕ) :=
  val D (if p.tag = .L then N else N+1) (piece h p.anchor.r (p.anchor.idx i) p.tag)

private theorem mul_range (x : ZMod (gir h)) (n : ℕ) (f : ℕ → ZMod (gir h)) :
    x * (∑ i ∈ range n, f i) = ∑ i ∈ range n, x * f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,sum_range_succ, mul_add,ih]

theorem collapse {N : ℕ} (M : Matches h D N) {p : Packet} (hp : p ∈ packets h)
    (B : Balanced h p) {x : Ray} (hx : x ∈ p.anchor :: p.rest) :
    runSum D N p.tag x =
    factor h p x * ∑ i ∈ range p.anchor.len, anchorAt D N p i := by
  let V := fun i => anchorAt D N p (if p.pool then 0 else i)
  have he : runSum D N p.tag x =
      (coef h x.r : ZMod (gir h)) * ∑ i ∈ range x.len, V i := by
    rw [runSum,mul_range]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    unfold elem
    congr 1
    rcases List.mem_cons.mp hx with rfl | hr
    · have hi' : (if p.pool then 0 else i) = i := by
        split
        · next hb =>
          have := B.1
          rw [ite_eq_left hb] at this
          omega
        · rfl
      unfold V
      rw [hi']
      rfl
    · exact M p hp x hr i hi
  rw [he]
  have e := B.1
  by_cases ht : p.pool = true
  · rw [ite_eq_left ht] at e
    simp only [factor,V,ht,ite_true,e,sum_const,card_range,sum_range_one,nsmul_eq_mul,
      mul_assoc]
  · rw [ite_eq_right ht] at e
    have eq : x.len = p.anchor.len := by
      rcases List.mem_cons.mp hx with rfl | hr
      · rfl
      · exact e x hr
    simp only [factor,V,ht,Bool.false_eq_true,ite_false,Nat.cast_one,mul_one,eq]

theorem packet_zero (hh : 5 ≤ h) (H : Inv D) {N : ℕ} (M : Matches h D N)
    {p : Packet} (hp : p ∈ packets h) :
    (((p.anchor :: p.rest).map (Prod.mk p.tag)).map
      (contribution (acc D N .U) (acc D N .L))).sum = 0 := by
  have B := balance hh p hp
  rw [List.map_map]
  have eq := List.map_congr_left (l := p.anchor :: p.rest)
    (f := contribution (acc D N .U) (acc D N .L) ∘ Prod.mk p.tag)
    (g := fun x => factor h p x * ∑ i ∈ range p.anchor.len, anchorAt D N p i)
    (fun x hx => (run_eq H N p.tag x).trans (collapse M hp B hx))
  rw [eq,List.sum_map_mul_right,B.2,zero_mul]

/-- The complete weighted sum of projections vanishes. -/
theorem master_cancel (hh : 5 ≤ h) (H : Inv D) (N : ℕ) (M : Matches h D N) :
    (∑ r ∈ range 20, ∑ j ∈ range (gir h),
      (coef h r : ZMod (gir h)) * val D (N+1) (raw h r j)) = 0 := by
  have zero : ((table h).map (contribution (acc D N .U) (acc D N .L))).sum = 0 := by
    unfold table
    generalize hx : packets h = l
    have sub : ∀ p ∈ l, p ∈ packets h := by rw [hx]; simp
    clear hx
    induction l with
    | nil => rfl
    | cons p l ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,
        packet_zero hh H M (sub p (by simp)),
        ih (fun p' hp => sub p' (List.mem_cons_of_mem p hp)),zero_add]
  rw [coverage hh] at zero
  simp only [acc,range_zero,sum_empty,sub_zero] at zero
  exact zero

#print axioms master_cancel
end Shortest.Tel.Master

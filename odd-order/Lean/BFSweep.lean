import BFGrid

/-! The displacement around a block square is an even multiple of the
target cycle length and has smaller absolute value than twice that
length. A path along the folded diagonal then rules out the map. -/
namespace BFN.Sweep.Cuts
open Finset Subdivision
variable {g ℓ r : ℕ} (C : Cuts g ℓ r)

theorem blocked : ¬ Chart (On C.vertices) ℓ := by
  classical
  rintro ⟨f,hf⟩
  let F : BitVec g → ZMod (2*ℓ+1) := fun x =>
    if h : x ∈ C.vertices then f ⟨x,h⟩ else 0
  have H : ∀ x ∈ C.vertices, ∀ y ∈ C.vertices, Adj x y → Turn (2*ℓ+1) (F x) (F y) := by
    intro x hx y hy e
    simpa only [F,dite_eq_left hx,dite_eq_left hy,Turn] using hf (x:=⟨x,hx⟩) (y:=⟨y,hy⟩) e
  have dis : ∀ i j, ∃ d : ℤ, i < r → j ≤ r →
      -(ℓ:ℤ) ≤ d ∧ d ≤ ℓ ∧ d%2=(C.w i:ℤ)%2 ∧
      (d:ZMod (2*ℓ+1))=F (C.node (i+1) j)-F (C.node i j) := by
    intro i j
    by_cases b : i < r ∧ j ≤ r
    · obtain ⟨d,u,v,w,z⟩ := inc (C.whole b.1 b.2 F H)
      have := C.cap _ b.1
      exact ⟨d,fun _ _ => ⟨by omega,by omega,w,z⟩⟩
    · exact ⟨0,fun u v => (b ⟨u,v⟩).elim⟩
  choose D data using dis
  have sq : ∀ i < r, ∀ j < r, D i j + D j (i+1) = D j i + D i (j+1) := by
    intro i hi j hj
    obtain ⟨a,b,c,d⟩ := data i j hi hj.le
    obtain ⟨e,f₁,f₂,h⟩ := data j (i+1) hj hi
    obtain ⟨s,t,u,v⟩ := data j i hj hi.le
    obtain ⟨m,n,o,p⟩ := data i (j+1) hi hj
    apply sub_eq_zero.mp
    apply even_mod (ℓ:=ℓ) _ (by omega) (by omega) (by omega)
    rw [Int.cast_sub,Int.cast_add,Int.cast_add,d,h,v,p,C.swap j (i+1),
        C.swap (j+1) (i+1),C.swap j i,C.swap (j+1) i]
    ring
  have opposite : ∀ i < r, D i i + D i (i+1) = 0 := by
    intro i hi
    obtain ⟨a,b,c,d⟩ := data i i hi hi.le
    obtain ⟨u,v,w,z⟩ := data i (i+1) hi hi
    apply even_mod (ℓ:=ℓ) _ (by omega) (by omega) (by omega)
    rw [Int.cast_add,d,z,C.diag i,C.diag (i+1),C.swap i (i+1)]
    ring
  have seam : ∀ i < r, D i r = D i 0 := by
    intro i hi
    obtain ⟨a,b,c,d⟩ := data i r hi le_rfl
    obtain ⟨u,v,w,z⟩ := data i 0 hi (Nat.zero_le _)
    apply sub_eq_zero.mp
    apply even_mod (ℓ:=ℓ) _ (by omega) (by omega) (by omega)
    rw [Int.cast_sub,d,z,C.wrap i,C.wrap (i+1),sub_self]
  let A := fun i j : ℕ => ∑ t ∈ range i, D t j
  have step : ∀ i j, A (i+1) j = A i j + D i j := fun i j => sum_range_succ _ _
  have slide : ∀ i ≤ r, ∀ j < r, A i (j+1) - A i j = D j i - D j 0 := by
    intro i hi j hj
    induction i with
    | zero => simp [A]
    | succ i ih =>
      rw [step i (j+1), step i j]
      have := sq i hi j hj
      specialize ih (by omega)
      omega
  have trace : ∀ i ≤ r, A i i + A i 0 = 0 := by
    intro i hi
    induction i with
    | zero => simp [A]
    | succ i ih =>
      have u := slide (i+1) hi i hi
      have v := opposite i hi
      rw [step i i] at u
      rw [step i 0]
      specialize ih (by omega)
      omega
  have odd : ∀ i ≤ r, A i 0 % 2 = (C.p i:ℤ) % 2 := by
    intro i hi
    induction i with
    | zero => simp [A,C.start]
    | succ i ih =>
      have := (data i 0 hi (Nat.zero_le _)).2.2.1
      rw [step i 0,C.step _ hi]
      specialize ih (by omega)
      omega
  have h₁ : A r r = A r 0 :=
    sum_congr rfl fun i hi => seam i (mem_range.mp hi)
  have h₂ := trace r le_rfl
  have h₃ := odd r le_rfl
  rw [C.stop] at h₃
  have := C.odd
  omega

#print axioms blocked
end BFN.Sweep.Cuts

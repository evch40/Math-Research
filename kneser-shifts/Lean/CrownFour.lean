import CrownBase
import Mathlib.Tactic.Ring
open Finset
namespace Crown
noncomputable section
variable {α : Type*} [DecidableEq α] {T P Q : Finset α} {i j k l : α}

theorem twin_add (z : ZMod 2) : z + z = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

theorem pair_flip (s t : α) : ({s,t} : Finset α) = {t,s} := by
  ext i; simp [or_comm]

structure Four (T : Finset α) (i j k l : α) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  il : i ≠ l
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l
  eq : T = {i,j,k,l}

theorem Four.mem (h : Four T i j k l) :
    i ∈ T ∧ j ∈ T ∧ k ∈ T ∧ l ∈ T := by simp [h.eq]

theorem Four.rev (h : Four T i j k l) : Four T k l i j :=
  ⟨h.kl, h.ik.symm, h.jk.symm, h.il.symm, h.jl.symm, h.ij, by
    ext u; simp [h.eq]; tauto⟩

theorem four_sum (q : Four T i j k l) (f : Finset α → Finset α → ZMod 2) :
    ∑ S ∈ T.powersetCard 2, f S (T \ S) =
    f {i,j} {k,l} + (f {i,k} {j,l} + (f {i,l} {j,k} +
     (f {j,k} {i,l} + (f {j,l} {i,k} + f {k,l} {i,j})))) := by
  rcases q with ⟨a,b,c,d,e,m,rfl⟩
  have ne : ∀ (u v w z : α), (u ≠ w ∧ u ≠ z ∨ v ≠ w ∧ v ≠ z) →
      ({u,v} : Finset α) ≠ {w,z} := by
    rintro u v w z (⟨h,h'⟩|⟨h,h'⟩) he
    · have hu : u ∈ ({u,v} : Finset α) := by simp
      rw [he] at hu; simp [h,h'] at hu
    · have hv : v ∈ ({u,v} : Finset α) := by simp
      rw [he] at hv; simp [h,h'] at hv
  have e1 : ({i,j} : Finset α) ∉ ({{i,k}, {i,l}, {j,k}, {j,l}, {k,l}} : Finset (Finset α)) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ne _ _ _ _ (.inr ⟨a.symm,d⟩), ne _ _ _ _ (.inr ⟨a.symm,e⟩),
      ne _ _ _ _ (.inl ⟨a,b⟩), ne _ _ _ _ (.inl ⟨a,c⟩), ne _ _ _ _ (.inl ⟨b,c⟩)⟩
  have e2 : ({i,k} : Finset α) ∉ ({{i,l}, {j,k}, {j,l}, {k,l}} : Finset (Finset α)) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ne _ _ _ _ (.inr ⟨b.symm,m⟩), ne _ _ _ _ (.inl ⟨a,b⟩),
      ne _ _ _ _ (.inl ⟨a,c⟩), ne _ _ _ _ (.inl ⟨b,c⟩)⟩
  have e3 : ({i,l} : Finset α) ∉ ({{j,k}, {j,l}, {k,l}} : Finset (Finset α)) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ne _ _ _ _ (.inl ⟨a,b⟩), ne _ _ _ _ (.inl ⟨a,c⟩), ne _ _ _ _ (.inl ⟨b,c⟩)⟩
  have e4 : ({j,k} : Finset α) ∉ ({{j,l}, {k,l}} : Finset (Finset α)) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ne _ _ _ _ (.inr ⟨d.symm,m⟩), ne _ _ _ _ (.inl ⟨d,e⟩)⟩
  have e5 : ({j,l} : Finset α) ∉ ({{k,l}} : Finset (Finset α)) := by
    simpa only [mem_singleton] using ne j l k l (.inl ⟨d,e⟩)
  have hp : ({i,j,k,l} : Finset α).powersetCard 2 =
      {{i,j},{i,k},{i,l},{j,k},{j,l},{k,l}} := by
    symm
    apply eq_of_subset_of_card_le
    · intro S hS
      simp only [mem_insert, mem_singleton] at hS
      rcases hS with rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [mem_powersetCard, insert_subset_iff, a,b,c,d,e,m]
    · rw [card_powersetCard, card_insert_of_notMem e1, card_insert_of_notMem e2,
        card_insert_of_notMem e3, card_insert_of_notMem e4, card_insert_of_notMem e5]
      simp [a,b,c,d,e,m]
      decide
  have hd (x y u v : α) (h : Four ({i,j,k,l} : Finset α) x y u v) :
      ({i,j,k,l} : Finset α) \ {x,y} = {u,v} := by
    rw [h.eq]; ext w
    simp only [mem_sdiff,mem_insert,mem_singleton]
    have := h.ik; have := h.jk; have := h.il; have := h.jl; grind
  rw [hp, sum_insert e1, sum_insert e2, sum_insert e3, sum_insert e4, sum_insert e5,
      sum_singleton]
  have q0 : Four ({i,j,k,l} : Finset α) i j k l := ⟨a,b,c,d,e,m,rfl⟩
  have q1 : Four ({i,j,k,l} : Finset α) i k j l := ⟨b,a,c,d.symm,m,e, by
    ext w; simp; tauto⟩
  have q2 : Four ({i,j,k,l} : Finset α) i l j k := ⟨c,a,b,e.symm,m.symm,d, by
    ext w; simp; tauto⟩
  rw [hd _ _ _ _ q0, hd _ _ _ _ q1, hd _ _ _ _ q2, hd _ _ _ _ q0.rev,
      hd _ _ _ _ q1.rev, hd _ _ _ _ q2.rev]

theorem F_expand (q : Four T i j k l) (x y : α → ℕ) :
    F T x y =
    cross {x i,x j} {y k,y l} + (cross {x i,x k} {y j,y l} +
    (cross {x i,x l} {y j,y k} + (cross {x j,x k} {y i,y l} +
    (cross {x j,x l} {y i,y k} + cross {x k,x l} {y i,y j})))) := by
  unfold F
  rw [four_sum q (fun S R => cross (S.image x) (R.image y))]
  simp only [image_insert, image_singleton]

theorem cross_num (a c b d : ℕ) :
    cross {a,c} {b,d} =
      if min a c < min b d ∧ min b d < max a c ∧ max a c < max b d then 1 else 0 := by
  unfold cross
  congr 1
  · apply propext
    constructor
    · rintro ⟨u,v,w,z,h,h',e,g,m⟩
      have um : u ∈ ({a,c} : Finset ℕ) := by rw [h]; simp
      have vm : v ∈ ({b,d} : Finset ℕ) := by rw [h']; simp
      have wm : w ∈ ({a,c} : Finset ℕ) := by rw [h]; simp
      have zm : z ∈ ({b,d} : Finset ℕ) := by rw [h']; simp
      simp only [mem_insert, mem_singleton] at um vm wm zm
      omega
    · rintro ⟨hu,hv,hw⟩
      refine ⟨min a c,min b d,max a c,max b d,?_,?_,hu,hv,hw⟩
      · rcases le_total a c with hl|hl
        · rw [min_eq_left hl,max_eq_right hl]
        · rw [min_eq_right hl,max_eq_left hl,pair_flip]
      · rcases le_total b d with hl|hl
        · rw [min_eq_left hl,max_eq_right hl]
        · rw [min_eq_right hl,max_eq_left hl,pair_flip]

@[simp] theorem cross_l (a : ℕ) (Y : Finset ℕ) : cross {a} Y = 0 := by
  unfold cross
  rw [ite_eq_right]
  rintro ⟨u,v,w,z,h,_,hu,hv,_⟩
  have hm : u ∈ ({a} : Finset ℕ) := by rw [h]; simp
  have hn : w ∈ ({a} : Finset ℕ) := by rw [h]; simp
  simp only [mem_singleton] at hm hn
  omega

@[simp] theorem cross_r (X : Finset ℕ) (b : ℕ) : cross X {b} = 0 := by
  unfold cross
  rw [ite_eq_right]
  rintro ⟨u,v,w,z,_,h,_,hu,hv⟩
  have hm : v ∈ ({b} : Finset ℕ) := by rw [h]; simp
  have hn : z ∈ ({b} : Finset ℕ) := by rw [h]; simp
  simp only [mem_singleton] at hm hn
  omega

def inside (a c b : ℕ) : ZMod 2 :=
  if min a c < b ∧ b < max a c then 1 else 0

theorem cross_rev {a c b d : ℕ} (h : a ≠ b) (h' : a ≠ d)
    (g : c ≠ b) (g' : c ≠ d) :
    cross {a,c} {b,d} + cross {b,d} {a,c} = inside a c b + inside a c d := by
  rw [cross_num,cross_num]
  unfold inside
  split_ifs <;> first | decide | omega

end
end Crown

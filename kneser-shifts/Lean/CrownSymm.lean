import CrownFour
open Finset
namespace Crown
noncomputable section
variable {α : Type*} [DecidableEq α] {T P Q : Finset α}
  {i j k l : α} {x y h g : α → ℕ}

def bit (a b : ℕ) : ZMod 2 := if a < b then 1 else 0

theorem inside_sum (a c b : ℕ) (h : a ≠ b) (g : c ≠ b) :
    inside a c b = bit a b + bit c b := by
  unfold inside bit
  split_ifs <;> first | decide | omega

theorem cross_flip {a c b d : ℕ} (h : a ≠ b) (h' : a ≠ d)
    (g : c ≠ b) (g' : c ≠ d) :
    cross {a,c} {b,d} + cross {b,d} {a,c} =
      bit a b + bit c b + (bit a d + bit c d) := by
  rw [cross_rev h h' g g', inside_sum a c b h g, inside_sum a c d h' g']

/-- Local orientation of the alternating order can be reversed. -/
theorem F_symm (q : Four T i j k l)
    (sep : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → x u ≠ y v) :
    F T x y = F T y x := by
  have ⟨hi,hj,hk,hl⟩ := q.mem
  have hij := sep _ hi _ hj q.ij
  have hik := sep _ hi _ hk q.ik
  have hil := sep _ hi _ hl q.il
  have hji := sep _ hj _ hi q.ij.symm
  have hjk := sep _ hj _ hk q.jk
  have hjl := sep _ hj _ hl q.jl
  have hki := sep _ hk _ hi q.ik.symm
  have hkj := sep _ hk _ hj q.jk.symm
  have hkl := sep _ hk _ hl q.kl
  have hli := sep _ hl _ hi q.il.symm
  have hlj := sep _ hl _ hj q.jl.symm
  have hlk := sep _ hl _ hk q.kl.symm
  apply add_right_cancel (b := F T y x)
  rw [twin_add, F_expand q, F_expand q]
  calc
    _ = (cross {x i,x j} {y k,y l} + cross {y k,y l} {x i,x j}) +
        (cross {x i,x k} {y j,y l} + cross {y j,y l} {x i,x k}) +
        (cross {x i,x l} {y j,y k} + cross {y j,y k} {x i,x l}) +
        (cross {x j,x k} {y i,y l} + cross {y i,y l} {x j,x k}) +
        (cross {x j,x l} {y i,y k} + cross {y i,y k} {x j,x l}) +
        (cross {x k,x l} {y i,y j} + cross {y i,y j} {x k,x l}) := by ac_rfl
    _ = (bit (x i) (y k) + bit (x j) (y k) +
        (bit (x i) (y l) + bit (x j) (y l))) +
        (bit (x i) (y j) + bit (x k) (y j) +
        (bit (x i) (y l) + bit (x k) (y l))) +
        (bit (x i) (y j) + bit (x l) (y j) +
        (bit (x i) (y k) + bit (x l) (y k))) +
        (bit (x j) (y i) + bit (x k) (y i) +
        (bit (x j) (y l) + bit (x k) (y l))) +
        (bit (x j) (y i) + bit (x l) (y i) +
        (bit (x j) (y k) + bit (x l) (y k))) +
        (bit (x k) (y i) + bit (x l) (y i) +
        (bit (x k) (y j) + bit (x l) (y j))) := by
      rw [cross_flip hik hil hjk hjl,
          cross_flip hij hil hkj hkl,
          cross_flip hij hik hlj hlk,
          cross_flip hji hjl hki hkl,
          cross_flip hji hjk hli hlk,
          cross_flip hki hkj hli hlj]
    _ = (bit (x i) (y j) + bit (x i) (y j)) +
        (bit (x i) (y k) + bit (x i) (y k)) +
        (bit (x i) (y l) + bit (x i) (y l)) +
        (bit (x j) (y i) + bit (x j) (y i)) +
        (bit (x j) (y k) + bit (x j) (y k)) +
        (bit (x j) (y l) + bit (x j) (y l)) +
        (bit (x k) (y i) + bit (x k) (y i)) +
        (bit (x k) (y j) + bit (x k) (y j)) +
        (bit (x k) (y l) + bit (x k) (y l)) +
        (bit (x l) (y i) + bit (x l) (y i)) +
        (bit (x l) (y j) + bit (x l) (y j)) +
        (bit (x l) (y k) + bit (x l) (y k)) := by ac_rfl
    _ = 0 := by simp only [twin_add,add_zero]

end
end Crown

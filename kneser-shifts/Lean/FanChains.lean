import FanBase
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
open Finset

namespace Fan
variable {α : Type*} [DecidableEq α]
variable {U W P : Finset α} {C : Finset (Face α)} {X Y : Face α}

theorem sub.support (h : sub X Y) : supp X ⊆ supp Y :=
  union_subset_union h.1 h.2

omit [DecidableEq α] in
theorem sub.transitive {Z : Face α} (h : sub X Y) (k : sub Y Z) : sub X Z :=
  ⟨Subset.trans h.1 k.1, Subset.trans h.2 k.2⟩

theorem sub.eq_of_card_ge (h : sub X Y) (hy : Disjoint Y.1 Y.2)
    (he : (supp Y).card ≤ (supp X).card) : X = Y := by
  have heq := eq_of_subset_of_card_le h.support he
  have hdis := disjoint_left.mp hy
  have h1 : Y.1 ⊆ X.1 := by
    intro i hi
    have hi' : i ∈ supp X := heq.symm ▸ (show i ∈ supp Y from mem_union.mpr (.inl hi))
    exact (mem_union.mp hi').resolve_right fun e => hdis hi (h.2 e)
  have h2 : Y.2 ⊆ X.2 := by
    intro i hi
    have hi' : i ∈ supp X := heq.symm ▸ (show i ∈ supp Y from mem_union.mpr (.inr hi))
    exact (mem_union.mp hi').resolve_left fun e => hdis (h.1 e) hi
  exact Prod.ext (Subset.antisymm h.1 h1) (Subset.antisymm h.2 h2)

theorem Full.injective (h : Full U C) :
    Set.InjOn (fun X => (supp X).card) (C : Set (Face α)) := by
  intro X hx Y hy he
  rcases h.2.1 X hx Y hy with hxy | hyx
  · exact hxy.eq_of_card_ge (h.1 Y hy).1 he.ge
  · exact (hyx.eq_of_card_ge (h.1 X hx).1 he.le).symm

theorem Full.spectrum (h : Full U C) :
    C.image (fun X => (supp X).card) = Icc 1 U.card := by
  apply eq_of_subset_of_card_le
  · intro n hn
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hn
    obtain ⟨_,hp,hs⟩ := h.1 X hx
    exact mem_Icc.mpr ⟨card_pos.mpr hp, card_le_card hs⟩
  · rw [card_image_of_injOn h.injective, h.2.2, Nat.card_Icc]
    omega

theorem Full.at_rank (h : Full U C) {n : ℕ} (hn : 0 < n) (hle : n ≤ U.card) :
    ∃ X ∈ C, (supp X).card = n :=
  mem_image.mp (h.spectrum.symm ▸ (show n ∈ Icc 1 U.card from mem_Icc.mpr ⟨hn, hle⟩))

theorem Full.monotone (h : Full U C) (hx : X ∈ C) (hy : Y ∈ C)
    (hle : (supp X).card ≤ (supp Y).card) : sub X Y := by
  rcases h.2.1 X hx Y hy with hxy | hyx
  · exact hxy
  · rw [hyx.eq_of_card_ge (h.1 X hx).1 hle]
    exact ⟨Subset.rfl, Subset.rfl⟩

theorem Full.top (h : Full U C) (hu : U.Nonempty) : ∃ X ∈ C, supp X = U := by
  obtain ⟨X,hx,he⟩ := h.at_rank (card_pos.mpr hu) le_rfl
  exact ⟨X,hx,eq_of_subset_of_card_le (h.1 X hx).2.2 he.ge⟩

end Fan


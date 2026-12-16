import FanBoundary

/-! Alternating labels as mod-two cochains. -/

open Finset
namespace Fan

variable {α : Type*} [DecidableEq α]
variable {U : Finset α} {C D : Finset (Face α)} {X Y : Face α} {L : Face α → Label}

def Compatible (L : Face α → Label) (C : Finset (Face α)) : Prop :=
  ∀ X ∈ C, ∀ Y ∈ C, (L X).1 = (L Y).1 → (L X).2 = (L Y).2

omit [DecidableEq α] in
theorem Compatible.subset (h : Compatible L C) (hs : D ⊆ C) : Compatible L D :=
  fun X hx Y hy => h X (hs hx) Y (hs hy)

theorem Full.compatible (hc : Full U C) (h : Admissible U L) : Compatible L C := by
  intro X hx Y hy e
  rcases hc.2.1 _ hx _ hy with hxy | hyx
  · exact h.coherent X Y (hc.1 _ hx) (hc.1 _ hy) hxy e
  · exact (h.coherent Y X (hc.1 _ hy) (hc.1 _ hx) hyx e.symm).symm

def tone (s : Bool) (n : ℕ) : Bool := if n % 2 = 0 then s else !s

@[simp] theorem tone_zero (s : Bool) : tone s 0 = s := rfl

theorem tone_succ (s : Bool) (n : ℕ) : tone s (n+1) = tone (!s) n := by
  unfold tone
  split_ifs <;> first | omega | rfl | simp

theorem tone_neg (s : Bool) (n : ℕ) : tone (!s) n = !(tone s n) := by
  unfold tone
  split <;> rfl

def pos (L : Face α → Label) (C : Finset (Face α)) (X : Face α) : ℕ :=
  (C.filter (fun Y => (L Y).1 < (L X).1)).card

def Pattern (L : Face α → Label) (s : Bool) (C : Finset (Face α)) : Prop :=
  Set.InjOn (fun X => (L X).1) (C : Set (Face α)) ∧
    ∀ X ∈ C, (L X).2 = tone s (pos L C X)

noncomputable def A (L : Face α → Label) (s : Bool) (C : Finset (Face α)) : F := by
  classical
  exact if Pattern L s C then 1 else 0

omit [DecidableEq α] in
theorem pattern_true (L : Face α → Label) (C : Finset (Face α)) :
    Pattern L true C ↔ Alt L C := by
  have aux (n : ℕ) : tone true n = decide (n % 2 = 0) := by
    unfold tone
    split <;> simp_all
  simp only [Pattern, Alt, aux, pos]

omit [DecidableEq α] in
theorem pos_min (h : ∀ Y ∈ C, (L X).1 ≤ (L Y).1) : pos L C X = 0 := by
  rw [pos, card_eq_zero, filter_eq_empty_iff]
  exact fun Y hy => not_lt_of_ge (h Y hy)

theorem pos_step (hx : X ∉ C) (hlt : (L X).1 < (L Y).1) :
    pos L (insert X C) Y = pos L C Y + 1 := by
  unfold pos
  rw [filter_insert, ite_eq_left hlt, card_insert_of_notMem]
  exact fun h => hx (mem_filter.mp h).1

/-- Removing a vertex of least magnitude flips the prescribed starting sign.
If there is a tie, coherence ensures both sides fail together. -/
theorem pattern_min (s : Bool) (hx : X ∉ C) (h : Compatible L (insert X C))
    (hm : ∀ Y ∈ C, (L X).1 ≤ (L Y).1) :
    Pattern L s (insert X C) ↔ (L X).2 = s ∧ Pattern L (!s) C := by
  have p0 : pos L (insert X C) X = 0 := by
    apply pos_min
    intro Y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact le_rfl
    exact hm Y hy
  have hX := mem_insert_self X C
  constructor
  · rintro ⟨hinj,hs⟩
    refine ⟨by simpa only [p0, tone_zero] using hs X hX,
      hinj.mono (by exact_mod_cast subset_insert X C), ?_⟩
    intro Y hy
    have hY : Y ∈ insert X C := mem_insert_of_mem hy
    have hlt : (L X).1 < (L Y).1 := lt_of_le_of_ne (hm Y hy) fun e =>
      hx ((hinj hX hY e).symm ▸ hy)
    simpa only [pos_step hx hlt, tone_succ] using hs Y hY
  · rintro ⟨hs,hinj,hc⟩
    have hlt (Y) (hy : Y ∈ C) : (L X).1 < (L Y).1 := by
      apply lt_of_le_of_ne (hm Y hy)
      intro e
      have pY : pos L C Y = 0 := pos_min fun Z hz => e ▸ hm Z hz
      have he := h _ hX _ (mem_insert_of_mem hy) e
      rw [hs,hc Y hy,pY,tone_zero] at he
      cases s <;> contradiction
    refine ⟨?_, ?_⟩
    · rw [coe_insert, Set.injOn_insert (show X ∉ (C : Set _) from hx)]
      refine ⟨hinj, ?_⟩
      rintro ⟨Y,hy,he⟩
      exact (hlt _ hy).ne he.symm
    · intro Y hy
      rcases mem_insert.mp hy with rfl | hy
      · rwa [p0, tone_zero]
      rw [pos_step hx (hlt _ hy), tone_succ]
      exact hc Y hy

theorem A_min (s : Bool) (hx : X ∉ C) (h : Compatible L (insert X C))
    (hm : ∀ Y ∈ C, (L X).1 ≤ (L Y).1) :
    A L s (insert X C) = if (L X).2 = s then A L (!s) C else 0 := by
  classical
  unfold A
  simp only [pattern_min s hx h hm, ite_and]

omit [DecidableEq α] in
@[simp] theorem A_empty (L : Face α → Label) (s : Bool) : A L s ∅ = 1 := by
  simp [A, Pattern]

/-- A cochain identity: summing positive alternating deletions equals the
sum of both possible starting signs on the whole chain. -/
theorem alternating_boundary (s : Bool) (h : Compatible L C) :
    boundary (A L s) C = A L s C + A L (!s) C := by
  induction C using Finset.strongInductionOn generalizing s with
  | _ C ih =>
    rcases C.eq_empty_or_nonempty with rfl | hc
    · simp only [boundary, sum_empty, A_empty, CharTwo.add_self_eq_zero]
    obtain ⟨X,hx,hmin⟩ := exists_min_image C (fun X => (L X).1) hc
    let D := C.erase X
    have he : insert X D = C := insert_erase hx
    have hx' : X ∉ D := notMem_erase X C
    have hi : Compatible L (insert X D) := he.symm ▸ h
    have hm : ∀ Y ∈ D, (L X).1 ≤ (L Y).1 := fun Y hy => hmin Y (mem_erase.mp hy).2
    have he' :
        boundary (fun E => A L s (insert X E)) D =
          if (L X).2 = s then boundary (A L (!s)) D else 0 := by
      unfold boundary
      have hstep (Y) (_hy : Y ∈ D) :
          A L s (insert X (D.erase Y)) =
            if (L X).2 = s then A L (!s) (D.erase Y) else 0 :=
        A_min s (fun hx => hx' (erase_subset Y D hx))
          (hi.subset (insert_subset_insert X (erase_subset Y D)))
          (fun Z hz => hm Z (erase_subset Y D hz))
      rw [sum_congr rfl hstep]
      split <;> simp_all only [↓reduceIte, sum_const_zero]
    have ih' := ih D (erase_ssubset hx) (!s) (h.subset (erase_subset X C))
    rw [← he, boundary_insert (A L s) hx', he', ih',
      A_min s hx' hi hm, A_min (!s) hx' hi hm, Bool.not_not]
    by_cases hs : (L X).2 = s
    · have hn : (L X).2 ≠ !s := by rw [hs]; cases s <;> decide
      rw [ite_eq_left hs, ite_eq_left hs, ite_eq_right hn, add_zero, add_left_comm,
        CharTwo.add_self_eq_zero, add_zero]
    · have hn : (L X).2 = !s := by cases s <;> cases e : (L X).2 <;> simp_all
      rw [ite_eq_right hs, ite_eq_right hs, ite_eq_left hn, add_zero, zero_add]

def reflect (C : Finset (Face α)) := C.image Prod.swap

@[simp] theorem reflect_reflect (C : Finset (Face α)) : reflect (reflect C) = C := by
  simp [reflect, image_image, Function.comp_def]

theorem Valid.flip (h : Valid U X) : Valid U X.swap := by
  have e : supp X.swap = supp X := union_comm _ _
  exact ⟨h.1.symm, e.symm ▸ h.2.1, e.symm ▸ h.2.2⟩

omit [DecidableEq α] in
theorem sub.flip (h : sub X Y) : sub X.swap Y.swap := ⟨h.2,h.1⟩

theorem Full.flip (h : Full U C) : Full U (reflect C) := by
  refine ⟨?_,?_,?_⟩
  · intro X hx
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
    exact (h.1 _ hy).flip
  · intro X' hx' Y' hy'
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hx'
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hy'
    exact (h.2.1 _ hx _ hy).imp sub.flip sub.flip
  · rw [reflect, card_image_of_injective _ Prod.swap_injective, h.2.2]

theorem pattern_flip {s : Bool} (h : Admissible U L) (hc : Full U C) (hp : Pattern L s C) :
    Pattern L (!s) (reflect C) := by
  have key (X) (hx : X ∈ C) := h.opposite X (hc.1 X hx)
  constructor
  · intro X' hx' Y' hy' he
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hx'
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hy'
    change (L X.swap).1 = (L Y.swap).1 at he
    rw [key X hx,key Y hy] at he
    exact congrArg Prod.swap (hp.1 hx hy he)
  · intro X' hx'
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hx'
    have e : (reflect C).filter (fun Y => (L Y).1 < (L X.swap).1) =
        reflect (C.filter (fun Y => (L Y).1 < (L X).1)) := by
      ext Y
      constructor
      · intro hY
        obtain ⟨hy,hl⟩ := mem_filter.mp hY
        obtain ⟨Z,hz,rfl⟩ := mem_image.mp hy
        rw [key Z hz, key X hx] at hl
        exact mem_image.mpr ⟨Z,mem_filter.mpr ⟨hz,hl⟩,rfl⟩
      · intro hY
        obtain ⟨Z,hz,rfl⟩ := mem_image.mp hY
        obtain ⟨hz,hl⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨mem_image_of_mem _ hz, by rw [key Z hz,key X hx]; exact hl⟩
    have ep : pos L (reflect C) X.swap = pos L C X := by
      rw [pos, e, reflect, card_image_of_injective _ Prod.swap_injective]
      rfl
    rw [ep, tone_neg, key X hx, hp.2 _ hx]

theorem A_flip (s : Bool) (h : Admissible U L) (hc : Full U C) :
    A L s (reflect C) = A L (!s) C := by
  classical
  have e : Pattern L s (reflect C) ↔ Pattern L (!s) C := by
    constructor
    · intro hs
      simpa only [reflect_reflect] using pattern_flip h hc.flip hs
    · intro hs
      simpa only [Bool.not_not] using pattern_flip h hc hs
  simp only [A, e]

end Fan


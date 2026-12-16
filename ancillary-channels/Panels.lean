import Ancillary

/-!
# A sharp unconditional panel bound for three nine-letter channels

One independent first-coordinate panel leaves a multiset of pairs of
nine-letter labels. If any middle letter is absent, the others split into
two independent four-letter windows, each supporting at most four rows.
Otherwise, choose one row for each middle letter. A short finite obstruction
rules this out even when the selected last letters need not be distinct.

The finite obstructions are evaluated by the kernel. In particular, neither
the enumeration at 17 rows nor the template classification at 18 rows is
needed for the upper bound proved here.
-/

namespace Ancillary

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def hit (a b c : Fin 9) : Prop :=
  contact 9 a.val b.val ∨ contact 9 b.val c.val ∨ contact 9 c.val a.val

private instance (a b c : Fin 9) : Decidable (hit a b c) := by
  unfold hit contact
  infer_instance

set_option synthInstance.maxSize 16384

private theorem five_forbidden : ∀ b c d e : Fin 9,
    hit 0 b c → hit 0 b d → hit 0 c d → hit b c d → hit 0 b e →
    hit 0 c e → hit b c e → hit 0 d e → hit b d e → hit c d e → False := by
  decide +kernel

/- Enumerate the possible last letters in cyclic step-two order of the middle
letters. The first last letter has been translated to 0. Whenever three middle
letters are independent, their last letters must contain a contact. The order
of the implications allows the kernel to discard partial assignments early. -/
private theorem barrier :
    ∀ z2 : Fin 9,
    ∀ z4 : Fin 9,
    hit 0 z2 z4 →
    ∀ z6 : Fin 9,
    hit 0 z2 z6 →
    hit 0 z4 z6 →
    hit z2 z4 z6 →
    ∀ z8 : Fin 9,
    hit z2 z4 z8 →
    hit z2 z6 z8 →
    hit z4 z6 z8 →
    ∀ z1 : Fin 9,
    hit z4 z6 z1 →
    hit z4 z8 z1 →
    hit z6 z8 z1 →
    ∀ z3 : Fin 9,
    hit 0 z6 z3 →
    hit z6 z8 z3 →
    hit z6 z1 z3 →
    hit z8 z1 z3 →
    ∀ z5 : Fin 9,
    hit 0 z2 z5 →
    hit z2 z8 z5 →
    hit z8 z1 z5 →
    hit 0 z3 z5 →
    hit z8 z3 z5 →
    hit z1 z3 z5 →
    ∀ z7 : Fin 9,
    hit 0 z2 z7 →
    hit 0 z4 z7 →
    hit z2 z4 z7 →
    hit z4 z1 z7 →
    hit 0 z3 z7 →
    hit z1 z3 z7 →
    hit 0 z5 z7 →
    hit z2 z5 z7 →
    hit z1 z5 z7 →
    hit z3 z5 z7 →
    False := by
  decide +kernel

private theorem shifted : ∀ a b t : Fin 9, contact 9 a.val b.val →
    contact 9 (a-t).val (b-t).val := by unfold contact; decide +kernel

private def norm {n : Nat} [NeZero n] (z : Fin n → Fin 9) (i : Fin n) : Fin 9 :=
  if i = 0 then 0 else z i - z 0

private theorem norm_hit {n : Nat} [NeZero n] (z : Fin n → Fin 9) {i j k : Fin n}
    (h : hit (z i) (z j) (z k)) : hit (norm z i) (norm z j) (norm z k) := by
  have e : ∀ r, norm z r = z r - z 0 := by
    intro r
    unfold norm
    split
    · subst r; exact Fin.sub_self.symm
    · rfl
  rw [e,e,e]
  rcases h with v | v | v
  · exact Or.inl (shifted _ _ _ v)
  · exact Or.inr (Or.inl (shifted _ _ _ v))
  · exact Or.inr (Or.inr (shifted _ _ _ v))

private theorem no_five (z : Fin 5 → Fin 9)
    (law : ∀ i j k, i ≠ j → j ≠ k → k ≠ i → hit (z i) (z j) (z k)) : False := by
  have h (i j k : Fin 5) (h : i < j ∧ j < k) :
      hit (norm z i) (norm z j) (norm z k) :=
    norm_hit z (law i j k (by omega) (by omega) (by omega))
  exact five_forbidden (norm z 1) (norm z 2) (norm z 3) (norm z 4)
    (h 0 1 2 (by decide)) (h 0 1 3 (by decide)) (h 0 2 3 (by decide))
    (h 1 2 3 (by decide)) (h 0 1 4 (by decide)) (h 0 2 4 (by decide))
    (h 1 2 4 (by decide)) (h 0 3 4 (by decide)) (h 1 3 4 (by decide))
    (h 2 3 4 (by decide))

private theorem no_nine (z : Fin 9 → Fin 9)
    (law : ∀ i j k, i ≠ j → j ≠ k → k ≠ i → ¬ hit i j k →
      hit (z i) (z j) (z k)) : False := by
  let g := norm z
  have h (i j k : Fin 9) (u : i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ ¬ hit i j k) :
      hit (g i) (g j) (g k) :=
    norm_hit z (law i j k u.1 u.2.1 u.2.2.1 u.2.2.2)
  exact barrier
    (g 2)
    (g 4)
    (h 0 2 4 (by decide))
    (g 6)
    (h 0 2 6 (by decide))
    (h 0 4 6 (by decide))
    (h 2 4 6 (by decide))
    (g 8)
    (h 2 4 8 (by decide))
    (h 2 6 8 (by decide))
    (h 4 6 8 (by decide))
    (g 1)
    (h 4 6 1 (by decide))
    (h 4 8 1 (by decide))
    (h 6 8 1 (by decide))
    (g 3)
    (h 0 6 3 (by decide))
    (h 6 8 3 (by decide))
    (h 6 1 3 (by decide))
    (h 8 1 3 (by decide))
    (g 5)
    (h 0 2 5 (by decide))
    (h 2 8 5 (by decide))
    (h 8 1 5 (by decide))
    (h 0 3 5 (by decide))
    (h 8 3 5 (by decide))
    (h 1 3 5 (by decide))
    (g 7)
    (h 0 2 7 (by decide))
    (h 0 4 7 (by decide))
    (h 2 4 7 (by decide))
    (h 4 1 7 (by decide))
    (h 0 3 7 (by decide))
    (h 1 3 7 (by decide))
    (h 0 5 7 (by decide))
    (h 2 5 7 (by decide))
    (h 1 5 7 (by decide))
    (h 3 5 7 (by decide))

private def inside (t a : Fin 9) : Bool := indicator a.val t.val == 1

private theorem silent : ∀ t a b : Fin 9, inside t a = true →
    inside t b = true → ¬ contact 9 a.val b.val := by
  unfold contact; decide +kernel

private theorem split_letters : ∀ t a b : Fin 9,
    a ≠ t → b ≠ t → inside (t+1) a = false → inside (t+1) b = false →
    ¬ contact 9 a.val b.val := by
  unfold contact; decide +kernel

private theorem partition_length {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun i => !p i).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases e : p x <;> simp [e] <;> omega

private theorem max_four {α : Type} (z : α → Fin 9)
    (l : List α) (nd : l.Nodup)
    (law : ∀ i ∈ l, ∀ j ∈ l, ∀ k ∈ l, i ≠ j → j ≠ k → k ≠ i →
      hit (z i) (z j) (z k)) : l.length ≤ 4 := by
  apply Classical.byContradiction
  intro h
  let u (i : Fin 5) := l[i.val]'(by omega)
  have um (i : Fin 5) : u i ∈ l := List.getElem_mem _
  have ui {i j : Fin 5} (ij : i ≠ j) : u i ≠ u j := by
    intro e
    exact ij (Fin.ext (nd.getElem_inj.mp e))
  exact no_five (fun i => z (u i)) (fun i j k ij jk ki =>
    law _ (um i) _ (um j) _ (um k) (ui ij) (ui jk) (ui ki))

private theorem max_eight {α : Type} (y z : α → Fin 9)
    (l : List α) (nd : l.Nodup)
    (law : ∀ i ∈ l, ∀ j ∈ l, ∀ k ∈ l, i ≠ j → j ≠ k → k ≠ i →
      ¬ hit (y i) (y j) (y k) → hit (z i) (z j) (z k)) :
    l.length ≤ 8 := by
  apply Classical.byContradiction
  intro h
  have cap (p : α → Bool)
      (sil : ∀ i ∈ l, ∀ j ∈ l, p i = true → p j = true →
        ¬ contact 9 (y i).val (y j).val) :
      (l.filter p).length ≤ 4 := by
    apply max_four z _ (List.filter_sublist.nodup nd)
    intro i hi j hj k hk ij jk ki
    obtain ⟨im, ip⟩ := List.mem_filter.mp hi
    obtain ⟨jm, jp⟩ := List.mem_filter.mp hj
    obtain ⟨km, kp⟩ := List.mem_filter.mp hk
    apply law i im j jm k km ij jk ki
    rintro (v | v | v)
    · exact sil i im j jm ip jp v
    · exact sil j jm k km jp kp v
    · exact sil k km i im kp ip v
  have surj (t : Fin 9) : ∃ i ∈ l, y i = t := by
    apply Classical.byContradiction
    intro ht
    have miss (i : α) (im : i ∈ l) : y i ≠ t := fun e => ht ⟨i, im, e⟩
    let p (i : α) := inside (t+1) (y i)
    have u := cap p (fun i _ j _ => silent _ _ _)
    have v := cap (fun i => !p i) (by
      intro i hi j hj ip jp
      exact split_letters t _ _ (miss _ hi) (miss _ hj)
        (by simpa only [p, Bool.not_eq_true'] using ip)
        (by simpa only [p, Bool.not_eq_true'] using jp))
    have e := partition_length l p
    omega
  let g (t : Fin 9) := (surj t).choose
  have gm (t : Fin 9) : g t ∈ l := (surj t).choose_spec.1
  have gy (t : Fin 9) : y (g t) = t := (surj t).choose_spec.2
  have gi {a b : Fin 9} (ab : a ≠ b) : g a ≠ g b := by
    intro e
    apply ab
    rw [← gy a, ← gy b, e]
  apply no_nine (fun i => z (g i))
  intro a b c ab bc ca bad
  apply law _ (gm a) _ (gm b) _ (gm c) (gi ab) (gi bc) (gi ca)
  rwa [gy,gy,gy]

private theorem panel_length {n : Nat} (f : Fin n → Triple) (t : Fin 9)
    (l : List (Fin n)) : count (l.map f) t.val =
    (l.filter fun i => indicator (f i).x t.val == 1).length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have u : indicator (f i).x t.val = 1 ∨ indicator (f i).x t.val = 0 := by
      unfold indicator; split <;> simp
    simp only [count, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    rcases u with e | e <;> simp [e, Nat.add_comm]

/-- In any four-letter independent first-coordinate panel the other two
coordinates support at most eight rows, with multiplicities retained. -/
theorem panels_proved : panelBound := by
  intro n f hf ht t
  let x (i : Fin n) : Fin 9 := ⟨(f i).x,(hf i).1⟩
  let y (i : Fin n) : Fin 9 := ⟨(f i).y,(hf i).2.1⟩
  let z (i : Fin n) : Fin 9 := ⟨(f i).z,(hf i).2.2⟩
  rw [panel_length]
  apply max_eight y z _ (List.filter_sublist.nodup (List.nodup_finRange n))
  intro i hi j hj k hk ij jk ki
  have ip : inside t (x i) = true := (List.mem_filter.mp hi).2
  have jp : inside t (x j) = true := (List.mem_filter.mp hj).2
  have kp : inside t (x k) = true := (List.mem_filter.mp hk).2
  have near' (a b : Fin n) (e : a ≠ b) (a' : inside t (x a) = true)
      (b' : inside t (x b) = true)
      (ny : ¬ contact 9 (y a).val (y b).val)
      (nz : ¬ contact 9 (z a).val (z b).val) : near f a b := by
    refine ⟨e, ?_⟩
    rintro (v | v | v)
    · exact silent _ _ _ a' b' v
    · exact ny v
    · exact nz v
  intro bad
  apply Classical.byContradiction
  intro nb
  exact ht i j k
    (near' _ _ ij ip jp (fun v => bad (.inl v)) (fun v => nb (.inl v)))
    (near' _ _ jk jp kp (fun v => bad (.inr (.inl v))) (fun v => nb (.inr (.inl v))))
    (near' _ _ ki kp ip (fun v => bad (.inr (.inr v))) (fun v => nb (.inr (.inr v))))

/-- No finite-search hypotheses on auxiliary graphs or templates are used. -/
theorem unconditional_upper18 {V : Type} {E : Edge V} (free : triangleFree E)
    {n : Nat} (code : admits E n) : n ≤ 18 :=
  upper18 free panels_proved code

#print axioms panels_proved
#print axioms unconditional_upper18

end Ancillary


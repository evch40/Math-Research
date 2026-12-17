import BFMyc

/-!
The signed winding of the horizontal cycle cannot extend over the
squares of the generalized Mycielskian.  The identity used here is a
zigzag lift: replacing every second vertex by a vertex one layer up
preserves the total.  At the top, the two contributions cancel.
-/

namespace BFN

open Finset

private theorem sum_shift {h : ℕ} (f : ZMod (2*h+1) → ℤ) :
    (∑ z, f (z+1)) = ∑ z, f z :=
  Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)

private theorem odd_cycle {h : ℕ} (f : ZMod (2*h+1) → ℤ)
    (p : ∀ z, f z % 2 = 1) : (∑ z, f z) ≠ 0 := by
  have a : ∀ s : Finset (ZMod (2*h+1)), (∑ z ∈ s, f z) % 2 = (s.card : ℤ) % 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert z s hz ih =>
      rw [sum_insert hz, card_insert_of_notMem hz, Int.natCast_add, Int.natCast_one]
      have := p z
      omega
  specialize a univ
  rw [card_univ, ZMod.card] at a
  omega

theorem square_contradiction {V : Type*} {E : V → V → Prop} {h : ℕ}
    (hh : 0 < h) (v : ℕ → ZMod (2*h+1) → V)
    (top : ∀ z, v h z = v h 0)
    (up : ∀ i, i < h → ∀ z, E (v i z) (v (i+1) (z+1)))
    (down : ∀ i, i < h → ∀ z, E (v i z) (v (i-1) (z+1)))
    (sym : ∀ ⦃x y⦄, E x y → E y x)
    (w : V → V → ℤ)
    (odd : ∀ x y, E x y → w x y % 2 = 1)
    (anti : ∀ x y, E x y → w x y = -w y x)
    (square : ∀ x y z t, E x y → E y z → E z t → E t x →
      w x y + w y z + w z t + w t x = 0) : False := by
  let f (i j : ℕ) (z : ZMod (2*h+1)) := w (v i z) (v j (z+1))
  let T (i : ℕ) := (∑ z, f i (i-1) z) + ∑ z, f (i-1) i z
  have high : ∀ i, i ≤ h → ∀ z, E (v (i-1) z) (v i (z+1)) := by
    rintro (_|i) hi z
    · exact down 0 hh z
    · exact up i hi z
  have a : T h = 0 := by
    let g (z : ZMod (2*h+1)) := w (v h 0) (v (h-1) z)
    have q : f h (h-1) = fun z => g (z+1) := by
      funext z
      dsimp [f,g]
      rw [top z]
    have r : f (h-1) h = fun z => -g z := by
      funext z
      dsimp [f,g]
      rw [anti _ _ (high h le_rfl z), top (z+1)]
    dsimp [T]
    rw [q,r,sum_shift g,Finset.sum_neg_distrib, add_neg_cancel]
  have low : ∀ i, i < h → ∀ z, E (v (i+1) z) (v i (z+1)) := by
    intro i hi z
    by_cases j : i+1 < h
    · exact down (i+1) j z
    · have eq : i+1=h := by omega
      have hz := sym (up i hi (z+1))
      rw [eq, top _] at hz
      rw [eq, top _]
      exact hz
  have step : ∀ i, i < h → T i = T (i+1) := by
    intro i hi
    have loc (z : ZMod (2*h+1)) :
        f i (i-1) z + f (i-1) i (z+1) = f i (i+1) z + f (i+1) i (z+1) := by
      have d := down i hi z
      have e := high i hi.le (z+1)
      have u := up i hi z
      have m := low i hi (z+1)
      have p := square _ _ _ _ d e (sym m) (sym u)
      rw [anti _ _ (sym m), anti _ _ (sym u)] at p
      dsimp [f]
      omega
    have c := Finset.sum_congr (s₁ := univ) rfl (fun z _ => loc z)
    rw [sum_add_distrib, sum_add_distrib, sum_shift, sum_shift] at c
    dsimp [T]
    exact c.trans (add_comm _ _)
  have b (i : ℕ) (hi : i ≤ h) : T 0 = T i := by
    induction i with
    | zero => rfl
    | succ i ih => exact (ih (by omega)).trans (step i hi)
  have q := (b h le_rfl).trans a
  have r := odd_cycle (f 0 0) (fun z => odd _ _ (down 0 hh z))
  dsimp [T] at q
  omega

theorem winding {h : ℕ} (hh : 0<h) (w : MV h → MV h → ℤ)
    (odd : ∀ x y, ME h x y → w x y % 2 = 1)
    (anti : ∀ x y, ME h x y → w x y = -w y x)
    (square : ∀ x y z t, ME h x y → ME h y z → ME h z t → ME h t x →
      w x y + w y z + w z t + w t x = 0) : False :=
  square_contradiction hh (level h) (fun _ => by simp [level]) (fun _ hi => up hi)
    (fun _ hi => down hi) msym w odd anti square

#print axioms winding
end BFN

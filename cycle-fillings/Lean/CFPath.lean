import CFTrace

/-! Simple sphere paths, obtained by following unit edges inside the sphere. -/
open Finset
open scoped Classical
namespace CycleFill
namespace Metric
variable {n : ℕ} [NeZero n] {V : Type*} (G : Metric n V)

inductive Reach (t : ZMod n) (r : ℕ) : ℕ → V → Prop where
 | first : Reach t r 0 (G.c (t-r))
 | more {m : ℕ} {x y : V} (u : Reach t r m x) (h : G.d (G.c t) y = r)
       (step : G.d x y = 1) : Reach t r (m+1) y

variable {G} {t : ZMod n} {r p : ℕ} {v : V}
theorem Reach.bounds (u : G.Reach t r p v) (hr : r≤n/2) :
    G.d (G.c t) v = r ∧ G.d (G.c (t-r)) v ≤ p := by
  induction u with
  | first => exact ⟨G.nearL _ hr, (G.diag _).le⟩
  | @more m x y _ h step ih =>
    have := G.tri (G.c (t-r)) x y
    exact ⟨h, by omega⟩

theorem Reach.stages (u : G.Reach t r p v)
    (hm : ∀ m, G.Reach t r m v → p ≤ m) :
    ∀ j≤p, ∃ x, G.Reach t r j x ∧ G.d v x ≤ p-j ∧
                  ∀ m, G.Reach t r m x → j ≤ m := by
  induction u with
  | first =>
    intro j hj
    obtain rfl : j=0 := by omega
    exact ⟨_,.first,by rw [G.diag],hm⟩
  | @more m x y u h step ih =>
    intro j hj
    by_cases hj' : j=m+1
    · subst j
      exact ⟨y,u.more h step,by rw [G.diag]; omega,hm⟩
    have min' : ∀ k, G.Reach t r k x → m≤k := by
      intro k z
      have := hm _ (z.more h step)
      omega
    obtain ⟨w,hw,hd,mw⟩ := ih min' j (by omega)
    refine ⟨w,hw,?_,mw⟩
    have := G.tri y x w
    rw [G.sym y x] at this
    omega

variable [Fintype V]

theorem has_path (K : Faces G) (t : ZMod n) (r : ℕ) (hr : r≤n/2) :
    ∃ p f, G.Path t r p f := by
  have h : ∃ p, G.Reach t r p (G.c (t+r)) := by
    by_cases hh : 0<r ∧ 2*r<n
    · apply K.across t hh.1 hh.2 (fun x => ∃ p, G.Reach t r p x)
      · rintro x ⟨p,u⟩
        exact (u.bounds hr).1
      · exact ⟨0,.first⟩
      · rintro x y ⟨m,u⟩ d a
        exact ⟨m+1,u.more d a⟩
    · have l : ((↑r : ZMod n) + ↑r) = 0 := by
        rw [← Nat.cast_add]
        rcases (show r+r=0 ∨ r+r=n by omega) with e|e
        · rw [e,Nat.cast_zero]
        · rw [e,ZMod.natCast_self]
      have e : t+r=t-r := by
        rw [eq_sub_iff_add_eq,add_assoc,l,add_zero]
      rw [e]
      exact ⟨0,.first⟩
  let p := Nat.find h
  have u : G.Reach t r p (G.c (t+r)) := Nat.find_spec h
  have hm : ∀ m, G.Reach t r m (G.c (t+r)) → p≤m := fun _ z => Nat.find_min' h z
  have a := u.stages hm
  let f := fun i => if h : i≤p then (a i h).choose else G.c t
  have hf : ∀ i, i≤p → G.Reach t r i (f i) ∧ G.d (G.c (t+r)) (f i) ≤ p-i ∧
                  ∀ m, G.Reach t r m (f i) → i ≤ m := by
    intro i hi
    simp [f,hi]
    exact (a i hi).choose_spec
  refine ⟨p,f,fun i hi => ((hf i hi).1.bounds hr).1,fun i hi => ((hf i hi).1.bounds hr).2,
    fun i hi => (hf i hi).2.1,?_⟩
  intro i j hi hj e
  apply le_antisymm
  · apply (hf i hi).2.2
    rw [e]; exact (hf j hj).1
  · apply (hf j hj).2.2
    rw [← e]; exact (hf i hi).1

theorem system_exists (K : Faces G) : Nonempty G.System := by
  have h : ∀ t r, ∃ p f, r≤n/2 → G.Path t r p f := by
    intro t r
    by_cases hr : r≤n/2
    · obtain ⟨p,f,s⟩ := has_path K t r hr
      exact ⟨p,f,fun _ => s⟩
    · exact ⟨0,fun _=> G.c t,fun z => (hr z).elim⟩
  exact ⟨⟨fun t r => (h t r).choose,fun t r => (h t r).choose_spec.choose,
    fun t r => (h t r).choose_spec.choose_spec⟩⟩

#print axioms system_exists
end Metric
end CycleFill

import BFChain

/-!
# Lifting a shortest odd cycle

The graph relation may have any finite vertex type. A shortest odd
closed walk yields an injective, induced parametrization by residues.
-/

namespace BFN

variable {V : Type*} {E : V → V → Prop} {k ℓ : ℕ}

private def foldIndex (ℓ t : ℕ) : ZMod (2*ℓ+1) :=
  if t ≤ 2*ℓ then t else if t%2=1 then 0 else 1

private theorem fold_step (ℓ i : ℕ) : foldIndex ℓ (i+1) = foldIndex ℓ i + 1 ∨
    foldIndex ℓ i = foldIndex ℓ (i+1) + 1 := by
  rcases lt_trichotomy i (2*ℓ) with lt|rfl|gt
  · left
    simp [foldIndex,lt.le,lt]
  · left
    have p : (2*ℓ+1)%2=1 := by omega
    simp only [foldIndex,p,show ¬2*ℓ+1≤2*ℓ by omega,ite_false,le_refl,ite_true]
    simpa only [Nat.cast_add,Nat.cast_one] using (ZMod.natCast_self (2*ℓ+1)).symm
  · have a : ¬ i ≤ 2*ℓ := by omega
    have b : ¬ i+1 ≤ 2*ℓ := by omega
    by_cases h : i%2=1
    · left
      simp [foldIndex,a,b,h,show ¬(i+1)%2=1 by omega]
    · right
      simp [foldIndex,a,b,h,show (i+1)%2=1 by omega]

theorem shorten (hlk : ℓ ≤ k) (hc : Chart E k) : Chart E ℓ := by
  obtain ⟨f,hf⟩ := hc
  let g (i : ZMod (2*k+1)) := foldIndex ℓ i.val
  have step (i : ZMod (2*k+1)) : g (i+1) = g i + 1 ∨ g i = g (i+1) + 1 := by
    have hi := ZMod.val_lt i
    have a : g (i+1) = foldIndex ℓ (i.val+1) := by
      unfold g
      rw [show i+1=((i.val+1:ℕ):ZMod (2*k+1)) by simp, ZMod.val_natCast]
      by_cases h : i.val+1 < 2*k+1
      · rw [Nat.mod_eq_of_lt h]
      · rw [show i.val+1=2*k+1 by omega,Nat.mod_self]
        simp [foldIndex,show ¬2*k+1≤2*ℓ by omega,show (2*k+1)%2=1 by omega]
    rw [a]
    exact fold_step ℓ i.val
  refine ⟨fun x => g (f x),?_⟩
  intro x y e
  dsimp only
  rcases hf e with h|h
  · rw [h]
    exact step _
  · rw [h]
    exact (step _).symm

theorem no_chord {u v : V} {m n : ℕ} (sym : ∀ ⦃x y⦄, E x y → E y x)
    (hg : OddGirth E k) (p : Walk E m u v) (q : Walk E n u v)
    (len : m+n=2*k+1) (e : E u v) : m=1 ∨ n=1 := by
  by_cases h₀ : k=0
  · omega
  have a : 0 < m := by
    by_contra! h
    have h0 : m = 0 := by omega
    subst m
    have eq := p.zero
    subst v
    have h1 := hg (Walk.single e) (by decide)
    omega
  have b : 0 < n := by
    by_contra! h
    have h0 : n = 0 := by omega
    subst n
    have eq := q.zero
    subst v
    have h1 := hg (Walk.single e) (by decide)
    omega
  by_cases h : (m+1)%2=1
  · have h1 := hg (p.snoc (sym e)) h
    omega
  · have h1 := hg (q.snoc (sym e)) (by omega)
    omega

private theorem sequence {m : ℕ} {x y : V} (p : Walk E m x y) :
    ∃ f : ℕ → V, f 0 = x ∧ f m = y ∧ ∀ i<m, E (f i) (f (i+1)) := by
  induction p with
  | nil x => exact ⟨fun _ => x,rfl,rfl,by simp⟩
  | @cons n x y z e _ ih =>
    obtain ⟨f,hx,hy,s⟩ := ih
    let g (i : ℕ) := match i with
      | 0 => x
      | j+1 => f j
    refine ⟨g,rfl,hy,?_⟩
    rintro (_|i) h
    · change E x (f 0)
      rw [hx]
      exact e
    · exact s i (by omega)

private theorem parameterize {x : V} (p : Walk E (2*k+1) x x) :
    ∃ c : ZMod (2*k+1) → V, ∀ i, E (c i) (c (i+1)) := by
  obtain ⟨f,a,b,s⟩ := sequence p
  refine ⟨fun i => f i.val,?_⟩
  intro i
  have hi := ZMod.val_lt i
  dsimp only
  have w := s i.val hi
  rw [show i+1=((i.val+1:ℕ):ZMod (2*k+1)) by simp, ZMod.val_natCast]
  by_cases h : i.val+1 < 2*k+1
  · rwa [Nat.mod_eq_of_lt h]
  · rw [show i.val+1=2*k+1 by omega] at w ⊢
    rwa [Nat.mod_self,a,← b]

theorem around {g : ℕ} (c : ZMod g → V) (step : ∀ i, E (c i) (c (i+1)))
    (i : ZMod g) (n : ℕ) : Walk E n (c i) (c (i+n)) := by
  induction n with
  | zero => simpa using Walk.nil (E:=E) (c i)
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one,← add_assoc]
    exact ih.snoc (step _)

private theorem twoWays {g : ℕ} [NeZero g] (c : ZMod g → V)
    (step : ∀ i, E (c i) (c (i+1))) (sym : ∀ ⦃x y⦄, E x y → E y x)
    (i j : ZMod g) : ∃ m n : ℕ, m+n=g ∧ m<g ∧ i+m=j ∧ j+n=i ∧
    Walk E m (c i) (c j) ∧ Walk E n (c i) (c j) := by
  let m := (j-i).val
  have hm : m<g := ZMod.val_lt _
  have e : i+m=j := by simp [m]
  have f : j + ((g-m:ℕ) : ZMod g) = i := by
    rw [Nat.cast_sub hm.le,ZMod.natCast_self]
    simp [m]
  refine ⟨m,g-m,by omega,hm,e,f,?_,?_⟩
  · simpa only [e] using around c step i m
  · simpa only [f] using (around c step j (g-m)).reverse sym

theorem shortest [Fintype V] (sym : ∀ ⦃x y⦄, E x y → E y x)
    (hk : 1 ≤ k) (hg : OddGirth E k) (hn : ¬Chart E k) :
    ∃ l, k≤l ∧ OddGirth E l ∧ ¬Chart E l ∧ ∃ c : ZMod (2*l+1) → V,
      Function.Injective c ∧ (∀ i, E (c i) (c (i+1))) ∧
      (∀ i j, E (c i) (c j) → i=j+1 ∨ j=i+1) := by
  classical
  let P (l : ℕ) := ∃ x, Walk E (2*l+1) x x
  have ex : ∃ l, P l := by
    by_contra h
    have he : ∀ ⦃m n x⦄, Route E Finset.univ (2*k) m n x x → n%2=0 := by
      intro m n x r
      by_contra hne
      have e : 2*(n/2)+1=n := by omega
      exact h ⟨n/2,x,e.symm ▸ r.walk⟩
    obtain ⟨c,hc⟩ := Route.labels sym he
    exact hn (extend sym hk (fun x => x ∈ (Finset.univ : Finset V)) (fun _ => false) c
      (fun _ _ h _ _ => (h (Finset.mem_univ _)).elim) hc)
  let l := Nat.find ex
  obtain ⟨x,p⟩ : P l := Nat.find_spec ex
  have hkl : k≤l := by have := hg p (by omega); omega
  have gt : OddGirth E l := by
    intro n y q ho
    have e : 2*(n/2)+1=n := by omega
    have a : P (n/2) := ⟨y,by rwa [e]⟩
    have h : l≤n/2 := Nat.find_min' ex a
    omega
  obtain ⟨c,hc⟩ := parameterize p
  refine ⟨l,hkl,gt,fun h => hn (shorten hkl h),c,?_,hc,?_⟩
  · intro i j eq
    obtain ⟨m,n,h,t,a,b,u,v⟩ := twoWays c hc sym i j
    rw [eq] at u v
    have hm : m=0 := by
      by_cases e : m%2=1
      · have := gt u e
        omega
      · have := gt v (by omega)
        omega
    simpa [hm] using a
  · intro i j e
    obtain ⟨m,n,h,t,a,b,u,v⟩ := twoWays c hc sym i j
    rcases no_chord sym gt u v h e with em|en
    · right
      simpa [em] using a.symm
    · left
      simpa [en] using b.symm

#print axioms shortest
end BFN

import BFGeometry

/-! A componentwise choice of an integer lift, followed by extension. -/
namespace BFN.Pin

variable {V : Type*} {E : V → V → Prop} {H : Finset V} {k : ℕ}
  {c : ZMod (2*k+1) → V} {b : U H → Bool}

theorem choose_cut (sym : ∀ ⦃x y⦄, E x y → E y x)
    (og : OddGirth E k) (step : ∀ i, E (c i) (c (i+1)))
    (bits : ∀ ⦃n x y⦄, Walk (Inside E H) n x y → (b x = b y ↔ n%2=0))
    (size : H.card ≤ 2*k+1-2)
    (h : ¬ Nonempty (WindingMarks E H (2*k+1) c)) :
    ∃ J : U H → ℕ, (∀ ⦃x y n⦄, Walk (Inside E H) n x y → J x = J y) ∧
      ∀ (w : U H) i j, Seen E c b w i → Seen E c b w j →
        band (J w) i (2*k+1) ≤ band (J w) j (2*k+1) + (2*k+1) := by
  classical
  have s : ∀ ⦃x y⦄, Inside E H x y → Inside E H y x := fun _ _ e => sym e
  let P (w : U H) (a : ℕ) := ∀ i j, Seen E c b w i → Seen E c b w j →
    band a i (2*k+1) ≤ band a j (2*k+1) + (2*k+1)
  have ex (w : U H) : ∃ a, P w a := by
    apply cut (P:=Seen E c b w) (by omega) (fun _ h => h.1)
    · rintro i j ⟨_,x,tx,n,px⟩ ⟨_,y,ty,m,py⟩
      exact no_antipode sym og step bits size ⟨n+m,(px.reverse s).append py⟩ tx ty
    · rintro i j d ⟨_,x,tx,n,px⟩ ⟨_,y,ty,m,py⟩ ⟨hd,z,tz,l,pz⟩ hi hj ij jd di
      apply h
      refine ⟨⟨x,y,z,i,j,d,hi,hj,hd,ij,jd,di,tx.1,ty.1,tz.1,
        ⟨_,(px.reverse s).append py⟩,⟨_,(px.reverse s).append pz⟩,?_,?_,?_⟩⟩
      · exact fun _ p => span sym og step bits p tx ty hi.le ij.le
      · exact fun _ p => span sym og step bits p ty tz hj.le jd.le
      · intro u p
        rw [Nat.add_comm (2*(2*k+1)) i] at di ⊢
        exact span sym og step bits p tz (tag_shift tx) (by omega) di.le
  let J w := Nat.find (ex w)
  refine ⟨J,?_,fun w => Nat.find_spec (ex w)⟩
  have mono {x y : U H} {n : ℕ} (r : Walk (Inside E H) n x y) (i : ℕ)
      (h : Seen E c b y i) : Seen E c b x i := by
    obtain ⟨hi,z,t,m,u⟩ := h
    exact ⟨hi,z,t,_,r.append u⟩
  have le {x y : U H} {n : ℕ} (r : Walk (Inside E H) n x y) : J y ≤ J x := by
    have t : P x (J x) := Nat.find_spec (ex x)
    exact Nat.find_min' (ex y) (fun i j u v => t i j (mono r i u) (mono r j v))
  exact fun _ _ _ r => le_antisymm (le (r.reverse s)) (le r)

theorem lifts (sym : ∀ ⦃x y⦄, E x y → E y x)
    (og : OddGirth E k) (step : ∀ i, E (c i) (c (i+1)))
    (bits : ∀ ⦃n x y⦄, Walk (Inside E H) n x y → (b x = b y ↔ n%2=0))
    (size : H.card ≤ 2*k+1-2)
    (h : ¬ Nonempty (WindingMarks E H (2*k+1) c)) :
    ∃ f : U H → ZMod (2*k+1),
      (∀ ⦃x y⦄, Inside E H x y → f x = f y + 1 ∨ f y = f x + 1) ∧
      (∀ x i, E x.val (c i) → f x = i + 1 ∨ i = f x + 1) := by
  classical
  obtain ⟨J,stable,fit⟩ := choose_cut sym og step bits size h
  let g := 2*k+1
  let M (x : U H) i := band (J x) i g
  let D (x : U H) n :=
    n = 4*g + (if b x then 0 else 1) ∨
      ∃ y i t, Tag E c b y i ∧ i < 2*g ∧ Walk (Inside E H) t x y ∧ n = M y i + 1 + t
  have ex (x) : ∃ n, D x n := ⟨_,.inl rfl⟩
  let F x := Nat.find (ex x)
  have pick (x) : D x (F x) := Nat.find_spec (ex x)
  have le (x) {n} (p : D x n) : F x ≤ n := Nat.find_min' (ex x) p
  have cap (x) : F x ≤ 4*g + (if b x then 0 else 1) := le x (.inl rfl)
  have parity (x) : b x = true ↔ F x % 2 = 0 := by
    rcases pick x with e|⟨y,i,n,t,_,p,f⟩
    · rw [e]
      cases h' : b x <;> simp [Nat.add_mod, Nat.mul_mod]
    · have eq := bits p
      have u : b y = true ↔ M y i % 2 = 1 := (band_tag (J y) t).2
      cases x' : b x <;> cases y' : b y <;> simp [x',y'] at eq u ⊢ <;> omega
  have link {x y} (e : Inside E H x y) : F x ≤ F y + 1 := by
    rcases pick y with a|⟨z,i,n,t,u,p,f⟩
    · have := cap x
      split at a <;> split at this <;> omega
    · exact le x (.inr ⟨z,i,n+1,t,u,.cons e p,by omega⟩)
  refine ⟨fun x => F x,?_,?_⟩
  · intro x y e
    have a := link e
    have a' := link (x:=y) (y:=x) (sym e)
    have t := bits (Walk.single (E:=Inside E H) e)
    have xx := parity x
    have yy := parity y
    have q : F x = F y+1 ∨ F y = F x+1 := by
      cases h₁ : b x <;> cases h₂ : b y <;> simp [h₁,h₂] at xx yy t <;> omega
    simpa only [← Nat.cast_add_one] using
      q.imp (congrArg (Nat.cast : ℕ → ZMod (2*k+1))) (congrArg (Nat.cast : ℕ → ZMod (2*k+1)))
  intro x pos e
  obtain ⟨i,ti,hi,r⟩ : ∃ i, Tag E c b x i ∧ i < 2*g ∧ (i : ZMod (2*k+1)) = pos := by
    have a : pos.val < g := ZMod.val_lt pos
    by_cases q : b x = true ↔ pos.val % 2 = 1
    · exact ⟨pos.val,⟨by simpa using e,q⟩,by omega,by simp⟩
    · have w : ((pos.val + g : ℕ) : ZMod (2*k+1)) = pos := by
        rw [Nat.cast_add,ZMod.natCast_zmod_val,show (g : ZMod (2*k+1))=0 from
          ZMod.natCast_self _,add_zero]
      refine ⟨pos.val+g,⟨by rwa [w],?_⟩,by omega,w⟩
      dsimp [g]
      cases a' : b x <;> simp [a'] at q ⊢ <;> omega
  have ms : (M x i : ZMod (2*k+1)) = pos := by
    unfold M band
    split
    · rw [Nat.cast_add,Nat.cast_mul,show (g : ZMod (2*k+1))=0 from ZMod.natCast_self _,
        mul_zero,add_zero,r]
    · exact r
  have t : Tag E c b x (M x i) := band_tag (J x) ti
  have up : F x ≤ M x i + 1 := le x (.inr ⟨x,i,0,ti,hi,.nil _,rfl⟩)
  have down : M x i ≤ F x + 1 := by
    rcases pick x with a|⟨y,j,n,tj,hj,p,f⟩
    · have v : M x i < 4*g := by
        unfold M band
        split <;> omega
      split at a <;> omega
    · by_cases w : M x i ≤ M y j
      · omega
      have a : M x i ≤ M y j + g := by
        unfold M
        rw [← stable p]
        exact fit x i j ⟨hi,x,ti,0,.nil _⟩ ⟨hj,y,tj,n,p⟩
      have s : ∀ ⦃x y⦄, Inside E H x y → Inside E H y x := fun _ _ z => sym z
      have u : Tag E c b y (M y j) := band_tag (J y) tj
      have l : M x i - M y j ≤ g := by omega
      have := span sym og step bits (p.reverse s) u t (by omega) l
      omega
  have q : F x = M x i + 1 ∨ M x i = F x + 1 := by
    have a := parity x
    have u := t.2
    cases v : b x <;> simp [v] at a u <;> omega
  rw [← ms]
  simpa only [← Nat.cast_add_one] using
    q.imp (congrArg (Nat.cast : ℕ → ZMod (2*k+1))) (congrArg (Nat.cast : ℕ → ZMod (2*k+1)))

end BFN.Pin

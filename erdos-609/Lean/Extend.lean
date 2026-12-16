import LiftBase

/-!
# Extending nine-cycle charts by integer potentials

On each exterior component choose its least admissible band centre;
the minimum of attachment costs gives the extension. A harmless high
candidate of the prescribed parity also handles isolated components.
-/
namespace FourColours
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

namespace Extension
variable {E : Graph} {S : Finset V} {c : Z → V} {B : V → Bool}
  {v w : V} {b : ℕ}

private theorem back (h : large E) {m : ℕ} (p : walk (outside E S) m v w) :
    walk (outside E S) m w v := by
  apply walk_reverse _ p
  refine ⟨fun _ _ e => ⟨h.1 _ _ e.1,e.2.2,e.2.1⟩,fun x e => h.2.1 x e.1,?_⟩
  rintro n hn ⟨f,eq,a⟩
  exact h.2.2 _ hn ⟨f,eq,fun i hi => (a i hi).1⟩

private theorem line_edge (e : outside E S v w) (a : Line E c S B v b) :
    Line E c S B w b := by
  have tr (x : V) : Reach E S w x → Reach E S v x := by
    rintro ⟨n,r⟩
    exact ⟨1+n,walk_append (walk_step e) r⟩
  exact ⟨fun x i r g => a.marks x i (tr x r) g,fun x i t y j u n r s =>
    a.bound x i t y j u n (tr x r) (tr y s)⟩

private def Cost (E : Graph) (S : Finset V) (c : Z → V) (B : V → Bool)
    (b : ℕ) (v : V) (m : ℕ) : Prop :=
  m = 2*b+20+(1-(B v).toNat) ∨
  ∃ x i t n, Mark E c B x i t ∧ Band b t ∧ walk (outside E S) n x v ∧ m = t+1+n

private theorem cost_exists (E : Graph) (S : Finset V) (c : Z → V) (B : V → Bool)
    (b : ℕ) (v : V) : ∃ m, Cost E S c B b v m :=
  ⟨_,Or.inl rfl⟩

private noncomputable def level (E : Graph) (S : Finset V) (c : Z → V) (B : V → Bool)
    (b : ℕ) (v : V) : ℕ := Nat.find (cost_exists E S c B b v)

private theorem level_is (E : Graph) (S : Finset V) (c : Z → V) (B : V → Bool)
    (b : ℕ) (v : V) : Cost E S c B b v (level E S c B b v) :=
  Nat.find_spec (cost_exists E S c B b v)

private theorem slope (c : Z → V) (B : V → Bool) (b : ℕ) (e : outside E S v w) :
    level E S c B b w ≤ level E S c B b v + 1 := by
  rcases level_is E S c B b v with eq | ⟨x,i,t,n,a,d,r,eq⟩
  · have u : level E S c B b w ≤ 2*b+20+(1-(B w).toNat) :=
      Nat.find_min' (cost_exists E S c B b w) (Or.inl rfl)
    omega
  · apply Nat.find_min' (cost_exists E S c B b w)
    exact Or.inr ⟨x,i,t,n+1,a,d,walk_append r (walk_step e),by omega⟩

private theorem parity (c : Z → V) (b : ℕ) (v : V)
    (hb : ∀ v ∈ S, ∀ w ∈ S, E v w → B v ≠ B w) :
    level E S c B b v % 2 = 1 - (B v).toNat := by
  rcases level_is E S c B b v with eq | ⟨x,i,t,n,a,_,⟨f,vx,vw,step⟩,eq⟩
  · rw [eq]
    cases B v <;> simp only [Bool.toNat] <;> omega
  have pa (j : ℕ) (hj : j ≤ n) : (t+j)%2 = (B (f j)).toNat := by
    induction j with
    | zero => rw [vx];exact a.2.2
    | succ j ih =>
      have p := ih (by omega)
      have e := step j hj
      have s := hb _ e.2.1 _ e.2.2 e.1
      have y := (show ∀ x y : Bool, x ≠ y → x.toNat+y.toNat=1 by decide) _ _ s
      omega
  have p := pa n (le_refl _)
  rw [vw] at p
  omega

private theorem attach (he : large E) (a : Line E c S B v b) {i : Z} (e : E v (c i)) :
    ∃ t, Mark E c B v i t ∧ level E S c B b v ≤ t+1 ∧ t ≤ level E S c B b v + 1 := by
  have vv : Reach E S v v := ⟨0,walk_nil _⟩
  obtain ⟨t,m,u⟩ := a.marks v i vv e
  refine ⟨t,m,?_,?_⟩
  · exact Nat.find_min' (cost_exists E S c B b v) (Or.inr ⟨v,i,t,0,m,u,walk_nil _,rfl⟩)
  · rcases level_is E S c B b v with eq | ⟨x,j,q,n,d,y,path,eq⟩
    · have := u.1
      omega
    · have rev := back he path
      have t' := a.bound v i t x j q n vv ⟨n,rev⟩ m u d y rev
      omega

private def red (x : ℕ) : Z := ⟨x%9,Nat.mod_lt _ (by decide)⟩

private theorem next_red {x y : ℕ} (a : x ≤ y+1) (b : y ≤ x+1)
    (neq : x%2 ≠ y%2) : contact (red x) (red y) := by
  have eq : x+1=y ∨ y+1=x := by omega
  rcases eq with rfl|rfl
  · left
    apply Fin.ext
    rw [Fin.val_add]
    exact (Nat.mod_add_mod x 9 1).symm
  · right
    apply Fin.ext
    rw [Fin.val_add]
    change y % 9 = ((y+1)%9+8)%9
    rw [Nat.mod_add_mod, Nat.add_assoc]
    omega

private theorem sym {x y : Z} (h : contact x y) : contact y x :=
  (show ∀ i j : Z, (j=i+1 ∨ j=i+8) → (i=j+1 ∨ i=j+8) by decide +kernel) x y h

end Extension

open Extension in
theorem from_lines {E : Graph} {c : Z → V} {S : Finset V} {B : V → Bool}
    (he : large E) (hc : Core E c S)
    (hb : ∀ v ∈ S, ∀ w ∈ S, E v w → B v ≠ B w)
    (hl : ∀ v ∈ S, ∃ b, Line E c S B v b) : chart E := by
  let band (v : V) := if hv : v ∈ S then Nat.find (hl v hv) else 0
  have bh (v) (hv : v ∈ S) : Line E c S B v (band v) := by
    simp only [band,dite_eq_left hv]
    exact Nat.find_spec (hl v hv)
  have side (v) (hv : v ∈ S) (w) (hw : w ∈ S) (e : E v w) : band w ≤ band v := by
    have l := line_edge (show outside E S v w from ⟨e,hv,hw⟩) (bh v hv)
    have t := Nat.find_min' (hl w hw) l
    simpa only [band,dite_eq_left hw] using t
  let F (v : V) := if v ∈ S then red (level E S c B (band v) v) else Function.invFun c v
  have ext (v) (hv : v ∈ S) : F v = red (level E S c B (band v) v) := ite_eq_left hv
  have cyc (i : Z) : F (c i) = i := by
    have out : c i ∉ S := by
      rw [hc.outside]
      exact fun h => (mem_sdiff.mp h).2 (mem_image_of_mem _ (mem_univ _))
    unfold F
    rw [ite_eq_right out,Function.leftInverse_invFun hc.inj]
  have inner (v : V) (hv : v ∉ S) : ∃ i, c i = v := by
    rw [hc.outside] at hv
    by_contra! n
    exact hv (mem_sdiff.mpr ⟨mem_univ _,by
      rintro h
      obtain ⟨i,_,eq⟩ := mem_image.mp h
      exact n i eq⟩)
  have cross (v) (hv : v ∈ S) (w) (hw : w ∉ S) (e : E v w) : contact (F v) (F w) := by
    obtain ⟨i,rfl⟩ := inner w hw
    rw [ext v hv,cyc]
    obtain ⟨t,m,a,b⟩ := attach he (bh v hv) e
    have red_i : red t = i := Fin.ext m.2.1
    have z := next_red a b (by
      rw [parity _ _ _ hb,m.2.2]
      exact (show ∀ u : Bool, 1-u.toNat ≠ u.toNat by decide) _)
    rwa [red_i] at z
  refine ⟨F,?_⟩
  intro v w e
  by_cases hv : v ∈ S <;> by_cases hw : w ∈ S
  · have eq := le_antisymm (side v hv w hw e) (side w hw v hv (he.1 _ _ e))
    rw [ext v hv,ext w hw,eq]
    refine next_red (slope _ _ _ ⟨he.1 _ _ e,hw,hv⟩) (slope _ _ _ ⟨e,hv,hw⟩) ?_
    rw [parity _ _ _ hb,parity _ _ _ hb]
    exact (show ∀ u v : Bool, u ≠ v → 1-u.toNat ≠ 1-v.toNat by decide) _ _ (hb _ hv _ hw e)
  · exact cross v hv w hw e
  · exact sym (cross w hw v hv (he.1 _ _ e))
  · obtain ⟨i,rfl⟩ := inner v hv
    obtain ⟨j,rfl⟩ := inner w hw
    rw [cyc,cyc]
    exact hc.chord i j e

#print axioms from_lines

end FourColours


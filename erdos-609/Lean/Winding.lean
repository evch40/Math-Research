import MarkBound
import Dense
import Extend

/-!
# Trapping all attachments in a short arc of the parity cover

If three marks wind around the double cover, their consecutive gaps are
between four and seven. At most one of the three vertices can have a
second mark, because each such vertex costs two units of gap slack. The
exterior must then have at least 21 directed incidences, which forces
three distances of four in one bipartition class, an impossibility.
-/

namespace FourColours
open Finset
open scoped Classical

variable {E : Graph} {S : Finset V} {c : Z → V} {B : V → Bool}
  {x y z v : V} {i j k : Z} {a b d : ℕ}

private theorem rev (he : large E) : large (outside E S) := by
  refine ⟨fun x y h => ⟨he.1 x y h.1,h.2.2,h.2.1⟩,fun x h => he.2.1 x h.1,?_⟩
  rintro n hn ⟨f,h,g⟩
  exact he.2.2 n hn ⟨f,h,fun t ht => (g t ht).1⟩

private theorem link (he : large E) (hx : Reach E S v x) (hy : Reach E S v y) :
    Reach E S x y := by
  obtain ⟨_,p⟩ := hx
  obtain ⟨_,q⟩ := hy
  exact ⟨_,walk_append (walk_reverse (rev he) p) q⟩

private theorem stays (hv : v ∈ S) (h : Reach E S v x) : x ∈ S := by
  obtain ⟨n,f,p,q,r⟩ := h
  cases n with
  | zero => rwa [←q,p]
  | succ n => rw [←q]; exact (r n (by omega)).2.2

private theorem bump (m : Mark E c B x i a) : Mark E c B x i (a+18) :=
  ⟨m.1,by have := m.2.1; omega,by have := m.2.2; omega⟩

private theorem moves (hc : Core E c S) (m : Mark E c B x i a) (ha : 2 ≤ a) :
    ∃ l r : ℕ, l ≤ 2 ∧ r ≤ 2 ∧
    (∃ j, Mark E c B x j (a-l)) ∧ (∃ j, Mark E c B x j (a+r)) ∧
    (l+r < 2 → #(univ.filter fun j => E x (c j)) ≤ 1) := by
  by_cases few : #(univ.filter fun j => E x (c j)) ≤ 1
  · exact ⟨0,0,by decide,by decide,⟨i,m⟩,⟨i,m⟩,fun _ => few⟩
  have nex : ∃ j, E x (c j) ∧ i ≠ j := by
    by_contra! h
    apply few
    exact card_le_one.mpr fun j hj k hk => (h _ (mem_filter.mp hj).2).symm.trans (h _ (mem_filter.mp hk).2)
  obtain ⟨j,e,ne⟩ := nex
  have ai := m.2.1
  have ap := m.2.2
  rcases hc.touch _ _ _ m.1 e with h|h|h
  · exact False.elim (ne h)
  · refine ⟨2,0,by decide,by decide,⟨j,e,?_,by omega⟩,⟨i,m⟩,by omega⟩
    have hh : i.val = (j.val+2)%9 := by rw [h,Fin.val_add];rfl
    omega
  · refine ⟨0,2,by decide,by decide,⟨i,m⟩,⟨j,e,?_,by omega⟩,by omega⟩
    have hh : j.val = (i.val+2)%9 := by rw [h,Fin.val_add];rfl
    omega

private theorem short_arc (he : large E) (hc : Core E c S)
    (hb : ∀ v ∈ S, ∀ w ∈ S, E v w → B v ≠ B w)
    (ms : x ∈ S) (mt : y ∈ S) (r : Reach E S x y)
    (mx : Mark E c B x i a) (my : Mark E c B y j b)
    (le : a ≤ b) (near : b ≤ a+9) :
    b ≤ a+7 ∧ (21 ≤ ∑ v ∈ S, #(S.filter (E v)) → b ≤ a+6) := by
  obtain ⟨k,hk⟩ := r
  obtain ⟨n,hn,p,hn'⟩ := dense he hc.size hb hc.many ms mt hk
  have h := mark_bound he hc hb mx my p le near
  exact ⟨by omega,fun g => by have := hn' g; omega⟩

private theorem paid (he : large E) (hc : Core E c S)
    (hb : ∀ v ∈ S, ∀ w ∈ S, E v w → B v ≠ B w)
    (ms : x ∈ S) (mt : y ∈ S) (r : Reach E S x y)
    (_mx : Mark E c B x i a) (my : Mark E c B y j b)
    (le : a ≤ b) (near : b ≤ a+7) (ha : 2 ≤ a)
    {l t : ℕ} (hl : l ≤ 2) (ht : t ≤ 2)
    (lo : ∃ k, Mark E c B x k (a-l)) (hi : ∃ k, Mark E c B y k (b+t)) :
    b+l+t ≤ a+7 := by
  obtain ⟨k,ma⟩ := lo
  obtain ⟨k',mb⟩ := hi
  have g := (short_arc he hc hb ms mt r ma my (by omega) (by omega)).1
  have f := (short_arc he hc hb ms mt r ma mb (by omega) (by omega)).1
  omega

private theorem same (mx : Mark E c B x i a) (my : Mark E c B y j b)
    (h : b = a+6) : B x = B y := by
  have : (B x).toNat = (B y).toNat := by
    have := mx.2.2
    have := my.2.2
    omega
  exact (show ∀ p q : Bool, p.toNat=q.toNat → p=q by decide) _ _ this

set_option maxHeartbeats 1200000 in
private theorem winding (he : large E) (hc : Core E c S)
    (hb : ∀ v ∈ S, ∀ w ∈ S, E v w → B v ≠ B w)
    (ms : x ∈ S) (mt : y ∈ S) (mu : z ∈ S)
    (r : Reach E S x y) (s : Reach E S y z) (t : Reach E S z x)
    (mx : Mark E c B x i a) (my : Mark E c B y j b) (mz : Mark E c B z k d)
    (ha : 2 ≤ a) (h₁ : a ≤ b) (h₂ : b ≤ d) (h₃ : d ≤ a+18)
    (u₁ : b ≤ a+9) (u₂ : d ≤ b+9) (u₃ : a+18 ≤ d+9) : False := by
  obtain ⟨p,p'⟩ := short_arc he hc hb ms mt r mx my h₁ u₁
  obtain ⟨q,q'⟩ := short_arc he hc hb mt mu s my mz h₂ u₂
  obtain ⟨w,w'⟩ := short_arc he hc hb mu ms t mz (bump mx) h₃ u₃
  have xy : x ≠ y := by
    intro h
    subst y
    have := mark_bound he hc hb mx my (walk_nil _) h₁ u₁
    omega
  have yz : y ≠ z := by
    intro h
    subst z
    have := mark_bound he hc hb my mz (walk_nil _) h₂ u₂
    omega
  have zx : z ≠ x := by
    intro h
    subst x
    have := mark_bound he hc hb mz (bump mx) (walk_nil _) h₃ u₃
    omega
  obtain ⟨xl,xr,xl',xr',loX,hiX,fx⟩ := moves hc mx ha
  obtain ⟨yl,yr,yl',yr',loY,hiY,fy⟩ := moves hc my (by omega)
  obtain ⟨zl,zr,zl',zr',loZ,hiZ,fz⟩ := moves hc mz (by omega)
  have d₁ := paid he hc hb ms mt r mx my h₁ p ha xl' yr' loX hiY
  have d₂ := paid he hc hb mt mu s my mz h₂ q (by omega) yl' zr' loY hiZ
  have d₃ := paid he hc hb mu ms t mz (bump mx) h₃ w (by omega) zl' xr' loZ (by
    obtain ⟨i',h⟩ := hiX
    rw [show a+18+xr=a+xr+18 by omega]
    exact ⟨i',bump h⟩)
  have many : 21 ≤ ∑ v ∈ S, #(S.filter (E v)) := by
    by_cases too : xl+xr < 2
    · by_cases too' : yl+yr < 2
      · exact hc.extra x ms y mt xy (fx too) (fy too')
      exact hc.extra z mu x ms zx (fz (by omega)) (fx too)
    · exact hc.extra y mt z mu yz (fy (by omega)) (fz (by omega))
  specialize p' many
  specialize q' many
  specialize w' many
  apply no_three he hc.size hb many ms mt mu _ _ _ (same mx my (by omega)) (same my mz (by omega))
  · intro n h
    have := mark_bound he hc hb mx my h h₁ u₁
    omega
  · intro n h
    have := mark_bound he hc hb my mz h h₂ u₂
    omega
  · intro n h
    have := mark_bound he hc hb mz (bump mx) h h₃ u₃
    omega

private theorem initial (B : V → Bool) (h : E x (c i)) :
    ∃ p < 18, Mark E c B x i p := by
  have hi := i.isLt
  by_cases he : i.val % 2 = (B x).toNat
  · exact ⟨i.val,by omega, h,Nat.mod_eq_of_lt hi, he⟩
  have hb : (B x).toNat ≤ 1 := by cases B x <;> decide
  exact ⟨i.val+9,by omega,h,by omega,by omega⟩

private theorem nearby (B : V → Bool) (h : E x (c i)) (g : 18 ≤ b) (l : b < 36) :
    ∃ p, Mark E c B x i p ∧ p ≤ b+9 ∧ b ≤ p+9 := by
  obtain ⟨p,hp,m⟩ := initial B h
  by_cases u : b ≤ p+9
  · exact ⟨p,m,by omega,u⟩
  by_cases v' : b ≤ p+18+9
  · exact ⟨p+18,bump m,by omega,v'⟩
  exact ⟨p+18+18,bump (bump m),by omega,by omega⟩

private theorem trapped (he : large E) (hc : Core E c S)
    (hb : ∀ v ∈ S, ∀ w ∈ S, E v w → B v ≠ B w)
    (hv : v ∈ S) (hy : Reach E S v y) (my : Mark E c B y j b)
    (g : 18 ≤ b) (l : b < 36) : Line E c S B v b := by
  constructor
  · intro x i hx ex
    obtain ⟨p,m,a',b'⟩ := nearby B ex g l
    refine ⟨p,m,?_⟩
    unfold Band
    rcases Nat.le_total p b with sub|sub
    · have := (short_arc he hc hb (stays hv hx) (stays hv hy) (link he hx hy) m my sub b').1
      omega
    · have := (short_arc he hc hb (stays hv hy) (stays hv hx) (link he hy hx) my m sub a').1
      omega
  · intro z k d x i a n hz hx mz dz mx ax path
    by_cases sub : d ≤ a+9
    · by_cases le : a ≤ d
      · exact mark_bound he hc hb mx mz (walk_reverse (rev he) path) le sub
      · omega
    obtain ⟨d₁,d₂⟩ := dz
    obtain ⟨a₁,a₂⟩ := ax
    exact False.elim (winding he hc hb (stays hv hx) (stays hv hy) (stays hv hz)
      (link he hx hy) (link he hy hz) (link he hz hx) mx my mz
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

theorem lines_of_core (he : large E) (hc : Core E c S)
    (hb : ∀ v ∈ S, ∀ w ∈ S, E v w → B v ≠ B w) (v : V) (hv : v ∈ S) :
    ∃ b, Line E c S B v b := by
  by_cases hh : ∃ y j, Reach E S v y ∧ E y (c j)
  · obtain ⟨y,j,hy,e⟩ := hh
    obtain ⟨p,hp,mp⟩ := initial B e
    exact ⟨p+18,trapped he hc hb hv hy (bump mp) (by omega) (by omega)⟩
  · exact ⟨0,fun x i hx e => (hh ⟨x,i,hx,e⟩).elim,
      fun x i _ _ _ _ _ hx _ m => (hh ⟨x,i,hx,m.1⟩).elim⟩

theorem extend (he : large E) (hc : Core E c S) : chart E := by
  obtain ⟨B,hb⟩ := hc.bip
  exact from_lines he hc hb (lines_of_core he hc hb)

#print axioms extend
end FourColours

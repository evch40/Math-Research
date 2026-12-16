import TargetBase
import CycleWord

/-!
# The three-arc obstruction on closed odd walks

An orientation makes all closed walks of length 2r+1 alternating
precisely when it admits no closed three-arc pattern. The proof allows
repeated vertices. For graphs with odd girth at least 2r+1 the walks
in question are already simple cycles.
-/

open Shortest
namespace Targets
variable {V : Type*} {E R : V → V → Prop} {r n : ℕ}

/-- A unique index where the signs of two successive edges agree. -/
def Alternates (R : V → V → Prop) (n : ℕ) (f : ℕ → V) : Prop :=
  ∃! i, i < n ∧
    (R (f i) (f ((i+1)%n)) ↔ R (f ((i+1)%n)) (f ((i+2)%n)))

private def along (R : V → V → Prop) (n : ℕ) (f : ℕ → V) (i : ℕ) : Prop :=
  R (f (i%n)) (f ((i+1)%n))

private theorem alternating_test (R : V → V → Prop) (hr : 1 ≤ r) (f : ℕ → V) :
    Alternates R (2*r+1) f ↔ ¬ ∃ i j : ℕ, i < 2*r+1 ∧ 1 ≤ j ∧ j ≤ r ∧
      (along R (2*r+1) f i ↔ along R (2*r+1) f (i+1)) ∧
      (along R (2*r+1) f i ↔ along R (2*r+1) f (i+2*j)) := by
  classical
  let n := 2*r+1
  let s (i : ℕ) := decide (along R n f i)
  have eq (i a : ℕ) : s i = s ((i+a)%n) ↔ (along R n f i ↔ along R n f (i+a)) := by
    simp only [s,along,Nat.mod_mod,Nat.mod_add_mod]
    exact decide_eq_decide
  have es (i : ℕ) : i < n ∧ (R (f i) (f ((i+1)%n)) ↔
      R (f ((i+1)%n)) (f ((i+2)%n))) ↔ i < n ∧ s i = s ((i+1)%n) := by
    refine and_congr_right fun hi => ?_
    rw [eq,along,along,Nat.mod_eq_of_lt hi]
  have left : Alternates R n f ↔ (∃! i, i < n ∧ s i = s ((i+1)%n)) := by
    unfold Alternates
    exact existsUnique_congr es
  rw [left,CycleWord.alternating_iff hr]
  simp only [eq, n]

private theorem cyclic_edge {f : ℕ → V} (hc : ∀ i < n, E (f i) (f (i+1))) (he : f n = f 0)
    (hn : 0 < n) (i : ℕ) : E (f (i%n)) (f ((i+1)%n)) := by
  have hi := Nat.mod_lt i hn
  rw [← Nat.mod_add_mod]
  rcases lt_or_eq_of_le (show i%n+1 ≤ n by omega) with lt|eq
  · rw [Nat.mod_eq_of_lt lt]
    exact hc _ hi
  · have t := hc _ hi
    rw [eq,he] at t
    rw [eq,Nat.mod_self]
    exact t

private theorem segment (W : ℕ → V) (steps : ∀ i, E (W i) (W (i+1))) (i m : ℕ) :
    Walk E m (W i) (W (i+m)) := by
  refine ⟨fun l => W (i+l),rfl,rfl,?_⟩
  intro l _
  simpa only [Nat.add_assoc] using steps (i+l)

private theorem invert {x y : V} (o : Orientation E R) (w : Walk E n x y) : Walk E n y x := by
  obtain ⟨f,hx,hy,step⟩ := w
  refine ⟨fun i => f (n-i),hy,by simpa,?_⟩
  intro i hi
  have t := step (n-(i+1)) (by omega)
  rw [show n-(i+1)+1=n-i by omega] at t
  exact (o.cover _ _).mpr ((o.cover _ _).mp t).symm

private theorem from_clean (o : Orientation E R) (hr : 1 ≤ r)
    (good : ∀ p, ¬ Bad E R r p p) (f : ℕ → V)
    (he : f (2*r+1) = f 0) (hc : ∀ i < 2*r+1, E (f i) (f (i+1))) :
    Alternates R (2*r+1) f := by
  apply (alternating_test R hr f).mpr
  rintro ⟨i,j,_,lo,hi,a,b⟩
  let n := 2*r+1
  let W (s : ℕ) := f (s%n)
  have steps : ∀ l, E (W l) (W (l+1)) := cyclic_edge hc he (by omega)
  have sx : Walk E (2*(j-1)) (W (i+2)) (W (i+2*j)) := by
    have h := segment W steps (i+2) (2*(j-1))
    rwa [show i+2+2*(j-1) = i+2*j by omega] at h
  have sy : Walk E (2*(r-j)) (W (i+2*j+1)) (W i) := by
    have h := segment W steps (i+2*j+1) (2*(r-j))
    have h0 : W (i+n) = W i := by simp only [W,Nat.add_mod_right]
    rwa [show i+2*j+1+2*(r-j) = i+n by omega,h0] at h
  by_cases dir : along R n f i
  · exact good (W (i+2*j)) ⟨W (i+2*j+1),W i,W (i+1),W (i+2),
      r-j,j-1,by omega,b.mp dir,sy,dir,a.mp dir,sx⟩
  · have rev (l : ℕ) (no : ¬ along R n f l) : R (W (l+1)) (W l) :=
      ((o.cover _ _).mp (steps l)).resolve_left no
    exact good (W (i+2*j+1)) ⟨W (i+2*j),W (i+2),W (i+1),W i,
      j-1,r-j,by omega,rev _ (fun h => dir (b.mpr h)),invert o sx,
      rev _ (fun h => dir (a.mpr h)),rev _ dir,invert o sy⟩

private theorem along_at {f : ℕ → V} {i : ℕ} (he : f n = f 0) (hi : i < n)
    (arc : R (f i) (f (i+1))) : along R n f i := by
  unfold along
  rw [Nat.mod_eq_of_lt hi]
  rcases lt_or_eq_of_le (show i+1 ≤ n by omega) with lt|eq
  · rwa [Nat.mod_eq_of_lt lt]
  · rw [eq,he] at arc
    rw [eq,Nat.mod_self]
    exact arc

private theorem from_alternating (o : Orientation E R) (hr : 1 ≤ r)
    (all : ∀ f : ℕ → V, f (2*r+1) = f 0 →
      (∀ i < 2*r+1, E (f i) (f (i+1))) → Alternates R (2*r+1) f) :
    ∀ p, ¬ Bad E R r p p := by
  rintro p ⟨q,x,y,z,a,b,ab,pq,⟨v,vq,vx,vs⟩,xy,yz,⟨u,uz,up,us⟩⟩
  let h (i : ℕ) := if i ≤ 2*b then u i else v (i-(2*b+1))
  have h0 : h 0 = z := by simp only [h,Nat.zero_le,ite_true,uz]
  have left : ∀ i ≤ 2*b, h i = u i := fun _ le => ite_eq_left le
  have right : ∀ i, 2*b < i → h i = v (i-(2*b+1)) := fun _ lt => ite_eq_right (not_le.mpr lt)
  have link : R (h (2*b)) (h (2*b+1)) := by
    rw [left _ le_rfl,right _ (by omega),Nat.sub_self,up,vq]
    exact pq
  let f : ℕ → V
    | 0 => x
    | 1 => y
    | s+2 => h s
  have he : f (2*r+1) = f 0 := by
    rw [show 2*r+1 = (2*b+1+2*a)+2 by omega]
    change h (2*b+1+2*a) = x
    rw [right _ (by omega),show 2*b+1+2*a-(2*b+1) = 2*a by omega,vx]
  have r1 : R (f 1) (f 2) := by change R y (h 0); rwa [h0]
  have r2 : R (f (2*(b+1))) (f (2*(b+1)+1)) := by
    rw [Nat.mul_succ]
    exact link
  have hc : ∀ i < 2*r+1, E (f i) (f (i+1)) := by
    intro i hi
    match i with
    | 0 => exact (o.cover x y).mpr (.inl xy)
    | 1 => exact (o.cover _ _).mpr (.inl r1)
    | s+2 =>
      change E (h s) (h (s+1))
      rcases lt_trichotomy s (2*b) with lt|eq|gt
      · rw [left _ lt.le,left _ lt]
        exact us _ lt
      · subst s
        exact (o.cover _ _).mpr (.inl link)
      · rw [right _ gt,right _ (by omega),show s+1-(2*b+1) = s-(2*b+1)+1 by omega]
        exact vs _ (by omega)
  have p0 : along R (2*r+1) f 0 := along_at he (by omega) xy
  have p1 : along R (2*r+1) f 1 := along_at he (by omega) r1
  have p2 : along R (2*r+1) f (0+2*(b+1)) := by
    rw [zero_add]
    exact along_at he (by omega) r2
  exact (alternating_test R hr f).mp (all f he hc)
    ⟨0,b+1,by omega,by omega,by omega,iff_of_true p0 p1,iff_of_true p0 p2⟩

/-- The profile walk criterion, with both directions of traversal included. -/
theorem no_bad_iff (orient : Orientation E R) (hr : 1 ≤ r) :
    (∀ p, ¬ Bad E R r p p) ↔
    ∀ f : ℕ → V, f (2*r+1) = f 0 →
      (∀ i < 2*r+1, E (f i) (f (i+1))) → Alternates R (2*r+1) f :=
  ⟨from_clean orient hr, from_alternating orient hr⟩

#print axioms no_bad_iff

end Targets

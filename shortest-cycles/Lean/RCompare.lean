import RDecode
import RMaster
import RLink
import RJobs
import RCones

/-! ## From a finite list of links to a uniform ribbon identity -/

namespace Shortest.Tel.Master.Ribbon
open Aff

def compose (f a b : Aff) : Aff :=
  ⟨f.b+f.s*a.b+f.t*b.b, f.s*a.s+f.t*b.s, f.s*a.t+f.t*b.t⟩

variable {h i : ℕ} {p : Point} {a b : Aff} {D : Wedge → ZMod (gir h)}

theorem compose_spec (ha : eval p a = h) (hb : eval p b = i) (f : Aff) :
    eval p (compose f a b) = eval (h,i) f := by
  change _ = f.b + f.s * h + f.t * i
  rw [← ha,← hb]
  simp only [eval,compose,Int.add_mul,Int.mul_add,Int.mul_assoc]
  omega

def prepare (s : Side) (tag : Tag) (a b : Aff) : Option (Shape Atom) :=
  let J := compose s.j a b
  if below 0 J && below J (a+a) then
    decode (a+a+1) J (template a s.r s.sign tag)
  else none

theorem prepare_spec {s : Side} {tag : Tag} {t : Shape Atom} (hh : 5 ≤ h)
    (ha : eval p a = h) (hb : eval p b = i) (e : prepare s tag a b = some t) :
    realise p t = s.tile h i tag := by
  unfold prepare at e
  dsimp only at e
  split at e
  · rename_i guard
    rw [Bool.and_eq_true] at guard
    have h₁ := le (p:=p) guard.1
    have h₂ := le (p:=p) guard.2
    rw [val_zero,compose_spec ha hb] at h₁
    rw [val_add,ha,compose_spec ha hb] at h₂
    have hg : eval p (a+a+1) = gir h := by
      rw [val_add,val_one,val_add,ha]; unfold gir; omega
    have hj : (s.digit h i).toNat < gir h := by unfold Side.digit gir; omega
    have he : eval p (compose s.j a b) = (↑(s.digit h i).toNat : ℤ) := by
      rw [compose_spec ha hb,Side.digit,Int.toNat_of_nonneg h₁]
    exact (decode_spec (by omega) hj hg he e).trans (template_spec ha _ _ _ _)
  · cases e

def testLeaf (z : Job) (a b : Aff) (w : Link) : Bool :=
  match prepare z.src z.tag a b, prepare z.tgt z.tag a b with
  | some s, some t => links s t w
  | _, _ => false

def checkJob (z : Job) (trees : List Tree) : Bool := passes (testLeaf z) z.c trees

theorem checkJob_spec {z : Job} {trees : List Tree}
    (hh : 5 ≤ h) (H : Inv D) (e : checkJob z trees) (N : ℕ) :
    z.Valid h D N := by
  intro t ht
  obtain ⟨a,b,u,w,ha,hb,ok⟩ := passes_spec e hh ht
  unfold testLeaf at ok
  split at ok
  · rename_i s t h₁ h₂
    have he := links_spec H u N ok
    rw [prepare_spec hh ha hb h₁,prepare_spec hh ha hb h₂] at he
    exact he
  · contradiction

def trials : List Job → List (List Tree) → Bool
  | [], [] => true
  | z::zs, ts::rest => checkJob z ts && trials zs rest
  | _, _ => false

def Proven (zs : List Job) (h : ℕ) (D : Wedge → ZMod (gir h)) :=
  ∀ z ∈ zs, ∀ N, z.Valid h D N

theorem trials_spec (hh : 5 ≤ h) (H : Inv D) {zs : List Job} {ss : List (List Tree)}
    (e : trials zs ss) : Proven zs h D := by
  induction zs generalizing ss with
  | nil => intro z hz; contradiction
  | cons z zs ih =>
    cases ss with
    | nil => contradiction
    | cons ts rest =>
      rw [trials,Bool.and_eq_true] at e
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hz
      · exact checkJob_spec hh H e.1
      exact ih e.2 u hz

def block (i n : ℕ) := (jobs.drop i).take n

theorem chain (hh : 5 ≤ h) (H : Inv D) {i n : ℕ} {ss : List (List Tree)}
    (ok : trials (block i n) ss) (next : Proven (jobs.drop (i+n)) h D) :
    Proven (jobs.drop i) h D := by
  intro z hz
  rw [← List.take_append_drop n (jobs.drop i),List.mem_append,List.drop_drop] at hz
  rcases hz with hz|hz
  · exact trials_spec hh H ok z hz
  exact next z hz

end Shortest.Tel.Master.Ribbon


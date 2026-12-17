import RForms
import Conjugate

/-!
# A verified seam-link test

The test accepts transformations of the left tile by period exchange,
reflection, and exchange of the endpoints of a wedge, in that order.
Then each seam has a conjugacy witness, in either direction. Acceptance
asserts an identity for every specialization of both affine parameters
and for an arbitrary number of repetitions.
-/

namespace Shortest.Tel.Master.Ribbon

def switch : Shape Atom → Shape Atom
  | .one x a => .one x a
  | .two x a y c => .two y c x a

def flipAtom (s : Strip) := s.reverse.map backwards

def back : Shape Atom → Shape Atom
  | .one x a => .one (flipAtom x) (flipAtom a)
  | .two x a y c => .two (flipAtom x) (flipAtom c) (flipAtom y) (flipAtom a)

def ready : Shape Atom → Bool
  | .one x a => x.all reversible && a.all reversible
  | .two x a y c =>
    x.all reversible && a.all reversible && y.all reversible && c.all reversible

def ends : Shape Atom → Shape Atom
  | .one x a => .one (x.map mirror) (a.map mirror)
  | .two x a y c => .two (x.map mirror) (a.map mirror) (y.map mirror) (c.map mirror)

def orient (s : Shape Atom) (w : Link) : Shape Atom :=
  let u := if w.exchange then switch s else s
  let v := if w.reflect then back u else u
  if w.endSwap then ends v else v

def canOrient (s : Shape Atom) (w : Link) : Bool :=
  if w.reflect then ready (if w.exchange then switch s else s) else true

def joins (x X u v : Strip) : Bool :=
  (v.isEmpty && same (x ++ u) (u ++ X)) || (u.isEmpty && same (X ++ v) (v ++ x))

def test (s t : Shape Atom) (w : Link) : Bool :=
  match s, t with
  | .one x a, .one X b =>
    joins x X w.u w.v && same (w.v ++ a ++ w.u) (w.u ++ b ++ w.v)
  | .two x a y c, .two X b Y d =>
    joins x X w.u w.v && joins y Y w.m w.n &&
      same (w.v ++ a ++ w.m) (w.u ++ b ++ w.n) &&
      same (w.n ++ c ++ w.u) (w.m ++ d ++ w.v)
  | _, _ => false

def links (s t : Shape Atom) (w : Link) : Bool :=
  canOrient s w && test (orient s w) t w

variable {g : ℕ} {D : Wedge → ZMod g}

theorem switch_ok (p : Point) (s : Shape Atom) :
    realise p (switch s) = step .exchange (realise p s) := by
  cases s <;> rfl

theorem back_ok (p : Point) {s : Shape Atom} (hv : ready s) :
    realise p (back s) = step .reflect (realise p s) := by
  cases s with
  | one x a =>
    simp only [ready,Bool.and_eq_true] at hv
    simp only [realise,asTile,step,back,flipAtom,read_backwards hv.1,read_backwards hv.2]
  | two x a y c =>
    simp only [ready,Bool.and_eq_true] at hv
    simp only [realise,asTile,step,back,flipAtom,read_backwards hv.1.1.1,
      read_backwards hv.1.1.2,read_backwards hv.1.2,read_backwards hv.2]

theorem ends_ok (p : Point) (s : Shape Atom) :
    realise p (ends s) = step .endSwap (realise p s) := by
  cases s <;> simp only [realise,asTile,step,ends,read_mirror]

theorem orient_ok (H : Inv D) (p : Point) (N : ℕ) {s : Shape Atom} {w : Link}
    (hw : canOrient s w) :
    val D N (realise p s) = val D N (realise p (orient s w)) := by
  let u := if w.exchange then switch s else s
  let v := if w.reflect then back u else u
  calc
    _ = val D N (realise p u) := by
      dsimp only [u]
      split
      · rw [switch_ok,← step_val H]
      · rfl
    _ = val D N (realise p v) := by
      dsimp only [v]
      split
      · next he =>
        rw [canOrient,ite_eq_left he] at hw
        rw [back_ok p hw,← step_val H]
      · rfl
    _ = _ := by
      change _ = val D N (realise p (if w.endSwap then ends v else v))
      split
      · rw [ends_ok,← step_val H]
      · rfl

theorem joins_spec {x X u v : Strip} (p : Point) (h : joins x X u v) :
    Conj (read p x) (read p X) (read p u) (read p v) := by
  simp only [joins,Bool.or_eq_true,Bool.and_eq_true,List.isEmpty_iff] at h
  rcases h with ⟨rfl,hx⟩ | ⟨rfl,hx⟩
  · exact Or.inl ⟨rfl,by simpa only [read_append] using eq_read (p:=p) hx⟩
  · exact Or.inr ⟨rfl,by simpa only [read_append] using eq_read (p:=p) hx⟩

theorem test_ok {s t : Shape Atom} {w : Link} (H : Inv D)
    (p : Point) (N : ℕ) (ht : test s t w) :
    val D N (realise p s) = val D N (realise p t) := by
  cases s <;> cases t <;> simp only [test,Bool.and_eq_true] at ht
  · apply conj_one H N (joins_spec p ht.1)
    simpa only [read_append] using eq_read (p:=p) ht.2
  · contradiction
  · contradiction
  · apply conj_two H N (joins_spec p ht.1.1.1) (joins_spec p ht.1.1.2)
    · simpa only [read_append] using eq_read (p:=p) ht.1.2
    · simpa only [read_append] using eq_read (p:=p) ht.2

theorem links_spec {s t : Shape Atom} {w : Link} {g : ℕ} {D : Wedge → ZMod g}
    (H : Inv D) (p : Point) (N : ℕ) (hl : links s t w) :
    val D N (realise p s) = val D N (realise p t) := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp hl
  exact (orient_ok H p N ha).trans (test_ok H p N hb)

#print axioms links_spec
end Shortest.Tel.Master.Ribbon

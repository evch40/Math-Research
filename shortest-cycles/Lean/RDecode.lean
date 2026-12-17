import Series

/-! ## Reading a symbolic tile as a tile of ribbons -/

namespace Shortest.Tel.Master.Ribbon
open Aff

def decodeSeg (G J : Aff) : Seg → Option Strip
  | .asc l r => seriesCode 12 G J l (r-l+1)
  | .desc r l =>
    (seriesCode 12 G J l (r-l+1)).bind fun z =>
      if z.all reversible then some (flip z) else none
  | .spot q drops => (spot G J q drops).map (fun a => [a])
  where flip (z : Strip) := z.reverse.map backwards

variable {h j : ℕ} {p : Point} {G J q l r : Aff}
  {a : Atom} {w : Strip}

theorem decode_run (hh : 3 ≤ h) (hj : j < gir h)
    (hg : eval p G = gir h) (he : eval p J = j) (e : seriesCode 12 G J l (r-l+1) = some w) :
    read p w = proj (gir h) j (runF h (eval p l) (eval p r)) := by
  rw [seriesCode_spec hh hj hg he e,val_add,val_sub,val_one]
  simp only [series,proj,runF,List.map_map]
  rfl

theorem decodeSeg_spec {s : Seg} (hh : 3 ≤ h) (hj : j < gir h)
    (hg : eval p G = gir h) (he : eval p J = j) (e : decodeSeg G J s = some w) :
    read p w = proj (gir h) j (s.word p h) := by
  cases s with
  | asc l r => exact decode_run hh hj hg he e
  | desc r l =>
    rw [decodeSeg,Option.bind_eq_some_iff] at e
    obtain ⟨z,code,e⟩ := e
    split at e
    · rename_i guard
      cases e
      change read p (z.reverse.map backwards) = _
      rw [read_backwards guard,decode_run hh hj hg he code,Seg.word,runB,proj,proj,
        List.map_reverse]
    · cases e
  | spot q drops =>
    rw [decodeSeg,Option.map_eq_some_iff] at e
    obtain ⟨a,code,rfl⟩ := e
    rw [read_cons,read_nil,List.append_nil]
    exact spot_spec hh hj hg he code

def gather (G J : Aff) : List Seg → Option Strip
  | [] => some []
  | s::t => (decodeSeg G J s).bind fun y => (gather G J t).map (fun z => y++z)

theorem gather_spec {s : List Seg} (hh : 3 ≤ h) (hj : j < gir h)
    (hg : eval p G = gir h) (he : eval p J = j) (e : gather G J s = some w) :
    read p w = proj (gir h) j (ground p h s) := by
  induction s generalizing w with
  | nil => cases e; rfl
  | cons s t ih =>
    rw [gather,Option.bind_eq_some_iff] at e
    obtain ⟨y,code,tail⟩ := e
    rw [Option.map_eq_some_iff] at tail
    obtain ⟨z,es,rfl⟩ := tail
    rw [read_append,decodeSeg_spec hh hj hg he code,ih es]
    simp only [ground,List.flatMap_cons,proj,List.map_append]

def decode (G J : Aff) : Shape Seg → Option (Shape Atom)
  | .one x a => (gather G J x).bind fun v => (gather G J a).map fun u =>
      .one (pack v) (pack u)
  | .two x a y c => (gather G J x).bind fun v => (gather G J a).bind fun u =>
      (gather G J y).bind fun z => (gather G J c).map fun t =>
        .two (pack v) (pack u) (pack z) (pack t)

theorem decode_spec {s : Shape Seg} {t : Shape Atom} (hh : 3 ≤ h) (hj : j < gir h)
    (hg : eval p G = gir h) (he : eval p J = j) (e : decode G J s = some t) :
    realise p t = outline p h j s := by
  cases s with
  | one x a =>
    simp only [decode,Option.bind_eq_some_iff,Option.map_eq_some_iff] at e
    obtain ⟨v,c₁,u,c₂,rfl⟩ := e
    simp only [realise,outline,asTile,read_pack,gather_spec hh hj hg he c₁,
      gather_spec hh hj hg he c₂]
  | two x a y c =>
    simp only [decode,Option.bind_eq_some_iff,Option.map_eq_some_iff] at e
    obtain ⟨v,c₁,u,c₂,z,c₃,t,c₄,rfl⟩ := e
    simp only [realise,outline,asTile,read_pack,gather_spec hh hj hg he c₁,
      gather_spec hh hj hg he c₂,gather_spec hh hj hg he c₃,gather_spec hh hj hg he c₄]

end Shortest.Tel.Master.Ribbon


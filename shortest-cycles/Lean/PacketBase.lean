import MasterBase

/-!
# Affine packets for the twenty templates

Each ray selects a contiguous interval of projection indices.  The order
is reversed for a decreasing affine index.  Ordinary packets match at each
position separately; a pooled packet matches every position to the first
entry of its anchor.
-/

namespace Shortest.Tel.Master

structure Ray where
  r : ℕ
  lo : ℕ
  len : ℕ
  rev : Bool
  deriving DecidableEq

def Ray.idx (x : Ray) (i : ℕ) := x.lo + (if x.rev then x.len-1-i else i)

structure Packet where
  tag : Tag
  pool : Bool
  anchor : Ray
  rest : List Ray
  deriving DecidableEq

def packets (h : ℕ) : List Packet :=
  [⟨.U, false, ⟨0,h-2,1,false⟩,
       [⟨2,2*h,1,false⟩]⟩,
   ⟨.U, false, ⟨0,2*h-2,1,false⟩,
       [⟨0,2*h-1,1,false⟩, ⟨9,2*h,1,false⟩]⟩,
   ⟨.U, false, ⟨1,h-2,1,false⟩,
       [⟨2,0,1,false⟩]⟩,
   ⟨.U, false, ⟨1,h-1,h+1,false⟩,
       [⟨3,h-1,h+1,false⟩]⟩,
   ⟨.U, false, ⟨2,2*h-1,1,false⟩,
       [⟨4,h-2,1,false⟩]⟩,
   ⟨.U, false, ⟨3,h-2,1,false⟩,
       [⟨5,1,1,false⟩, ⟨5,2*h,1,false⟩]⟩,
   ⟨.U, false, ⟨4,2*h-2,1,false⟩,
       [⟨7,2*h-2,1,false⟩]⟩,
   ⟨.U, false, ⟨4,2*h-1,1,false⟩,
       [⟨7,2*h-1,1,false⟩]⟩,
   ⟨.U, false, ⟨5,0,1,false⟩,
       [⟨6,2*h,1,false⟩]⟩,
   ⟨.U, false, ⟨9,0,1,false⟩,
       [⟨10,0,1,false⟩]⟩,
   ⟨.U, false, ⟨9,1,1,false⟩,
       [⟨10,1,1,false⟩]⟩,
   ⟨.U, false, ⟨9,h-1,1,false⟩,
       [⟨10,h-1,1,false⟩, ⟨11,h-1,1,false⟩, ⟨12,h-1,1,false⟩]⟩,
   ⟨.U, false, ⟨9,2*h-2,1,false⟩,
       [⟨10,2*h-2,1,false⟩, ⟨11,0,1,false⟩, ⟨11,2*h-2,1,false⟩, ⟨12,0,1,false⟩, ⟨12,2*h-2,1,false⟩]⟩,
   ⟨.U, false, ⟨9,2*h-1,1,false⟩,
       [⟨11,2*h-1,1,false⟩, ⟨11,2*h,1,false⟩]⟩,
   ⟨.U, false, ⟨10,2*h-1,1,false⟩,
       [⟨12,2*h-1,1,false⟩, ⟨12,2*h,1,false⟩]⟩,
   ⟨.L, false, ⟨0,2*h,1,false⟩,
       [⟨0,2*h-3,1,false⟩, ⟨2,h-2,1,false⟩, ⟨2,h+1,1,false⟩, ⟨6,h-2,1,false⟩, ⟨6,h+1,1,false⟩, ⟨4,0,1,false⟩, ⟨7,0,1,false⟩, ⟨5,h-1,1,false⟩, ⟨5,h+2,1,false⟩]⟩,
   ⟨.L, false, ⟨0,0,h-3,false⟩,
       [⟨0,h,h-3,true⟩, ⟨2,1,h-3,true⟩, ⟨2,h+2,h-3,false⟩, ⟨6,1,h-3,true⟩, ⟨6,h+2,h-3,false⟩, ⟨4,1,h-3,false⟩, ⟨7,1,h-3,false⟩, ⟨5,2,h-3,true⟩, ⟨5,h+3,h-3,false⟩]⟩,
   ⟨.L, false, ⟨0,h-3,1,false⟩,
       [⟨0,h-1,1,false⟩, ⟨6,0,1,false⟩, ⟨6,2*h-1,1,false⟩, ⟨7,h-2,1,false⟩]⟩,
   ⟨.L, false, ⟨1,2*h,1,false⟩,
       [⟨7,2*h-3,1,false⟩, ⟨9,2*h-3,1,false⟩, ⟨10,2*h-3,1,false⟩, ⟨11,1,1,false⟩, ⟨11,2*h-3,1,false⟩, ⟨12,1,1,false⟩, ⟨12,2*h-3,1,false⟩]⟩,
   ⟨.L, false, ⟨1,0,h-3,false⟩,
       [⟨7,h,h-3,true⟩, ⟨9,2,h-3,false⟩, ⟨9,h,h-3,true⟩, ⟨10,2,h-3,false⟩, ⟨10,h,h-3,true⟩, ⟨11,2,h-3,false⟩, ⟨11,h,h-3,true⟩, ⟨12,2,h-3,false⟩, ⟨12,h,h-3,true⟩]⟩,
   ⟨.L, false, ⟨1,h-3,1,false⟩,
       [⟨7,h-1,1,false⟩]⟩,
   ⟨.L, false, ⟨2,h-1,1,false⟩,
       [⟨2,h,1,false⟩, ⟨6,h-1,1,false⟩, ⟨6,h,1,false⟩, ⟨4,2*h,1,false⟩, ⟨7,2*h,1,false⟩, ⟨5,h,1,false⟩, ⟨5,h+1,1,false⟩, ⟨10,2*h,1,false⟩]⟩,
   ⟨.L, false, ⟨3,2*h,1,false⟩,
       [⟨4,2*h-3,1,false⟩]⟩,
   ⟨.L, false, ⟨3,0,h-2,false⟩,
       [⟨4,h-1,h-2,true⟩]⟩,
   ⟨.C, false, ⟨0,0,1,false⟩,
       [⟨0,2*h-4,1,false⟩, ⟨1,0,1,false⟩, ⟨3,1,1,false⟩, ⟨13,2*h-4,1,false⟩, ⟨14,2*h-4,1,false⟩, ⟨15,2*h-4,1,false⟩, ⟨15,2,1,false⟩, ⟨18,0,1,false⟩, ⟨18,2*h-5,1,false⟩, ⟨19,0,1,false⟩, ⟨19,2*h-6,1,false⟩, ⟨9,2,1,false⟩, ⟨9,2*h-4,1,false⟩, ⟨10,2,1,false⟩, ⟨10,2*h-4,1,false⟩, ⟨11,2,1,false⟩, ⟨11,2*h-4,1,false⟩, ⟨12,2,1,false⟩, ⟨12,2*h-4,1,false⟩]⟩,
   ⟨.C, false, ⟨0,1,h-4,false⟩,
       [⟨0,h,h-4,true⟩, ⟨1,1,h-4,false⟩, ⟨3,2,h-4,false⟩, ⟨13,h,h-4,true⟩, ⟨13,3,h-4,false⟩, ⟨14,h,h-4,true⟩, ⟨14,3,h-4,false⟩, ⟨15,h,h-4,true⟩, ⟨15,3,h-4,false⟩, ⟨18,1,h-4,false⟩, ⟨18,h-1,h-4,true⟩, ⟨19,1,h-4,false⟩, ⟨19,h-2,h-4,true⟩, ⟨9,3,h-4,false⟩, ⟨9,h,h-4,true⟩, ⟨10,3,h-4,false⟩, ⟨10,h,h-4,true⟩, ⟨11,3,h-4,false⟩, ⟨11,h,h-4,true⟩, ⟨12,3,h-4,false⟩, ⟨12,h,h-4,true⟩]⟩,
   ⟨.C, false, ⟨0,h-3,1,false⟩,
       [⟨0,h-1,1,false⟩, ⟨1,h-3,1,false⟩, ⟨4,2*h-4,1,false⟩, ⟨6,0,1,false⟩, ⟨6,2*h-1,1,false⟩, ⟨7,h-2,1,false⟩, ⟨8,0,1,false⟩, ⟨8,1,1,false⟩, ⟨16,0,1,false⟩, ⟨16,2,1,false⟩, ⟨18,h-3,1,false⟩, ⟨18,h-2,1,false⟩]⟩,
   ⟨.C, false, ⟨0,2*h-3,1,false⟩,
       [⟨0,2*h,1,false⟩, ⟨1,2*h,1,false⟩, ⟨13,2*h-3,1,false⟩, ⟨14,2*h-3,1,false⟩, ⟨15,2*h-3,1,false⟩, ⟨14,0,1,false⟩, ⟨18,2*h-4,1,false⟩, ⟨18,2*h,1,false⟩, ⟨19,2*h,1,false⟩, ⟨9,2*h-3,1,false⟩, ⟨10,2*h-3,1,false⟩, ⟨11,1,1,false⟩, ⟨11,2*h-3,1,false⟩, ⟨12,1,1,false⟩, ⟨12,2*h-3,1,false⟩]⟩,
   ⟨.C, false, ⟨3,0,1,false⟩,
       [⟨13,0,1,false⟩, ⟨15,1,1,false⟩, ⟨19,2*h-5,1,false⟩]⟩,
   ⟨.C, false, ⟨3,2*h,1,false⟩,
       [⟨13,2*h,1,false⟩, ⟨15,0,1,false⟩, ⟨19,2*h-4,1,false⟩]⟩,
   ⟨.C, false, ⟨4,2*h-3,1,false⟩,
       [⟨7,h-1,1,false⟩, ⟨8,2,1,false⟩, ⟨8,2*h,1,false⟩, ⟨16,3,1,false⟩, ⟨16,2*h,1,false⟩, ⟨17,0,1,false⟩, ⟨17,2,1,false⟩]⟩,
   ⟨.C, false, ⟨10,2*h,1,false⟩,
       [⟨13,2*h-2,1,false⟩, ⟨14,2*h-2,1,false⟩, ⟨15,2*h-2,1,false⟩, ⟨13,2*h-1,1,false⟩]⟩,
   ⟨.C, false, ⟨13,1,1,false⟩,
       [⟨14,1,1,false⟩]⟩,
   ⟨.C, false, ⟨13,2,1,false⟩,
       [⟨14,2,1,false⟩]⟩,
   ⟨.C, false, ⟨13,h-1,1,false⟩,
       [⟨14,h-1,1,false⟩, ⟨15,h-1,1,false⟩, ⟨17,1,1,false⟩, ⟨19,h-3,1,false⟩]⟩,
   ⟨.C, false, ⟨14,2*h-1,1,false⟩,
       [⟨15,2*h-1,1,false⟩]⟩,
   ⟨.C, false, ⟨14,2*h,1,false⟩,
       [⟨15,2*h,1,false⟩]⟩,
   ⟨.C, false, ⟨18,2*h-3,1,false⟩,
       [⟨19,2*h-3,1,false⟩]⟩,
   ⟨.C, false, ⟨18,2*h-2,1,false⟩,
       [⟨19,2*h-2,1,false⟩]⟩,
   ⟨.C, false, ⟨18,2*h-1,1,false⟩,
       [⟨19,2*h-1,1,false⟩]⟩,
   ⟨.C, true, ⟨16,1,1,false⟩,
       [⟨4,2*h,1,false⟩, ⟨7,2*h,1,false⟩, ⟨2,1,h-1,false⟩, ⟨6,1,h-1,false⟩, ⟨2,h,h-1,false⟩, ⟨6,h,h-1,false⟩, ⟨4,0,h-2,false⟩, ⟨7,0,h-2,false⟩, ⟨4,h-1,h-3,false⟩, ⟨5,2,h-2,false⟩, ⟨5,h,h,false⟩]⟩,
   ⟨.C, true, ⟨8,3,1,false⟩,
       [⟨7,h,h-2,false⟩, ⟨8,4,h-4,false⟩, ⟨16,4,h-4,false⟩, ⟨8,h,h,false⟩, ⟨16,h,h,false⟩, ⟨17,3,h-3,false⟩, ⟨17,h,h+1,false⟩]⟩]

def Matches (h : ℕ) (D : Wedge → ZMod (gir h)) (N : ℕ) : Prop :=
  ∀ p ∈ packets h, ∀ x ∈ p.rest, ∀ i < x.len,
    val D (if p.tag = .L then N else N+1) (piece h x.r (x.idx i) p.tag) =
    val D (if p.tag = .L then N else N+1)
      (piece h p.anchor.r (p.anchor.idx (if p.pool then 0 else i)) p.tag)

end Shortest.Tel.Master

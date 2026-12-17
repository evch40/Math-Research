import PacketBase
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases

/-!
# Coverage of the affine packets

No comparison of projected words is needed here.  A row is denoted by
its full summand x and the lower cut summand y, with x-y the singleton.
For singletons used as whole templates take y=0. Each ray is an interval
of indices, so only signed endpoints matter for exact multiplicities.
-/

open Finset
namespace Shortest.Tel.Master

def table (h : ℕ) : List (Tag × Ray) :=
  (packets h).flatMap fun p => (p.anchor :: p.rest).map (Prod.mk p.tag)

def selectRow (h r : ℕ) := (table h).filter fun e => e.2.r == r

variable {M : Type*} [AddCommGroup M]

def edge (F G : ℕ → ℕ → M) (tag : Tag) (r j : ℕ) : M :=
  match tag with
  | .U => F r j
  | .L => G r j
  | .C => if single r then F r j else F r j - G r j

def contribution (F G : ℕ → ℕ → M) (e : Tag × Ray) : M :=
  edge F G e.1 e.2.r (e.2.lo+e.2.len) - edge F G e.1 e.2.r e.2.lo

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

private theorem cover_0 {h : ℕ} (hh : 5 ≤ h) (F G : ℕ → ℕ → M) :
    ((selectRow h 0).map (contribution F G)).sum =
      F 0 (gir h) - F 0 0 := by
  change (([(.U,⟨0,h-2,1,false⟩),
            (.U,⟨0,2*h-2,1,false⟩),
            (.U,⟨0,2*h-1,1,false⟩),
            (.L,⟨0,2*h,1,false⟩),
            (.L,⟨0,2*h-3,1,false⟩),
            (.L,⟨0,0,h-3,false⟩),
            (.L,⟨0,h,h-3,true⟩),
            (.L,⟨0,h-3,1,false⟩),
            (.L,⟨0,h-1,1,false⟩),
            (.C,⟨0,0,1,false⟩),
            (.C,⟨0,2*h-4,1,false⟩),
            (.C,⟨0,1,h-4,false⟩),
            (.C,⟨0,h,h-4,true⟩),
            (.C,⟨0,h-3,1,false⟩),
            (.C,⟨0,h-1,1,false⟩),
            (.C,⟨0,2*h-3,1,false⟩),
            (.C,⟨0,2*h,1,false⟩)] :
    List (Tag × Ray)).map (contribution F G)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, contribution, edge,
    show ¬single 0 by decide, ite_false, gir,
    show (h-2)+(1) = h-1 by omega,
    show (2*h-2)+(1) = 2*h-1 by omega,
    show (2*h-1)+(1) = 2*h by omega,
    show (2*h-3)+(1) = 2*h-2 by omega,
    show (0)+(h-3) = h-3 by omega,
    show (h)+(h-3) = 2*h-3 by omega,
    show (h-3)+(1) = h-2 by omega,
    show (h-1)+(1) = h by omega,
    show (0)+(1) = 1 by omega,
    show (2*h-4)+(1) = 2*h-3 by omega,
    show (1)+(h-4) = h-3 by omega,
    show (h)+(h-4) = 2*h-4 by omega]
  abel

private theorem cover_1 {h : ℕ} (hh : 5 ≤ h) (F G : ℕ → ℕ → M) :
    ((selectRow h 1).map (contribution F G)).sum =
      F 1 (gir h) - F 1 0 := by
  change (([(.U,⟨1,h-2,1,false⟩),
            (.U,⟨1,h-1,h+1,false⟩),
            (.L,⟨1,2*h,1,false⟩),
            (.L,⟨1,0,h-3,false⟩),
            (.L,⟨1,h-3,1,false⟩),
            (.C,⟨1,0,1,false⟩),
            (.C,⟨1,1,h-4,false⟩),
            (.C,⟨1,h-3,1,false⟩),
            (.C,⟨1,2*h,1,false⟩)] :
    List (Tag × Ray)).map (contribution F G)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, contribution, edge,
    show ¬single 1 by decide, ite_false, gir,
    show (h-2)+(1) = h-1 by omega,
    show (h-1)+(h+1) = 2*h by omega,
    show (0)+(h-3) = h-3 by omega,
    show (h-3)+(1) = h-2 by omega,
    show (0)+(1) = 1 by omega,
    show (1)+(h-4) = h-3 by omega]
  abel

private theorem cover_2 {h : ℕ} (hh : 5 ≤ h) (F G : ℕ → ℕ → M) :
    ((selectRow h 2).map (contribution F G)).sum =
      F 2 (gir h) - F 2 0 := by
  change (([(.U,⟨2,2*h,1,false⟩),
            (.U,⟨2,0,1,false⟩),
            (.U,⟨2,2*h-1,1,false⟩),
            (.L,⟨2,h-2,1,false⟩),
            (.L,⟨2,h+1,1,false⟩),
            (.L,⟨2,1,h-3,true⟩),
            (.L,⟨2,h+2,h-3,false⟩),
            (.L,⟨2,h-1,1,false⟩),
            (.L,⟨2,h,1,false⟩),
            (.C,⟨2,1,h-1,false⟩),
            (.C,⟨2,h,h-1,false⟩)] :
    List (Tag × Ray)).map (contribution F G)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, contribution, edge,
    show ¬single 2 by decide, ite_false, gir,
    show (0)+(1) = 1 by omega,
    show (2*h-1)+(1) = 2*h by omega,
    show (h-2)+(1) = h-1 by omega,
    show (h+1)+(1) = h+2 by omega,
    show (1)+(h-3) = h-2 by omega,
    show (h+2)+(h-3) = 2*h-1 by omega,
    show (h-1)+(1) = h by omega,
    show (1)+(h-1) = h by omega,
    show (h)+(h-1) = 2*h-1 by omega]
  abel

private theorem cover_3 {h : ℕ} (hh : 5 ≤ h) (F G : ℕ → ℕ → M) :
    ((selectRow h 3).map (contribution F G)).sum =
      F 3 (gir h) - F 3 0 := by
  change (([(.U,⟨3,h-1,h+1,false⟩),
            (.U,⟨3,h-2,1,false⟩),
            (.L,⟨3,2*h,1,false⟩),
            (.L,⟨3,0,h-2,false⟩),
            (.C,⟨3,1,1,false⟩),
            (.C,⟨3,2,h-4,false⟩),
            (.C,⟨3,0,1,false⟩),
            (.C,⟨3,2*h,1,false⟩)] :
    List (Tag × Ray)).map (contribution F G)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, contribution, edge,
    show ¬single 3 by decide, ite_false, gir,
    show (h-1)+(h+1) = 2*h by omega,
    show (h-2)+(1) = h-1 by omega,
    show (0)+(h-2) = h-2 by omega,
    show (1)+(1) = 2 by omega,
    show (2)+(h-4) = h-2 by omega,
    show (0)+(1) = 1 by omega]
  abel

private theorem cover_4 {h : ℕ} (hh : 5 ≤ h) (F G : ℕ → ℕ → M) :
    ((selectRow h 4).map (contribution F G)).sum =
      F 4 (gir h) - F 4 0 := by
  change (([(.U,⟨4,h-2,1,false⟩),
            (.U,⟨4,2*h-2,1,false⟩),
            (.U,⟨4,2*h-1,1,false⟩),
            (.L,⟨4,0,1,false⟩),
            (.L,⟨4,1,h-3,false⟩),
            (.L,⟨4,2*h,1,false⟩),
            (.L,⟨4,2*h-3,1,false⟩),
            (.L,⟨4,h-1,h-2,true⟩),
            (.C,⟨4,2*h-4,1,false⟩),
            (.C,⟨4,2*h-3,1,false⟩),
            (.C,⟨4,2*h,1,false⟩),
            (.C,⟨4,0,h-2,false⟩),
            (.C,⟨4,h-1,h-3,false⟩)] :
    List (Tag × Ray)).map (contribution F G)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, contribution, edge,
    show ¬single 4 by decide, ite_false, gir,
    show (h-2)+(1) = h-1 by omega,
    show (2*h-2)+(1) = 2*h-1 by omega,
    show (2*h-1)+(1) = 2*h by omega,
    show (0)+(1) = 1 by omega,
    show (1)+(h-3) = h-2 by omega,
    show (2*h-3)+(1) = 2*h-2 by omega,
    show (h-1)+(h-2) = 2*h-3 by omega,
    show (2*h-4)+(1) = 2*h-3 by omega,
    show (0)+(h-2) = h-2 by omega,
    show (h-1)+(h-3) = 2*h-4 by omega]
  abel

private theorem cover_5 {h : ℕ} (hh : 5 ≤ h) (F G : ℕ → ℕ → M) :
    ((selectRow h 5).map (contribution F G)).sum =
      F 5 (gir h) - F 5 0 := by
  change (([(.U,⟨5,1,1,false⟩),
            (.U,⟨5,2*h,1,false⟩),
            (.U,⟨5,0,1,false⟩),
            (.L,⟨5,h-1,1,false⟩),
            (.L,⟨5,h+2,1,false⟩),
            (.L,⟨5,2,h-3,true⟩),
            (.L,⟨5,h+3,h-3,false⟩),
            (.L,⟨5,h,1,false⟩),
            (.L,⟨5,h+1,1,false⟩),
            (.C,⟨5,2,h-2,false⟩),
            (.C,⟨5,h,h,false⟩)] :
    List (Tag × Ray)).map (contribution F G)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, contribution, edge,
    show ¬single 5 by decide, ite_false, gir,
    show (1)+(1) = 2 by omega,
    show (0)+(1) = 1 by omega,
    show (h-1)+(1) = h by omega,
    show (h+2)+(1) = h+3 by omega,
    show (2)+(h-3) = h-1 by omega,
    show (h+3)+(h-3) = 2*h by omega,
    show (h+1)+(1) = h+2 by omega,
    show (2)+(h-2) = h by omega,
    show (h)+(h) = 2*h by omega]
  abel

private theorem cover_6 {h : ℕ} (hh : 5 ≤ h) (F G : ℕ → ℕ → M) :
    ((selectRow h 6).map (contribution F G)).sum =
      F 6 (gir h) - F 6 0 := by
  change (([(.U,⟨6,2*h,1,false⟩),
            (.L,⟨6,h-2,1,false⟩),
            (.L,⟨6,h+1,1,false⟩),
            (.L,⟨6,1,h-3,true⟩),
            (.L,⟨6,h+2,h-3,false⟩),
            (.L,⟨6,0,1,false⟩),
            (.L,⟨6,2*h-1,1,false⟩),
            (.L,⟨6,h-1,1,false⟩),
            (.L,⟨6,h,1,false⟩),
            (.C,⟨6,0,1,false⟩),
            (.C,⟨6,2*h-1,1,false⟩),
            (.C,⟨6,1,h-1,false⟩),
            (.C,⟨6,h,h-1,false⟩)] :
    List (Tag × Ray)).map (contribution F G)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, contribution, edge,
    show ¬single 6 by decide, ite_false, gir,
    show (h-2)+(1) = h-1 by omega,
    show (h+1)+(1) = h+2 by omega,
    show (1)+(h-3) = h-2 by omega,
    show (h+2)+(h-3) = 2*h-1 by omega,
    show (0)+(1) = 1 by omega,
    show (2*h-1)+(1) = 2*h by omega,
    show (h-1)+(1) = h by omega,
    show (1)+(h-1) = h by omega,
    show (h)+(h-1) = 2*h-1 by omega]
  abel

private theorem cover_7 {h : ℕ} (hh : 5 ≤ h) (F G : ℕ → ℕ → M) :
    ((selectRow h 7).map (contribution F G)).sum =
      F 7 (gir h) - F 7 0 := by
  change (([(.U,⟨7,2*h-2,1,false⟩),
            (.U,⟨7,2*h-1,1,false⟩),
            (.L,⟨7,0,1,false⟩),
            (.L,⟨7,1,h-3,false⟩),
            (.L,⟨7,h-2,1,false⟩),
            (.L,⟨7,2*h-3,1,false⟩),
            (.L,⟨7,h,h-3,true⟩),
            (.L,⟨7,h-1,1,false⟩),
            (.L,⟨7,2*h,1,false⟩),
            (.C,⟨7,h-2,1,false⟩),
            (.C,⟨7,h-1,1,false⟩),
            (.C,⟨7,2*h,1,false⟩),
            (.C,⟨7,0,h-2,false⟩),
            (.C,⟨7,h,h-2,false⟩)] :
    List (Tag × Ray)).map (contribution F G)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, contribution, edge,
    show ¬single 7 by decide, ite_false, gir,
    show (2*h-2)+(1) = 2*h-1 by omega,
    show (2*h-1)+(1) = 2*h by omega,
    show (0)+(1) = 1 by omega,
    show (1)+(h-3) = h-2 by omega,
    show (h-2)+(1) = h-1 by omega,
    show (2*h-3)+(1) = 2*h-2 by omega,
    show (h)+(h-3) = 2*h-3 by omega,
    show (h-1)+(1) = h by omega,
    show (0)+(h-2) = h-2 by omega,
    show (h)+(h-2) = 2*h-2 by omega]
  abel

private theorem cover_8 {h : ℕ} (hh : 5 ≤ h) (F G : ℕ → ℕ → M) :
    ((selectRow h 8).map (contribution F G)).sum =
      F 8 (gir h) - F 8 0 := by
  change (([(.C,⟨8,0,1,false⟩),
            (.C,⟨8,1,1,false⟩),
            (.C,⟨8,2,1,false⟩),
            (.C,⟨8,2*h,1,false⟩),
            (.C,⟨8,3,1,false⟩),
            (.C,⟨8,4,h-4,false⟩),
            (.C,⟨8,h,h,false⟩)] :
    List (Tag × Ray)).map (contribution F G)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, contribution, edge,
    show single 8 by decide, ite_true, gir,
    show (0)+(1) = 1 by omega,
    show (1)+(1) = 2 by omega,
    show (2)+(1) = 3 by omega,
    show (3)+(1) = 4 by omega,
    show (4)+(h-4) = h by omega,
    show (h)+(h) = 2*h by omega]
  abel

private theorem cover_9 {h : ℕ} (hh : 5 ≤ h) (F G : ℕ → ℕ → M) :
    ((selectRow h 9).map (contribution F G)).sum =
      F 9 (gir h) - F 9 0 := by
  change (([(.U,⟨9,2*h,1,false⟩),
            (.U,⟨9,0,1,false⟩),
            (.U,⟨9,1,1,false⟩),
            (.U,⟨9,h-1,1,false⟩),
            (.U,⟨9,2*h-2,1,false⟩),
            (.U,⟨9,2*h-1,1,false⟩),
            (.L,⟨9,2*h-3,1,false⟩),
            (.L,⟨9,2,h-3,false⟩),
            (.L,⟨9,h,h-3,true⟩),
            (.C,⟨9,2,1,false⟩),
            (.C,⟨9,2*h-4,1,false⟩),
            (.C,⟨9,3,h-4,false⟩),
            (.C,⟨9,h,h-4,true⟩),
            (.C,⟨9,2*h-3,1,false⟩)] :
    List (Tag × Ray)).map (contribution F G)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, contribution, edge,
    show ¬single 9 by decide, ite_false, gir,
    show (0)+(1) = 1 by omega,
    show (1)+(1) = 2 by omega,
    show (h-1)+(1) = h by omega,
    show (2*h-2)+(1) = 2*h-1 by omega,
    show (2*h-1)+(1) = 2*h by omega,
    show (2*h-3)+(1) = 2*h-2 by omega,
    show (2)+(h-3) = h-1 by omega,
    show (h)+(h-3) = 2*h-3 by omega,
    show (2)+(1) = 3 by omega,
    show (2*h-4)+(1) = 2*h-3 by omega,
    show (3)+(h-4) = h-1 by omega,
    show (h)+(h-4) = 2*h-4 by omega]
  abel

private theorem cover_10 {h : ℕ} (hh : 5 ≤ h) (F G : ℕ → ℕ → M) :
    ((selectRow h 10).map (contribution F G)).sum =
      F 10 (gir h) - F 10 0 := by
  change (([(.U,⟨10,0,1,false⟩),
            (.U,⟨10,1,1,false⟩),
            (.U,⟨10,h-1,1,false⟩),
            (.U,⟨10,2*h-2,1,false⟩),
            (.U,⟨10,2*h-1,1,false⟩),
            (.L,⟨10,2*h-3,1,false⟩),
            (.L,⟨10,2,h-3,false⟩),
            (.L,⟨10,h,h-3,true⟩),
            (.L,⟨10,2*h,1,false⟩),
            (.C,⟨10,2,1,false⟩),
            (.C,⟨10,2*h-4,1,false⟩),
            (.C,⟨10,3,h-4,false⟩),
            (.C,⟨10,h,h-4,true⟩),
            (.C,⟨10,2*h-3,1,false⟩),
            (.C,⟨10,2*h,1,false⟩)] :
    List (Tag × Ray)).map (contribution F G)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, contribution, edge,
    show ¬single 10 by decide, ite_false, gir,
    show (0)+(1) = 1 by omega,
    show (1)+(1) = 2 by omega,
    show (h-1)+(1) = h by omega,
    show (2*h-2)+(1) = 2*h-1 by omega,
    show (2*h-1)+(1) = 2*h by omega,
    show (2*h-3)+(1) = 2*h-2 by omega,
    show (2)+(h-3) = h-1 by omega,
    show (h)+(h-3) = 2*h-3 by omega,
    show (2)+(1) = 3 by omega,
    show (2*h-4)+(1) = 2*h-3 by omega,
    show (3)+(h-4) = h-1 by omega,
    show (h)+(h-4) = 2*h-4 by omega]
  abel

private theorem cover_11 {h : ℕ} (hh : 5 ≤ h) (F G : ℕ → ℕ → M) :
    ((selectRow h 11).map (contribution F G)).sum =
      F 11 (gir h) - F 11 0 := by
  change (([(.U,⟨11,h-1,1,false⟩),
            (.U,⟨11,0,1,false⟩),
            (.U,⟨11,2*h-2,1,false⟩),
            (.U,⟨11,2*h-1,1,false⟩),
            (.U,⟨11,2*h,1,false⟩),
            (.L,⟨11,1,1,false⟩),
            (.L,⟨11,2*h-3,1,false⟩),
            (.L,⟨11,2,h-3,false⟩),
            (.L,⟨11,h,h-3,true⟩),
            (.C,⟨11,2,1,false⟩),
            (.C,⟨11,2*h-4,1,false⟩),
            (.C,⟨11,3,h-4,false⟩),
            (.C,⟨11,h,h-4,true⟩),
            (.C,⟨11,1,1,false⟩),
            (.C,⟨11,2*h-3,1,false⟩)] :
    List (Tag × Ray)).map (contribution F G)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, contribution, edge,
    show ¬single 11 by decide, ite_false, gir,
    show (h-1)+(1) = h by omega,
    show (0)+(1) = 1 by omega,
    show (2*h-2)+(1) = 2*h-1 by omega,
    show (2*h-1)+(1) = 2*h by omega,
    show (1)+(1) = 2 by omega,
    show (2*h-3)+(1) = 2*h-2 by omega,
    show (2)+(h-3) = h-1 by omega,
    show (h)+(h-3) = 2*h-3 by omega,
    show (2)+(1) = 3 by omega,
    show (2*h-4)+(1) = 2*h-3 by omega,
    show (3)+(h-4) = h-1 by omega,
    show (h)+(h-4) = 2*h-4 by omega]
  abel

private theorem cover_12 {h : ℕ} (hh : 5 ≤ h) (F G : ℕ → ℕ → M) :
    ((selectRow h 12).map (contribution F G)).sum =
      F 12 (gir h) - F 12 0 := by
  change (([(.U,⟨12,h-1,1,false⟩),
            (.U,⟨12,0,1,false⟩),
            (.U,⟨12,2*h-2,1,false⟩),
            (.U,⟨12,2*h-1,1,false⟩),
            (.U,⟨12,2*h,1,false⟩),
            (.L,⟨12,1,1,false⟩),
            (.L,⟨12,2*h-3,1,false⟩),
            (.L,⟨12,2,h-3,false⟩),
            (.L,⟨12,h,h-3,true⟩),
            (.C,⟨12,2,1,false⟩),
            (.C,⟨12,2*h-4,1,false⟩),
            (.C,⟨12,3,h-4,false⟩),
            (.C,⟨12,h,h-4,true⟩),
            (.C,⟨12,1,1,false⟩),
            (.C,⟨12,2*h-3,1,false⟩)] :
    List (Tag × Ray)).map (contribution F G)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, contribution, edge,
    show ¬single 12 by decide, ite_false, gir,
    show (h-1)+(1) = h by omega,
    show (0)+(1) = 1 by omega,
    show (2*h-2)+(1) = 2*h-1 by omega,
    show (2*h-1)+(1) = 2*h by omega,
    show (1)+(1) = 2 by omega,
    show (2*h-3)+(1) = 2*h-2 by omega,
    show (2)+(h-3) = h-1 by omega,
    show (h)+(h-3) = 2*h-3 by omega,
    show (2)+(1) = 3 by omega,
    show (2*h-4)+(1) = 2*h-3 by omega,
    show (3)+(h-4) = h-1 by omega,
    show (h)+(h-4) = 2*h-4 by omega]
  abel

private theorem cover_13 {h : ℕ} (hh : 5 ≤ h) (F G : ℕ → ℕ → M) :
    ((selectRow h 13).map (contribution F G)).sum =
      F 13 (gir h) - F 13 0 := by
  change (([(.C,⟨13,2*h-4,1,false⟩),
            (.C,⟨13,h,h-4,true⟩),
            (.C,⟨13,3,h-4,false⟩),
            (.C,⟨13,2*h-3,1,false⟩),
            (.C,⟨13,0,1,false⟩),
            (.C,⟨13,2*h,1,false⟩),
            (.C,⟨13,2*h-2,1,false⟩),
            (.C,⟨13,2*h-1,1,false⟩),
            (.C,⟨13,1,1,false⟩),
            (.C,⟨13,2,1,false⟩),
            (.C,⟨13,h-1,1,false⟩)] :
    List (Tag × Ray)).map (contribution F G)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, contribution, edge,
    show single 13 by decide, ite_true, gir,
    show (2*h-4)+(1) = 2*h-3 by omega,
    show (h)+(h-4) = 2*h-4 by omega,
    show (3)+(h-4) = h-1 by omega,
    show (2*h-3)+(1) = 2*h-2 by omega,
    show (0)+(1) = 1 by omega,
    show (2*h-2)+(1) = 2*h-1 by omega,
    show (2*h-1)+(1) = 2*h by omega,
    show (1)+(1) = 2 by omega,
    show (2)+(1) = 3 by omega,
    show (h-1)+(1) = h by omega]
  abel

private theorem cover_14 {h : ℕ} (hh : 5 ≤ h) (F G : ℕ → ℕ → M) :
    ((selectRow h 14).map (contribution F G)).sum =
      F 14 (gir h) - F 14 0 := by
  change (([(.C,⟨14,2*h-4,1,false⟩),
            (.C,⟨14,h,h-4,true⟩),
            (.C,⟨14,3,h-4,false⟩),
            (.C,⟨14,2*h-3,1,false⟩),
            (.C,⟨14,0,1,false⟩),
            (.C,⟨14,2*h-2,1,false⟩),
            (.C,⟨14,1,1,false⟩),
            (.C,⟨14,2,1,false⟩),
            (.C,⟨14,h-1,1,false⟩),
            (.C,⟨14,2*h-1,1,false⟩),
            (.C,⟨14,2*h,1,false⟩)] :
    List (Tag × Ray)).map (contribution F G)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, contribution, edge,
    show single 14 by decide, ite_true, gir,
    show (2*h-4)+(1) = 2*h-3 by omega,
    show (h)+(h-4) = 2*h-4 by omega,
    show (3)+(h-4) = h-1 by omega,
    show (2*h-3)+(1) = 2*h-2 by omega,
    show (0)+(1) = 1 by omega,
    show (2*h-2)+(1) = 2*h-1 by omega,
    show (1)+(1) = 2 by omega,
    show (2)+(1) = 3 by omega,
    show (h-1)+(1) = h by omega,
    show (2*h-1)+(1) = 2*h by omega]
  abel

private theorem cover_15 {h : ℕ} (hh : 5 ≤ h) (F G : ℕ → ℕ → M) :
    ((selectRow h 15).map (contribution F G)).sum =
      F 15 (gir h) - F 15 0 := by
  change (([(.C,⟨15,2*h-4,1,false⟩),
            (.C,⟨15,2,1,false⟩),
            (.C,⟨15,h,h-4,true⟩),
            (.C,⟨15,3,h-4,false⟩),
            (.C,⟨15,2*h-3,1,false⟩),
            (.C,⟨15,1,1,false⟩),
            (.C,⟨15,0,1,false⟩),
            (.C,⟨15,2*h-2,1,false⟩),
            (.C,⟨15,h-1,1,false⟩),
            (.C,⟨15,2*h-1,1,false⟩),
            (.C,⟨15,2*h,1,false⟩)] :
    List (Tag × Ray)).map (contribution F G)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, contribution, edge,
    show single 15 by decide, ite_true, gir,
    show (2*h-4)+(1) = 2*h-3 by omega,
    show (2)+(1) = 3 by omega,
    show (h)+(h-4) = 2*h-4 by omega,
    show (3)+(h-4) = h-1 by omega,
    show (2*h-3)+(1) = 2*h-2 by omega,
    show (1)+(1) = 2 by omega,
    show (0)+(1) = 1 by omega,
    show (2*h-2)+(1) = 2*h-1 by omega,
    show (h-1)+(1) = h by omega,
    show (2*h-1)+(1) = 2*h by omega]
  abel

private theorem cover_16 {h : ℕ} (hh : 5 ≤ h) (F G : ℕ → ℕ → M) :
    ((selectRow h 16).map (contribution F G)).sum =
      F 16 (gir h) - F 16 0 := by
  change (([(.C,⟨16,0,1,false⟩),
            (.C,⟨16,2,1,false⟩),
            (.C,⟨16,3,1,false⟩),
            (.C,⟨16,2*h,1,false⟩),
            (.C,⟨16,1,1,false⟩),
            (.C,⟨16,4,h-4,false⟩),
            (.C,⟨16,h,h,false⟩)] :
    List (Tag × Ray)).map (contribution F G)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, contribution, edge,
    show single 16 by decide, ite_true, gir,
    show (0)+(1) = 1 by omega,
    show (2)+(1) = 3 by omega,
    show (3)+(1) = 4 by omega,
    show (1)+(1) = 2 by omega,
    show (4)+(h-4) = h by omega,
    show (h)+(h) = 2*h by omega]
  abel

private theorem cover_17 {h : ℕ} (hh : 5 ≤ h) (F G : ℕ → ℕ → M) :
    ((selectRow h 17).map (contribution F G)).sum =
      F 17 (gir h) - F 17 0 := by
  change (([(.C,⟨17,0,1,false⟩),
            (.C,⟨17,2,1,false⟩),
            (.C,⟨17,1,1,false⟩),
            (.C,⟨17,3,h-3,false⟩),
            (.C,⟨17,h,h+1,false⟩)] :
    List (Tag × Ray)).map (contribution F G)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, contribution, edge,
    show single 17 by decide, ite_true, gir,
    show (0)+(1) = 1 by omega,
    show (2)+(1) = 3 by omega,
    show (1)+(1) = 2 by omega,
    show (3)+(h-3) = h by omega,
    show (h)+(h+1) = 2*h+1 by omega]
  abel

private theorem cover_18 {h : ℕ} (hh : 5 ≤ h) (F G : ℕ → ℕ → M) :
    ((selectRow h 18).map (contribution F G)).sum =
      F 18 (gir h) - F 18 0 := by
  change (([(.C,⟨18,0,1,false⟩),
            (.C,⟨18,2*h-5,1,false⟩),
            (.C,⟨18,1,h-4,false⟩),
            (.C,⟨18,h-1,h-4,true⟩),
            (.C,⟨18,h-3,1,false⟩),
            (.C,⟨18,h-2,1,false⟩),
            (.C,⟨18,2*h-4,1,false⟩),
            (.C,⟨18,2*h,1,false⟩),
            (.C,⟨18,2*h-3,1,false⟩),
            (.C,⟨18,2*h-2,1,false⟩),
            (.C,⟨18,2*h-1,1,false⟩)] :
    List (Tag × Ray)).map (contribution F G)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, contribution, edge,
    show single 18 by decide, ite_true, gir,
    show (0)+(1) = 1 by omega,
    show (2*h-5)+(1) = 2*h-4 by omega,
    show (1)+(h-4) = h-3 by omega,
    show (h-1)+(h-4) = 2*h-5 by omega,
    show (h-3)+(1) = h-2 by omega,
    show (h-2)+(1) = h-1 by omega,
    show (2*h-4)+(1) = 2*h-3 by omega,
    show (2*h-3)+(1) = 2*h-2 by omega,
    show (2*h-2)+(1) = 2*h-1 by omega,
    show (2*h-1)+(1) = 2*h by omega]
  abel

private theorem cover_19 {h : ℕ} (hh : 5 ≤ h) (F G : ℕ → ℕ → M) :
    ((selectRow h 19).map (contribution F G)).sum =
      F 19 (gir h) - F 19 0 := by
  change (([(.C,⟨19,0,1,false⟩),
            (.C,⟨19,2*h-6,1,false⟩),
            (.C,⟨19,1,h-4,false⟩),
            (.C,⟨19,h-2,h-4,true⟩),
            (.C,⟨19,2*h,1,false⟩),
            (.C,⟨19,2*h-5,1,false⟩),
            (.C,⟨19,2*h-4,1,false⟩),
            (.C,⟨19,h-3,1,false⟩),
            (.C,⟨19,2*h-3,1,false⟩),
            (.C,⟨19,2*h-2,1,false⟩),
            (.C,⟨19,2*h-1,1,false⟩)] :
    List (Tag × Ray)).map (contribution F G)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, contribution, edge,
    show single 19 by decide, ite_true, gir,
    show (0)+(1) = 1 by omega,
    show (2*h-6)+(1) = 2*h-5 by omega,
    show (1)+(h-4) = h-3 by omega,
    show (h-2)+(h-4) = 2*h-6 by omega,
    show (2*h-5)+(1) = 2*h-4 by omega,
    show (2*h-4)+(1) = 2*h-3 by omega,
    show (h-3)+(1) = h-2 by omega,
    show (2*h-3)+(1) = 2*h-2 by omega,
    show (2*h-2)+(1) = 2*h-1 by omega,
    show (2*h-1)+(1) = 2*h by omega]
  abel

private theorem split_rows (l : List (Tag × Ray)) (f : Tag × Ray → M)
    (hl : ∀ x ∈ l, x.2.r < 20) :
    (l.map f).sum = ∑ r ∈ range 20,
      ((l.filter fun e => e.2.r == r).map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : x.2.r ∈ range 20 := mem_range.mpr (hl x (by simp))
    rw [List.map_cons,List.sum_cons,ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
    conv_lhs =>
      lhs
      rw [← show (∑ i ∈ range 20, if i = x.2.r then f x else 0) = f x by
        rw [sum_ite_eq',ite_eq_left hx]]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    by_cases hs : x.2.r = r
    · subst r; simp
    · simp [hs,Ne.symm hs]

private theorem table_bound (h : ℕ) : ∀ x ∈ table h, x.2.r < 20 := by
  have hf : (table h).all (fun x => decide (x.2.r < 20)) = true := by rfl
  exact fun x hx => of_decide_eq_true (List.all_eq_true.mp hf x hx)

private theorem coverage_row {h r : ℕ} (hh : 5 ≤ h) (hr : r < 20) (F G : ℕ → ℕ → M) :
    ((selectRow h r).map (contribution F G)).sum =
      F r (gir h) - F r 0 := by
  interval_cases r
  · exact cover_0 hh F G
  · exact cover_1 hh F G
  · exact cover_2 hh F G
  · exact cover_3 hh F G
  · exact cover_4 hh F G
  · exact cover_5 hh F G
  · exact cover_6 hh F G
  · exact cover_7 hh F G
  · exact cover_8 hh F G
  · exact cover_9 hh F G
  · exact cover_10 hh F G
  · exact cover_11 hh F G
  · exact cover_12 hh F G
  · exact cover_13 hh F G
  · exact cover_14 hh F G
  · exact cover_15 hh F G
  · exact cover_16 hh F G
  · exact cover_17 hh F G
  · exact cover_18 hh F G
  · exact cover_19 hh F G

theorem coverage {h : ℕ} (hh : 5 ≤ h) (F G : ℕ → ℕ → M) :
    ((table h).map (contribution F G)).sum =
      ∑ r ∈ range 20, (F r (gir h) - F r 0) := by
  rw [split_rows _ _ (table_bound h)]
  apply sum_congr rfl
  exact fun r hr => coverage_row hh (mem_range.mp hr) F G

#print axioms coverage

end Shortest.Tel.Master

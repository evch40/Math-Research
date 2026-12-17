import RCompare

/-! ## Explicit affine seam certificates
No computation outside the Lean kernel is used to infer an equality.
-/

namespace Shortest.Tel.Master.Ribbon

set_option maxRecDepth 8000
set_option maxHeartbeats 12000000

private def deck0 : List (List Tree) :=
  [
  [
    .leaf ⟨false, false, false, [], [.alt true ⟨4,2,0⟩], [], []⟩,
    .leaf ⟨false, false, false, [], [.alt false ⟨5,2,0⟩], [], []⟩],
  [
    .leaf ⟨true, false, true, [.literal (true,false,false)], [], [], [.literal (true,false,false)]⟩,
    .leaf ⟨true, false, true, [.literal (true,false,false)], [], [], [.literal (true,false,false)]⟩],
  [
    .leaf ⟨false, true, true, [], [], [], [.literal (true,false,false), .literal (false,false,true), .alt false ⟨7,4,0⟩]⟩,
    .leaf ⟨false, true, true, [], [], [], [.literal (true,false,false), .literal (false,false,true), .alt false ⟨9,4,0⟩]⟩],
  [
    .leaf ⟨false, false, false, [], [.alt true ⟨3,2,0⟩], [.alt true ⟨1,0,0⟩], []⟩,
    .leaf ⟨false, false, false, [], [.alt false ⟨4,2,0⟩], [.alt false ⟨1,0,0⟩], []⟩],
  [
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .x (.leaf ⟨false, false, false, [], [], [], []⟩) (.leaf ⟨false, false, false, [], [], [], []⟩),
    .x (.leaf ⟨false, false, false, [], [], [], []⟩) (.leaf ⟨false, false, false, [], [], [], []⟩),
    .y (.leaf ⟨false, false, false, [], [], [], []⟩) (.y (.leaf ⟨false, false, false, [], [], [], []⟩) (.leaf ⟨false, false, false, [], [], [], []⟩)),
    .y (.leaf ⟨false, false, false, [], [], [], []⟩) (.leaf ⟨false, false, false, [], [], [], []⟩),
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .x (.leaf ⟨false, false, false, [], [], [], []⟩) (.leaf ⟨false, false, false, [], [], [], []⟩),
    .y (.leaf ⟨false, false, false, [], [], [], []⟩) (.y (.leaf ⟨false, false, false, [], [], [], []⟩) (.leaf ⟨false, false, false, [], [], [], []⟩)),
    .y (.leaf ⟨false, false, false, [], [], [], []⟩) (.leaf ⟨false, false, false, [], [], [], []⟩)],
  [
    .leaf ⟨true, true, false, [], [.literal (true,false,false), .alt false ⟨3,2,0⟩], [], [.alt true ⟨1,0,0⟩]⟩,
    .leaf ⟨true, true, false, [], [.literal (true,false,false), .alt false ⟨4,2,0⟩], [], [.alt false ⟨1,0,0⟩]⟩],
  [
    .leaf ⟨false, false, false, [], [.alt true ⟨2,2,0⟩], [.alt true ⟨1,0,0⟩], []⟩,
    .leaf ⟨false, false, false, [], [.alt false ⟨3,2,0⟩], [.alt false ⟨1,0,0⟩], []⟩]]
private theorem checked0 : trials (block 0 7) deck0 = true := by
  decide +kernel

private def deck7 : List (List Tree) :=
  [
  [
    .leaf ⟨false, true, true, [.alt false ⟨5,2,0⟩], [], [], []⟩,
    .leaf ⟨false, true, true, [.alt false ⟨6,2,0⟩], [], [], []⟩],
  [
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [], [], [], []⟩],
  [
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [], [], [], []⟩],
  [
    .leaf ⟨true, false, true, [.alt false ⟨4,2,0⟩], [], [], [.alt false ⟨5,2,0⟩]⟩,
    .leaf ⟨true, false, true, [.alt true ⟨5,2,0⟩], [], [], [.alt true ⟨6,2,0⟩]⟩],
  [
    .leaf ⟨true, true, false, [.alt false ⟨2,0,0⟩], [], [.alt true ⟨2,0,0⟩], []⟩,
    .leaf ⟨true, true, false, [.alt false ⟨2,0,0⟩], [], [.alt true ⟨2,0,0⟩], []⟩],
  [
    .leaf ⟨true, true, false, [.alt true ⟨2,0,0⟩], [], [.alt false ⟨2,0,0⟩], []⟩,
    .leaf ⟨true, true, false, [.alt true ⟨2,0,0⟩], [], [.alt false ⟨2,0,0⟩], []⟩],
  [
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [], [], [], []⟩]]
private theorem checked7 : trials (block 7 7) deck7 = true := by
  decide +kernel

private def deck14 : List (List Tree) :=
  [
  [
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [], [], [], []⟩],
  [
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [], [], [], []⟩],
  [
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [], [], [], []⟩],
  [
    .leaf ⟨true, false, true, [.alt true ⟨6,4,0⟩, .literal (false,false,true), .literal (true,false,false)], [], [], [.alt false ⟨8,4,0⟩]⟩,
    .leaf ⟨true, false, true, [.alt true ⟨8,4,0⟩, .literal (false,false,true), .literal (true,false,false)], [], [], [.alt false ⟨10,4,0⟩]⟩],
  [
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [], [], [], []⟩],
  [
    .leaf ⟨false, true, true, [.alt true ⟨8,4,0⟩, .literal (false,false,true), .literal (true,false,false)], [], [], [.alt false ⟨6,4,0⟩]⟩,
    .leaf ⟨false, true, true, [.alt true ⟨10,4,0⟩, .literal (false,false,true), .literal (true,false,false)], [], [], [.alt false ⟨8,4,0⟩]⟩],
  [
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [], [], [], []⟩]]
private theorem checked14 : trials (block 14 7) deck14 = true := by
  decide +kernel

private def deck21 : List (List Tree) :=
  [
  [
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [], [], [], []⟩],
  [
    .leaf ⟨true, false, true, [.alt false ⟨7,4,0⟩, .literal (false,false,true)], [], [], [.alt true ⟨8,4,0⟩]⟩,
    .leaf ⟨true, false, true, [.alt false ⟨9,4,0⟩, .literal (false,false,true)], [], [], [.alt true ⟨10,4,0⟩]⟩],
  [
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [], [], [], []⟩],
  [
    .leaf ⟨false, true, true, [.alt false ⟨9,4,0⟩, .literal (false,false,true)], [], [], [.alt true ⟨6,4,0⟩]⟩,
    .leaf ⟨false, true, true, [.alt false ⟨11,4,0⟩, .literal (false,false,true)], [], [], [.alt true ⟨8,4,0⟩]⟩],
  [
    .leaf ⟨true, false, true, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨1,0,0⟩]⟩,
    .leaf ⟨true, false, true, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨1,0,0⟩]⟩],
  [
    .leaf ⟨true, false, true, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨9,4,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨5,2,0⟩]⟩,
    .leaf ⟨true, false, true, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨11,4,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨6,2,0⟩]⟩],
  [
    .leaf ⟨true, true, false, [], [.literal (false,false,true), .literal (true,false,false), .alt false ⟨9,4,0⟩], [], [.alt false ⟨7,2,0⟩]⟩,
    .leaf ⟨true, true, false, [], [.literal (false,false,true), .literal (true,false,false), .alt false ⟨11,4,0⟩], [], [.alt false ⟨8,2,0⟩]⟩]]
private theorem checked21 : trials (block 21 7) deck21 = true := by
  decide +kernel

private def deck28 : List (List Tree) :=
  [
  [
    .leaf ⟨true, false, true, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨9,4,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨5,2,0⟩]⟩,
    .leaf ⟨true, false, true, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨11,4,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨6,2,0⟩]⟩],
  [
    .leaf ⟨true, true, false, [], [.literal (false,false,true), .literal (true,false,false), .alt false ⟨9,4,0⟩], [], [.alt false ⟨7,2,0⟩]⟩,
    .leaf ⟨true, true, false, [], [.literal (false,false,true), .literal (true,false,false), .alt false ⟨11,4,0⟩], [], [.alt false ⟨8,2,0⟩]⟩],
  [
    .leaf ⟨false, false, false, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨3,0,0⟩]⟩,
    .leaf ⟨false, false, false, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨3,0,0⟩]⟩],
  [
    .leaf ⟨false, false, false, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨3,0,0⟩]⟩,
    .leaf ⟨false, false, false, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨3,0,0⟩]⟩],
  [
    .leaf ⟨true, false, true, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨9,4,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨4,2,0⟩]⟩,
    .leaf ⟨true, false, true, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨11,4,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨5,2,0⟩]⟩],
  [
    .leaf ⟨true, true, false, [], [.literal (false,false,true), .literal (true,false,false), .alt false ⟨9,4,0⟩], [], [.alt false ⟨8,2,0⟩]⟩,
    .leaf ⟨true, true, false, [], [.literal (false,false,true), .literal (true,false,false), .alt false ⟨11,4,0⟩], [], [.alt false ⟨9,2,0⟩]⟩],
  [
    .x (.leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨1,0,0⟩]⟩) (.leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨1,0,0⟩]⟩),
    .y (.leaf ⟨true, false, true, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨1,0,0⟩]⟩) (.leaf ⟨true, false, true, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨1,0,0⟩]⟩),
    .y (.leaf ⟨true, false, true, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨1,0,0⟩]⟩) (.leaf ⟨true, false, true, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨1,0,0⟩]⟩),
    .leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨1,0,0⟩]⟩,
    .y (.leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨1,0,0⟩]⟩) (.leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨1,0,0⟩]⟩),
    .y (.leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨1,0,0⟩]⟩) (.leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨1,0,0⟩]⟩)]]
private theorem checked28 : trials (block 28 7) deck28 = true := by
  decide +kernel

private def deck35 : List (List Tree) :=
  [
  [
    .x (.leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨8,0,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨1,0,0⟩, .alt true ⟨5,0,0⟩]⟩) (.leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨12,4,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨1,0,0⟩, .alt true ⟨7,2,0⟩]⟩),
    .y (.leaf ⟨true, false, true, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨7,2,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨2,2,0⟩, .alt false ⟨5,2,0⟩]⟩) (.leaf ⟨true, false, true, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨11,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨2,2,0⟩, .alt false ⟨7,2,2⟩]⟩),
    .y (.leaf ⟨true, false, true, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨9,2,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨2,2,0⟩, .alt false ⟨6,2,0⟩]⟩) (.leaf ⟨true, false, true, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨13,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨2,2,0⟩, .alt false ⟨8,2,2⟩]⟩),
    .leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨10,4,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨1,0,0⟩, .alt true ⟨6,2,0⟩]⟩,
    .y (.leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨8,2,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨3,2,0⟩, .alt true ⟨6,2,0⟩]⟩) (.leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨12,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨3,2,0⟩, .alt true ⟨8,2,2⟩]⟩),
    .y (.leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨10,2,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨3,2,0⟩, .alt true ⟨7,2,0⟩]⟩) (.leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨14,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨3,2,0⟩, .alt true ⟨9,2,2⟩]⟩)],
  [
    .leaf ⟨true, true, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,4,0⟩], [], [.alt true ⟨7,2,0⟩]⟩,
    .y (.leaf ⟨true, true, false, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,2,0⟩], [], [.alt false ⟨7,2,0⟩]⟩) (.leaf ⟨true, true, false, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨11,2,4⟩], [], [.alt false ⟨9,2,2⟩]⟩),
    .leaf ⟨true, true, false, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,2,4⟩], [], [.alt false ⟨8,2,2⟩]⟩,
    .leaf ⟨true, true, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨10,4,0⟩], [], [.alt true ⟨8,2,0⟩]⟩,
    .y (.leaf ⟨true, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,2,0⟩], [], [.alt true ⟨8,2,0⟩]⟩) (.leaf ⟨true, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨12,2,4⟩], [], [.alt true ⟨10,2,2⟩]⟩),
    .leaf ⟨true, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨10,2,4⟩], [], [.alt true ⟨9,2,2⟩]⟩],
  [
    .x (.leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨8,0,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨1,0,0⟩, .alt true ⟨5,0,0⟩]⟩) (.leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨12,4,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨1,0,0⟩, .alt true ⟨7,2,0⟩]⟩),
    .y (.leaf ⟨true, false, true, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨7,2,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨2,2,0⟩, .alt false ⟨5,2,0⟩]⟩) (.leaf ⟨true, false, true, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨11,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨2,2,0⟩, .alt false ⟨7,2,2⟩]⟩),
    .y (.leaf ⟨true, false, true, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨9,2,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨2,2,0⟩, .alt false ⟨6,2,0⟩]⟩) (.leaf ⟨true, false, true, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨13,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨2,2,0⟩, .alt false ⟨8,2,2⟩]⟩),
    .leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨10,4,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨1,0,0⟩, .alt true ⟨6,2,0⟩]⟩,
    .y (.leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨8,2,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨3,2,0⟩, .alt true ⟨6,2,0⟩]⟩) (.leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨12,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨3,2,0⟩, .alt true ⟨8,2,2⟩]⟩),
    .y (.leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨10,2,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨3,2,0⟩, .alt true ⟨7,2,0⟩]⟩) (.leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨14,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨3,2,0⟩, .alt true ⟨9,2,2⟩]⟩)],
  [
    .leaf ⟨true, true, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,4,0⟩], [], [.alt true ⟨7,2,0⟩]⟩,
    .y (.leaf ⟨true, true, false, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,2,0⟩], [], [.alt false ⟨7,2,0⟩]⟩) (.leaf ⟨true, true, false, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨11,2,4⟩], [], [.alt false ⟨9,2,2⟩]⟩),
    .leaf ⟨true, true, false, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,2,4⟩], [], [.alt false ⟨8,2,2⟩]⟩,
    .leaf ⟨true, true, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨10,4,0⟩], [], [.alt true ⟨8,2,0⟩]⟩,
    .y (.leaf ⟨true, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,2,0⟩], [], [.alt true ⟨8,2,0⟩]⟩) (.leaf ⟨true, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨12,2,4⟩], [], [.alt true ⟨10,2,2⟩]⟩),
    .leaf ⟨true, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨10,2,4⟩], [], [.alt true ⟨9,2,2⟩]⟩],
  [
    .leaf ⟨false, false, false, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨3,0,0⟩]⟩,
    .y (.leaf ⟨false, false, false, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨3,0,0⟩]⟩) (.leaf ⟨false, false, false, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨3,0,0⟩]⟩),
    .leaf ⟨false, false, false, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨3,0,0⟩]⟩,
    .leaf ⟨false, false, false, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨3,0,0⟩]⟩,
    .y (.leaf ⟨false, false, false, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨3,0,0⟩]⟩) (.leaf ⟨false, false, false, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨3,0,0⟩]⟩),
    .leaf ⟨false, false, false, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨3,0,0⟩]⟩],
  [
    .leaf ⟨false, false, false, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨3,0,0⟩]⟩,
    .y (.leaf ⟨false, false, false, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨3,0,0⟩]⟩) (.leaf ⟨false, false, false, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨3,0,0⟩]⟩),
    .leaf ⟨false, false, false, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨3,0,0⟩]⟩,
    .leaf ⟨false, false, false, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨3,0,0⟩]⟩,
    .y (.leaf ⟨false, false, false, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨3,0,0⟩]⟩) (.leaf ⟨false, false, false, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨3,0,0⟩]⟩),
    .leaf ⟨false, false, false, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨3,0,0⟩]⟩],
  [
    .x (.leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨8,0,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨1,0,0⟩, .alt true ⟨4,0,0⟩]⟩) (.leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨12,4,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨1,0,0⟩, .alt true ⟨6,2,0⟩]⟩),
    .y (.leaf ⟨true, false, true, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨7,2,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨2,2,0⟩, .alt false ⟨4,2,0⟩]⟩) (.leaf ⟨true, false, true, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨11,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨2,2,0⟩, .alt false ⟨6,2,2⟩]⟩),
    .y (.leaf ⟨true, false, true, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨9,2,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨2,2,0⟩, .alt false ⟨5,2,0⟩]⟩) (.leaf ⟨true, false, true, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨13,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨2,2,0⟩, .alt false ⟨7,2,2⟩]⟩),
    .leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨10,4,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨1,0,0⟩, .alt true ⟨5,2,0⟩]⟩,
    .y (.leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨8,2,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨3,2,0⟩, .alt true ⟨5,2,0⟩]⟩) (.leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨12,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨3,2,0⟩, .alt true ⟨7,2,2⟩]⟩),
    .y (.leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨10,2,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨3,2,0⟩, .alt true ⟨6,2,0⟩]⟩) (.leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨14,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨3,2,0⟩, .alt true ⟨8,2,2⟩]⟩)]]
private theorem checked35 : trials (block 35 7) deck35 = true := by
  decide +kernel

private def deck42 : List (List Tree) :=
  [
  [
    .x (.leaf ⟨true, true, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,0,0⟩], [], [.alt true ⟨8,0,0⟩]⟩) (.leaf ⟨true, true, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨12,4,0⟩], [], [.alt true ⟨10,2,0⟩]⟩),
    .y (.leaf ⟨true, true, false, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,2,0⟩], [], [.alt false ⟨7,2,0⟩, .literal (true,false,false)]⟩) (.leaf ⟨true, true, false, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨11,2,4⟩], [], [.alt false ⟨10,2,2⟩]⟩),
    .y (.leaf ⟨true, true, false, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,2,0⟩], [], [.alt false ⟨9,2,0⟩]⟩) (.leaf ⟨true, true, false, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨13,2,4⟩], [], [.alt false ⟨11,2,2⟩]⟩),
    .leaf ⟨true, true, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨10,4,0⟩], [], [.alt true ⟨9,2,0⟩]⟩,
    .y (.leaf ⟨true, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,2,0⟩], [], [.alt true ⟨8,2,0⟩, .literal (true,false,false)]⟩) (.leaf ⟨true, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨12,2,4⟩], [], [.alt true ⟨11,2,2⟩]⟩),
    .y (.leaf ⟨true, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨10,2,0⟩], [], [.alt true ⟨10,2,0⟩]⟩) (.leaf ⟨true, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨14,2,4⟩], [], [.alt true ⟨12,2,2⟩]⟩)],
  [
    .leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨1,0,0⟩]⟩,
    .leaf ⟨true, false, true, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨1,0,0⟩]⟩],
  [
    .leaf ⟨true, false, true, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨6,2,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨3,2,0⟩, .alt true ⟨5,2,0⟩]⟩,
    .leaf ⟨true, false, true, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨7,2,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨4,2,0⟩, .alt false ⟨6,2,0⟩]⟩],
  [
    .leaf ⟨true, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,2,0⟩], [], [.alt true ⟨6,2,0⟩, .literal (true,false,false)]⟩,
    .leaf ⟨true, true, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,2,0⟩], [], [.alt false ⟨7,2,0⟩, .literal (true,false,false)]⟩],
  [
    .leaf ⟨false, false, false, [.alt true ⟨1,0,0⟩], [], [], [.alt true ⟨3,0,0⟩]⟩,
    .leaf ⟨false, false, false, [.alt false ⟨1,0,0⟩], [], [], [.alt false ⟨3,0,0⟩]⟩],
  [
    .leaf ⟨true, false, true, [], [.literal (false,false,true)], [.alt true ⟨1,0,0⟩], []⟩,
    .leaf ⟨true, false, true, [], [.literal (false,false,true)], [.alt true ⟨1,0,0⟩], []⟩],
  [
    .leaf ⟨false, true, true, [], [.literal (false,false,true), .literal (true,false,false), .alt false ⟨8,4,0⟩], [], [.alt false ⟨7,4,0⟩, .literal (true,false,false)]⟩,
    .leaf ⟨false, true, true, [], [.literal (false,false,true), .literal (true,false,false), .alt false ⟨10,4,0⟩], [], [.alt false ⟨9,4,0⟩, .literal (true,false,false)]⟩]]
private theorem checked42 : trials (block 42 7) deck42 = true := by
  decide +kernel

private def deck49 : List (List Tree) :=
  [
  [
    .leaf ⟨false, true, true, [], [.literal (false,false,true), .literal (true,false,false), .alt false ⟨8,4,0⟩], [], [.alt false ⟨7,4,0⟩, .literal (true,false,false)]⟩,
    .leaf ⟨false, true, true, [], [.literal (false,false,true), .literal (true,false,false), .alt false ⟨10,4,0⟩], [], [.alt false ⟨9,4,0⟩, .literal (true,false,false)]⟩],
  [
    .leaf ⟨false, false, false, [], [.literal (false,false,true), .literal (true,false,false), .alt false ⟨7,4,0⟩], [], [.alt false ⟨2,0,0⟩]⟩,
    .leaf ⟨false, false, false, [], [.literal (false,false,true), .literal (true,false,false), .alt false ⟨9,4,0⟩], [], [.alt false ⟨2,0,0⟩]⟩],
  [
    .leaf ⟨false, true, true, [], [.literal (false,false,true), .literal (true,false,false), .alt false ⟨8,4,0⟩], [], [.alt false ⟨7,4,0⟩, .literal (true,false,false)]⟩,
    .leaf ⟨false, true, true, [], [.literal (false,false,true), .literal (true,false,false), .alt false ⟨10,4,0⟩], [], [.alt false ⟨9,4,0⟩, .literal (true,false,false)]⟩],
  [
    .leaf ⟨false, false, false, [], [.literal (false,false,true), .literal (true,false,false), .alt false ⟨7,4,0⟩], [], [.alt false ⟨2,0,0⟩]⟩,
    .leaf ⟨false, false, false, [], [.literal (false,false,true), .literal (true,false,false), .alt false ⟨9,4,0⟩], [], [.alt false ⟨2,0,0⟩]⟩],
  [
    .leaf ⟨false, true, true, [], [.literal (false,false,true), .literal (true,false,false), .alt false ⟨8,4,0⟩], [], [.alt false ⟨7,4,0⟩, .literal (true,false,false)]⟩,
    .leaf ⟨false, true, true, [], [.literal (false,false,true), .literal (true,false,false), .alt false ⟨10,4,0⟩], [], [.alt false ⟨9,4,0⟩, .literal (true,false,false)]⟩],
  [
    .x (.leaf ⟨true, false, true, [], [.alt false ⟨1,0,0⟩], [.alt false ⟨1,0,0⟩], []⟩) (.leaf ⟨true, false, true, [], [.alt false ⟨1,0,0⟩], [.alt false ⟨1,0,0⟩], []⟩),
    .y (.leaf ⟨true, false, true, [], [.alt true ⟨1,0,0⟩], [.alt true ⟨1,0,0⟩], []⟩) (.leaf ⟨true, false, true, [], [.alt true ⟨1,0,0⟩], [.alt true ⟨1,0,0⟩], []⟩),
    .y (.leaf ⟨true, false, true, [], [.alt true ⟨1,0,0⟩], [.alt true ⟨1,0,0⟩], []⟩) (.leaf ⟨true, false, true, [], [.alt true ⟨1,0,0⟩], [.alt true ⟨1,0,0⟩], []⟩),
    .leaf ⟨true, false, true, [], [.alt false ⟨1,0,0⟩], [.alt false ⟨1,0,0⟩], []⟩,
    .y (.leaf ⟨true, false, true, [], [.alt false ⟨1,0,0⟩], [.alt false ⟨1,0,0⟩], []⟩) (.leaf ⟨true, false, true, [], [.alt false ⟨1,0,0⟩], [.alt false ⟨1,0,0⟩], []⟩),
    .y (.leaf ⟨true, false, true, [], [.alt false ⟨1,0,0⟩], [.alt false ⟨1,0,0⟩], []⟩) (.leaf ⟨true, false, true, [], [.alt false ⟨1,0,0⟩], [.alt false ⟨1,0,0⟩], []⟩)],
  [
    .leaf ⟨false, false, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,4,0⟩], [], [.alt true ⟨2,0,0⟩]⟩,
    .x (.y (.leaf ⟨false, false, false, [], [.alt true ⟨2,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨5,0,0⟩], [], [.alt false ⟨2,0,0⟩]⟩) (.leaf ⟨false, false, false, [], [.alt true ⟨2,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,0,4⟩], [], [.alt false ⟨2,0,0⟩]⟩)) (.y (.leaf ⟨false, false, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,2,0⟩], [], [.alt false ⟨2,0,0⟩]⟩) (.leaf ⟨false, false, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨11,2,4⟩], [], [.alt false ⟨2,0,0⟩]⟩)),
    .x (.leaf ⟨false, false, false, [], [.alt true ⟨2,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,0,4⟩], [], [.alt false ⟨2,0,0⟩]⟩) (.leaf ⟨false, false, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,2,4⟩], [], [.alt false ⟨2,0,0⟩]⟩),
    .leaf ⟨false, false, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,4,0⟩], [], [.alt true ⟨2,0,0⟩]⟩,
    .y (.leaf ⟨false, false, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,2,0⟩], [], [.alt true ⟨2,0,0⟩]⟩) (.leaf ⟨false, false, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨10,2,4⟩], [], [.alt true ⟨2,0,0⟩]⟩),
    .leaf ⟨false, false, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,2,4⟩], [], [.alt true ⟨2,0,0⟩]⟩]]
private theorem checked49 : trials (block 49 7) deck49 = true := by
  decide +kernel

private def deck56 : List (List Tree) :=
  [
  [
    .leaf ⟨false, true, true, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,4,0⟩], [], [.alt true ⟨6,4,0⟩, .literal (true,false,false), .literal (false,false,true)]⟩,
    .y (.leaf ⟨false, true, true, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,2,0⟩], [], [.alt false ⟨5,2,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨1,2,0⟩]⟩) (.leaf ⟨false, true, true, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨10,2,4⟩], [], [.alt false ⟨9,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨1,2,0⟩]⟩),
    .leaf ⟨false, true, true, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,2,4⟩], [], [.alt false ⟨7,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨1,2,0⟩]⟩,
    .leaf ⟨false, true, true, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,4,0⟩], [], [.alt true ⟨8,4,0⟩, .literal (true,false,false), .literal (false,false,true)]⟩,
    .y (.leaf ⟨false, true, true, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,2,0⟩], [], [.alt true ⟨6,2,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨2,2,0⟩]⟩) (.leaf ⟨false, true, true, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨11,2,4⟩], [], [.alt true ⟨10,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨2,2,0⟩]⟩),
    .leaf ⟨false, true, true, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,2,4⟩], [], [.alt true ⟨8,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨2,2,0⟩]⟩],
  [
    .leaf ⟨false, false, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,4,0⟩], [], [.alt true ⟨2,0,0⟩]⟩,
    .x (.y (.leaf ⟨false, false, false, [], [.alt true ⟨2,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨5,0,0⟩], [], [.alt false ⟨2,0,0⟩]⟩) (.leaf ⟨false, false, false, [], [.alt true ⟨2,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,0,4⟩], [], [.alt false ⟨2,0,0⟩]⟩)) (.y (.leaf ⟨false, false, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,2,0⟩], [], [.alt false ⟨2,0,0⟩]⟩) (.leaf ⟨false, false, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨11,2,4⟩], [], [.alt false ⟨2,0,0⟩]⟩)),
    .x (.leaf ⟨false, false, false, [], [.alt true ⟨2,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,0,4⟩], [], [.alt false ⟨2,0,0⟩]⟩) (.leaf ⟨false, false, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,2,4⟩], [], [.alt false ⟨2,0,0⟩]⟩),
    .leaf ⟨false, false, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,4,0⟩], [], [.alt true ⟨2,0,0⟩]⟩,
    .y (.leaf ⟨false, false, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,2,0⟩], [], [.alt true ⟨2,0,0⟩]⟩) (.leaf ⟨false, false, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨10,2,4⟩], [], [.alt true ⟨2,0,0⟩]⟩),
    .leaf ⟨false, false, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,2,4⟩], [], [.alt true ⟨2,0,0⟩]⟩],
  [
    .leaf ⟨false, true, true, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,4,0⟩], [], [.alt true ⟨6,4,0⟩, .literal (true,false,false), .literal (false,false,true)]⟩,
    .y (.leaf ⟨false, true, true, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,2,0⟩], [], [.alt false ⟨5,2,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨1,2,0⟩]⟩) (.leaf ⟨false, true, true, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨10,2,4⟩], [], [.alt false ⟨9,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨1,2,0⟩]⟩),
    .leaf ⟨false, true, true, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,2,4⟩], [], [.alt false ⟨7,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨1,2,0⟩]⟩,
    .leaf ⟨false, true, true, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,4,0⟩], [], [.alt true ⟨8,4,0⟩, .literal (true,false,false), .literal (false,false,true)]⟩,
    .y (.leaf ⟨false, true, true, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,2,0⟩], [], [.alt true ⟨6,2,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨2,2,0⟩]⟩) (.leaf ⟨false, true, true, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨11,2,4⟩], [], [.alt true ⟨10,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨2,2,0⟩]⟩),
    .leaf ⟨false, true, true, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,2,4⟩], [], [.alt true ⟨8,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨2,2,0⟩]⟩],
  [
    .leaf ⟨false, false, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,4,0⟩], [], [.alt true ⟨2,0,0⟩]⟩,
    .y (.leaf ⟨false, false, false, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨5,2,0⟩], [], [.alt false ⟨2,0,0⟩]⟩) (.leaf ⟨false, false, false, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,2,4⟩], [], [.alt false ⟨2,0,0⟩]⟩),
    .leaf ⟨false, false, false, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,2,4⟩], [], [.alt false ⟨2,0,0⟩]⟩,
    .leaf ⟨false, false, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,4,0⟩], [], [.alt true ⟨2,0,0⟩]⟩,
    .y (.leaf ⟨false, false, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,2,0⟩], [], [.alt true ⟨2,0,0⟩]⟩) (.leaf ⟨false, false, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨10,2,4⟩], [], [.alt true ⟨2,0,0⟩]⟩),
    .leaf ⟨false, false, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,2,4⟩], [], [.alt true ⟨2,0,0⟩]⟩],
  [
    .leaf ⟨false, true, true, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,4,0⟩], [], [.alt true ⟨6,4,0⟩, .literal (true,false,false), .literal (false,false,true)]⟩,
    .y (.leaf ⟨false, true, true, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,2,0⟩], [], [.alt false ⟨5,2,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨1,2,0⟩]⟩) (.leaf ⟨false, true, true, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨10,2,4⟩], [], [.alt false ⟨9,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨1,2,0⟩]⟩),
    .leaf ⟨false, true, true, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,2,4⟩], [], [.alt false ⟨7,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨1,2,0⟩]⟩,
    .leaf ⟨false, true, true, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,4,0⟩], [], [.alt true ⟨8,4,0⟩, .literal (true,false,false), .literal (false,false,true)]⟩,
    .y (.leaf ⟨false, true, true, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,2,0⟩], [], [.alt true ⟨6,2,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨2,2,0⟩]⟩) (.leaf ⟨false, true, true, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨11,2,4⟩], [], [.alt true ⟨10,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨2,2,0⟩]⟩),
    .leaf ⟨false, true, true, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,2,4⟩], [], [.alt true ⟨8,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨2,2,0⟩]⟩],
  [
    .leaf ⟨false, false, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,4,0⟩], [], [.alt true ⟨2,0,0⟩]⟩,
    .y (.leaf ⟨false, false, false, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨5,2,0⟩], [], [.alt false ⟨2,0,0⟩]⟩) (.leaf ⟨false, false, false, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,2,4⟩], [], [.alt false ⟨2,0,0⟩]⟩),
    .leaf ⟨false, false, false, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,2,4⟩], [], [.alt false ⟨2,0,0⟩]⟩,
    .leaf ⟨false, false, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,4,0⟩], [], [.alt true ⟨2,0,0⟩]⟩,
    .y (.leaf ⟨false, false, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,2,0⟩], [], [.alt true ⟨2,0,0⟩]⟩) (.leaf ⟨false, false, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨10,2,4⟩], [], [.alt true ⟨2,0,0⟩]⟩),
    .leaf ⟨false, false, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,2,4⟩], [], [.alt true ⟨2,0,0⟩]⟩],
  [
    .leaf ⟨false, true, true, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,4,0⟩], [], [.alt true ⟨6,4,0⟩, .literal (true,false,false), .literal (false,false,true)]⟩,
    .y (.leaf ⟨false, true, true, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,2,0⟩], [], [.alt false ⟨5,2,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨1,2,0⟩]⟩) (.leaf ⟨false, true, true, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨10,2,4⟩], [], [.alt false ⟨9,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨1,2,0⟩]⟩),
    .leaf ⟨false, true, true, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,2,4⟩], [], [.alt false ⟨7,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨1,2,0⟩]⟩,
    .leaf ⟨false, true, true, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,4,0⟩], [], [.alt true ⟨8,4,0⟩, .literal (true,false,false), .literal (false,false,true)]⟩,
    .y (.leaf ⟨false, true, true, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,2,0⟩], [], [.alt true ⟨6,2,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨2,2,0⟩]⟩) (.leaf ⟨false, true, true, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨11,2,4⟩], [], [.alt true ⟨10,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨2,2,0⟩]⟩),
    .leaf ⟨false, true, true, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,2,4⟩], [], [.alt true ⟨8,2,4⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨2,2,0⟩]⟩]]
private theorem checked56 : trials (block 56 7) deck56 = true := by
  decide +kernel

private def deck63 : List (List Tree) :=
  [
  [
    .leaf ⟨true, false, true, [], [.alt false ⟨1,0,0⟩], [.alt false ⟨1,0,0⟩], []⟩,
    .leaf ⟨true, false, true, [], [.alt true ⟨1,0,0⟩], [.alt true ⟨1,0,0⟩], []⟩],
  [
    .leaf ⟨false, true, true, [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨4,2,0⟩], [], [], [.literal (true,false,false), .literal (false,false,true), .alt false ⟨9,4,0⟩, .literal (true,false,false)]⟩,
    .leaf ⟨false, true, true, [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨5,2,0⟩], [], [], [.literal (true,false,false), .literal (false,false,true), .alt false ⟨11,4,0⟩, .literal (true,false,false)]⟩],
  [
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [], [], [], []⟩],
  [
    .leaf ⟨false, true, true, [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨4,2,0⟩], [], [], [.literal (true,false,false), .literal (false,false,true), .alt false ⟨9,4,0⟩, .literal (true,false,false)]⟩,
    .leaf ⟨false, true, true, [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨5,2,0⟩], [], [], [.literal (true,false,false), .literal (false,false,true), .alt false ⟨11,4,0⟩, .literal (true,false,false)]⟩],
  [
    .leaf ⟨true, false, true, [.alt false ⟨7,4,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨2,0,0⟩, .alt false ⟨2,2,0⟩], [], [], []⟩,
    .leaf ⟨true, false, true, [.alt false ⟨9,4,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨2,0,0⟩, .alt false ⟨3,2,0⟩], [], [], []⟩],
  [
    .leaf ⟨true, false, true, [.alt false ⟨7,4,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨2,0,0⟩, .alt false ⟨2,2,0⟩], [], [], []⟩,
    .leaf ⟨true, false, true, [.alt false ⟨9,4,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨2,0,0⟩, .alt false ⟨3,2,0⟩], [], [], []⟩],
  [
    .leaf ⟨false, false, false, [.alt true ⟨1,0,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt false ⟨1,0,0⟩], [], [], []⟩]]
private theorem checked63 : trials (block 63 7) deck63 = true := by
  decide +kernel

private def deck70 : List (List Tree) :=
  [
  [
    .leaf ⟨false, true, true, [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨4,2,0⟩], [], [], [.literal (true,false,false), .literal (false,false,true), .alt false ⟨9,4,0⟩, .literal (true,false,false)]⟩,
    .leaf ⟨false, true, true, [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨5,2,0⟩], [], [], [.literal (true,false,false), .literal (false,false,true), .alt false ⟨11,4,0⟩, .literal (true,false,false)]⟩],
  [
    .leaf ⟨true, false, true, [.alt false ⟨7,4,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨2,0,0⟩, .alt false ⟨2,2,0⟩], [], [], [.literal (true,false,false), .literal (false,false,true), .alt false ⟨9,4,0⟩]⟩,
    .leaf ⟨true, false, true, [.alt false ⟨9,4,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨2,0,0⟩, .alt false ⟨3,2,0⟩], [], [], [.literal (true,false,false), .literal (false,false,true), .alt false ⟨11,4,0⟩]⟩],
  [
    .leaf ⟨true, false, true, [], [.literal (false,false,true)], [.alt true ⟨1,0,0⟩], []⟩,
    .leaf ⟨true, false, true, [], [.literal (false,false,true)], [.alt true ⟨1,0,0⟩], []⟩],
  [
    .leaf ⟨true, false, true, [], [.alt false ⟨1,0,0⟩], [.alt false ⟨1,0,0⟩], []⟩,
    .leaf ⟨true, false, true, [], [.alt true ⟨1,0,0⟩], [.alt true ⟨1,0,0⟩], []⟩,
    .x (.y (.leaf ⟨true, false, true, [], [.alt false ⟨1,0,0⟩], [.alt false ⟨1,0,0⟩], []⟩) (.leaf ⟨true, false, true, [], [.alt false ⟨1,0,0⟩], [.alt false ⟨1,0,0⟩], []⟩)) (.y (.leaf ⟨true, false, true, [], [.alt false ⟨1,0,0⟩], [.alt false ⟨1,0,0⟩], []⟩) (.leaf ⟨true, false, true, [], [.alt false ⟨1,0,0⟩], [.alt false ⟨1,0,0⟩], []⟩)),
    .x (.leaf ⟨true, false, true, [], [.alt false ⟨1,0,0⟩], [.alt false ⟨1,0,0⟩], []⟩) (.leaf ⟨true, false, true, [], [.alt false ⟨1,0,0⟩], [.alt false ⟨1,0,0⟩], []⟩),
    .leaf ⟨true, false, true, [], [.alt false ⟨1,0,0⟩], [.alt false ⟨1,0,0⟩], []⟩,
    .leaf ⟨true, false, true, [], [.alt true ⟨1,0,0⟩], [.alt true ⟨1,0,0⟩], []⟩,
    .y (.leaf ⟨true, false, true, [], [.alt true ⟨1,0,0⟩], [.alt true ⟨1,0,0⟩], []⟩) (.leaf ⟨true, false, true, [], [.alt true ⟨1,0,0⟩], [.alt true ⟨1,0,0⟩], []⟩),
    .leaf ⟨true, false, true, [], [.alt true ⟨1,0,0⟩], [.alt true ⟨1,0,0⟩], []⟩],
  [
    .x (.leaf ⟨false, false, true, [.alt true ⟨1,0,0⟩], [], [], []⟩) (.leaf ⟨false, false, true, [.alt true ⟨1,0,0⟩], [], [], []⟩),
    .leaf ⟨false, false, true, [.alt true ⟨1,0,0⟩], [], [], []⟩],
  [
    .leaf ⟨false, true, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,4,0⟩], [], []⟩,
    .leaf ⟨false, true, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,4,0⟩], [], []⟩],
  [
    .leaf ⟨false, true, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨5,4,0⟩], [], []⟩,
    .leaf ⟨false, true, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,4,0⟩], [], []⟩]]
private theorem checked70 : trials (block 70 7) deck70 = true := by
  decide +kernel

private def deck77 : List (List Tree) :=
  [
  [
    .leaf ⟨false, true, true, [.alt true ⟨1,0,0⟩], [], [], []⟩,
    .leaf ⟨false, true, true, [.alt true ⟨1,0,0⟩], [], [], []⟩],
  [
    .leaf ⟨false, true, true, [.alt true ⟨1,0,0⟩], [], [], []⟩,
    .leaf ⟨false, true, true, [.alt true ⟨1,0,0⟩], [], [], []⟩],
  [
    .leaf ⟨false, true, true, [.alt true ⟨1,0,0⟩], [], [], []⟩,
    .leaf ⟨false, true, true, [.alt true ⟨1,0,0⟩], [], [], []⟩],
  [
    .leaf ⟨false, false, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,4,0⟩], [], []⟩,
    .leaf ⟨false, false, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,4,0⟩], [], []⟩],
  [
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [], [], [], []⟩],
  [
    .x (.leaf ⟨false, true, true, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,0,0⟩], [], []⟩) (.leaf ⟨false, true, true, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨10,4,0⟩], [], []⟩),
    .leaf ⟨false, true, true, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,4,0⟩], [], []⟩],
  [
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [], [], [], []⟩]]
private theorem checked77 : trials (block 77 7) deck77 = true := by
  decide +kernel

private def deck84 : List (List Tree) :=
  [
  [
    .leaf ⟨false, true, true, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨5,4,0⟩], [], []⟩,
    .leaf ⟨false, true, true, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,4,0⟩], [], []⟩],
  [
    .leaf ⟨false, true, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨4,4,0⟩], [], []⟩,
    .leaf ⟨false, true, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,4,0⟩], [], []⟩],
  [
    .leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩], [], []⟩,
    .leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩], [], []⟩],
  [
    .leaf ⟨false, true, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨4,4,0⟩], [], []⟩,
    .leaf ⟨false, true, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,4,0⟩], [], []⟩],
  [
    .leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩], [], []⟩,
    .leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩], [], []⟩],
  [
    .leaf ⟨false, true, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨4,4,0⟩], [], []⟩,
    .leaf ⟨false, true, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,4,0⟩], [], []⟩],
  [
    .leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩], [], []⟩,
    .leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩], [], []⟩]]
private theorem checked84 : trials (block 84 7) deck84 = true := by
  decide +kernel

private def deck91 : List (List Tree) :=
  [
  [
    .leaf ⟨false, true, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨4,4,0⟩], [], []⟩,
    .leaf ⟨false, true, false, [], [.alt false ⟨1,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,4,0⟩], [], []⟩],
  [
    .leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩], [], []⟩,
    .leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩], [], []⟩],
  [
    .y (.leaf ⟨false, false, true, [.alt false ⟨1,0,0⟩], [], [], []⟩) (.leaf ⟨false, false, true, [.alt false ⟨1,0,0⟩], [], [], []⟩),
    .y (.leaf ⟨false, false, true, [.alt false ⟨1,0,0⟩], [], [], []⟩) (.leaf ⟨false, false, true, [.alt false ⟨1,0,0⟩], [], [], []⟩),
    .y (.leaf ⟨false, false, true, [.alt true ⟨1,0,0⟩], [], [], []⟩) (.leaf ⟨false, false, true, [.alt true ⟨1,0,0⟩], [], [], []⟩),
    .y (.leaf ⟨false, false, true, [.alt true ⟨1,0,0⟩], [], [], []⟩) (.leaf ⟨false, false, true, [.alt true ⟨1,0,0⟩], [], [], []⟩)],
  [
    .y (.leaf ⟨false, true, false, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨5,2,0⟩], [], []⟩) (.leaf ⟨false, true, false, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,2,4⟩], [], []⟩),
    .leaf ⟨false, true, false, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,2,4⟩], [], []⟩,
    .y (.leaf ⟨false, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,2,0⟩], [], []⟩) (.leaf ⟨false, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨10,2,4⟩], [], []⟩),
    .leaf ⟨false, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,2,4⟩], [], []⟩],
  [
    .x (.y (.leaf ⟨false, true, false, [], [.alt true ⟨2,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨4,0,0⟩], [], []⟩) (.leaf ⟨false, true, false, [], [.alt true ⟨2,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,0,4⟩], [], []⟩)) (.y (.leaf ⟨false, true, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,2,0⟩], [], []⟩) (.leaf ⟨false, true, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨10,2,4⟩], [], []⟩)),
    .x (.leaf ⟨false, true, false, [], [.alt true ⟨2,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,0,4⟩], [], []⟩) (.leaf ⟨false, true, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,2,4⟩], [], []⟩),
    .y (.leaf ⟨false, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨5,2,0⟩], [], []⟩) (.leaf ⟨false, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,2,4⟩], [], []⟩),
    .leaf ⟨false, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,2,4⟩], [], []⟩],
  [
    .y (.leaf ⟨false, true, true, [.alt false ⟨1,0,0⟩], [], [], []⟩) (.leaf ⟨false, true, true, [.alt false ⟨1,0,0⟩], [], [], []⟩),
    .leaf ⟨false, true, true, [.alt false ⟨1,0,0⟩], [], [], []⟩,
    .y (.leaf ⟨false, true, true, [.alt true ⟨1,0,0⟩], [], [], []⟩) (.leaf ⟨false, true, true, [.alt true ⟨1,0,0⟩], [], [], []⟩),
    .leaf ⟨false, true, true, [.alt true ⟨1,0,0⟩], [], [], []⟩],
  [
    .x (.y (.leaf ⟨false, false, false, [], [.alt true ⟨2,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨5,0,0⟩], [], []⟩) (.leaf ⟨false, false, false, [], [.alt true ⟨2,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,0,4⟩], [], []⟩)) (.y (.leaf ⟨false, false, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,2,0⟩], [], []⟩) (.leaf ⟨false, false, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨11,2,4⟩], [], []⟩)),
    .x (.leaf ⟨false, false, false, [], [.alt true ⟨2,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,0,4⟩], [], []⟩) (.leaf ⟨false, false, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,2,4⟩], [], []⟩),
    .x (.y (.leaf ⟨false, false, false, [], [.alt false ⟨3,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,0,0⟩], [], []⟩) (.leaf ⟨false, false, false, [], [.alt false ⟨3,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨10,0,4⟩], [], []⟩)) (.y (.leaf ⟨false, false, false, [], [.alt false ⟨5,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,2,0⟩], [], []⟩) (.leaf ⟨false, false, false, [], [.alt false ⟨5,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨12,2,4⟩], [], []⟩)),
    .x (.leaf ⟨false, false, false, [], [.alt false ⟨3,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,0,4⟩], [], []⟩) (.leaf ⟨false, false, false, [], [.alt false ⟨5,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨10,2,4⟩], [], []⟩)]]
private theorem checked91 : trials (block 91 7) deck91 = true := by
  decide +kernel

private def deck98 : List (List Tree) :=
  [
  [
    .y (.leaf ⟨false, true, true, [.alt false ⟨1,0,0⟩], [], [], []⟩) (.leaf ⟨false, true, true, [.alt false ⟨1,0,0⟩], [], [], []⟩),
    .leaf ⟨false, true, true, [.alt false ⟨1,0,0⟩], [], [], []⟩,
    .y (.leaf ⟨false, true, true, [.alt true ⟨1,0,0⟩], [], [], []⟩) (.leaf ⟨false, true, true, [.alt true ⟨1,0,0⟩], [], [], []⟩),
    .leaf ⟨false, true, true, [.alt true ⟨1,0,0⟩], [], [], []⟩],
  [
    .x (.y (.leaf ⟨false, false, false, [], [.alt true ⟨2,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨5,0,0⟩], [], []⟩) (.leaf ⟨false, false, false, [], [.alt true ⟨2,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,0,4⟩], [], []⟩)) (.y (.leaf ⟨false, false, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,2,0⟩], [], []⟩) (.leaf ⟨false, false, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨11,2,4⟩], [], []⟩)),
    .x (.leaf ⟨false, false, false, [], [.alt true ⟨2,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,0,4⟩], [], []⟩) (.leaf ⟨false, false, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,2,4⟩], [], []⟩),
    .x (.y (.leaf ⟨false, false, false, [], [.alt false ⟨3,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,0,0⟩], [], []⟩) (.leaf ⟨false, false, false, [], [.alt false ⟨3,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨10,0,4⟩], [], []⟩)) (.y (.leaf ⟨false, false, false, [], [.alt false ⟨5,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,2,0⟩], [], []⟩) (.leaf ⟨false, false, false, [], [.alt false ⟨5,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨12,2,4⟩], [], []⟩)),
    .x (.leaf ⟨false, false, false, [], [.alt false ⟨3,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,0,4⟩], [], []⟩) (.leaf ⟨false, false, false, [], [.alt false ⟨5,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨10,2,4⟩], [], []⟩)],
  [
    .y (.leaf ⟨false, true, true, [.alt false ⟨1,0,0⟩], [], [], []⟩) (.leaf ⟨false, true, true, [.alt false ⟨1,0,0⟩], [], [], []⟩),
    .leaf ⟨false, true, true, [.alt false ⟨1,0,0⟩], [], [], []⟩,
    .y (.leaf ⟨false, true, true, [.alt true ⟨1,0,0⟩], [], [], []⟩) (.leaf ⟨false, true, true, [.alt true ⟨1,0,0⟩], [], [], []⟩),
    .leaf ⟨false, true, true, [.alt true ⟨1,0,0⟩], [], [], []⟩],
  [
    .x (.y (.leaf ⟨false, false, false, [], [.alt true ⟨2,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨5,0,0⟩], [], []⟩) (.leaf ⟨false, false, false, [], [.alt true ⟨2,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,0,4⟩], [], []⟩)) (.y (.leaf ⟨false, false, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,2,0⟩], [], []⟩) (.leaf ⟨false, false, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨11,2,4⟩], [], []⟩)),
    .x (.leaf ⟨false, false, false, [], [.alt true ⟨2,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,0,4⟩], [], []⟩) (.leaf ⟨false, false, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,2,4⟩], [], []⟩),
    .y (.leaf ⟨false, false, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,2,0⟩], [], []⟩) (.leaf ⟨false, false, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨10,2,4⟩], [], []⟩),
    .leaf ⟨false, false, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,2,4⟩], [], []⟩],
  [
    .y (.leaf ⟨false, false, false, [], [], [], []⟩) (.leaf ⟨false, false, false, [], [], [], []⟩),
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .y (.leaf ⟨false, false, false, [], [], [], []⟩) (.leaf ⟨false, false, false, [], [], [], []⟩),
    .leaf ⟨false, false, false, [], [], [], []⟩],
  [
    .y (.leaf ⟨false, true, true, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨5,2,0⟩], [], []⟩) (.leaf ⟨false, true, true, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,2,4⟩], [], []⟩),
    .y (.leaf ⟨false, true, true, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,2,0⟩], [], []⟩) (.leaf ⟨false, true, true, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨11,2,4⟩], [], []⟩),
    .y (.leaf ⟨false, true, true, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,2,0⟩], [], []⟩) (.leaf ⟨false, true, true, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨10,2,4⟩], [], []⟩),
    .y (.leaf ⟨false, true, true, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,2,0⟩], [], []⟩) (.leaf ⟨false, true, true, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨12,2,4⟩], [], []⟩)],
  [
    .y (.leaf ⟨false, false, false, [], [], [], []⟩) (.leaf ⟨false, false, false, [], [], [], []⟩),
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .y (.leaf ⟨false, false, false, [], [], [], []⟩) (.leaf ⟨false, false, false, [], [], [], []⟩),
    .leaf ⟨false, false, false, [], [], [], []⟩]]
private theorem checked98 : trials (block 98 7) deck98 = true := by
  decide +kernel

private def deck105 : List (List Tree) :=
  [
  [
    .y (.leaf ⟨false, true, true, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨4,2,0⟩], [], []⟩) (.leaf ⟨false, true, true, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,2,4⟩], [], []⟩),
    .leaf ⟨false, true, true, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,2,4⟩], [], []⟩,
    .y (.leaf ⟨false, true, true, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨5,2,0⟩], [], []⟩) (.leaf ⟨false, true, true, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,2,4⟩], [], []⟩),
    .leaf ⟨false, true, true, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,2,4⟩], [], []⟩],
  [
    .x (.y (.leaf ⟨false, true, false, [], [.alt true ⟨2,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨3,0,0⟩], [], []⟩) (.leaf ⟨false, true, false, [], [.alt true ⟨2,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,0,4⟩], [], []⟩)) (.y (.leaf ⟨false, true, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨5,2,0⟩], [], []⟩) (.leaf ⟨false, true, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,2,4⟩], [], []⟩)),
    .x (.leaf ⟨false, true, false, [], [.alt true ⟨2,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨5,0,4⟩], [], []⟩) (.leaf ⟨false, true, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,2,4⟩], [], []⟩),
    .y (.leaf ⟨false, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨4,2,0⟩], [], []⟩) (.leaf ⟨false, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,2,4⟩], [], []⟩),
    .leaf ⟨false, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,2,4⟩], [], []⟩],
  [
    .y (.leaf ⟨false, false, true, [], [.alt true ⟨1,0,0⟩], [], []⟩) (.leaf ⟨false, false, true, [], [.alt true ⟨1,0,0⟩], [], []⟩),
    .leaf ⟨false, false, true, [], [.alt true ⟨1,0,0⟩], [], []⟩,
    .y (.leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩], [], []⟩) (.leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩], [], []⟩),
    .leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩], [], []⟩],
  [
    .x (.y (.leaf ⟨false, true, false, [], [.alt true ⟨2,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨3,0,0⟩], [], []⟩) (.leaf ⟨false, true, false, [], [.alt true ⟨2,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,0,4⟩], [], []⟩)) (.y (.leaf ⟨false, true, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨5,2,0⟩], [], []⟩) (.leaf ⟨false, true, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨9,2,4⟩], [], []⟩)),
    .x (.leaf ⟨false, true, false, [], [.alt true ⟨2,0,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨5,0,4⟩], [], []⟩) (.leaf ⟨false, true, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,2,4⟩], [], []⟩),
    .y (.leaf ⟨false, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨4,2,0⟩], [], []⟩) (.leaf ⟨false, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,2,4⟩], [], []⟩),
    .leaf ⟨false, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,2,4⟩], [], []⟩],
  [
    .y (.leaf ⟨false, false, true, [], [.alt true ⟨1,0,0⟩], [], []⟩) (.leaf ⟨false, false, true, [], [.alt true ⟨1,0,0⟩], [], []⟩),
    .leaf ⟨false, false, true, [], [.alt true ⟨1,0,0⟩], [], []⟩,
    .y (.leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩], [], []⟩) (.leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩], [], []⟩),
    .leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩], [], []⟩],
  [
    .y (.leaf ⟨false, true, false, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨3,2,0⟩], [], []⟩) (.leaf ⟨false, true, false, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,2,4⟩], [], []⟩),
    .leaf ⟨false, true, false, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨5,2,4⟩], [], []⟩,
    .y (.leaf ⟨false, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨4,2,0⟩], [], []⟩) (.leaf ⟨false, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,2,4⟩], [], []⟩),
    .leaf ⟨false, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,2,4⟩], [], []⟩],
  [
    .y (.leaf ⟨false, false, true, [], [.alt true ⟨1,0,0⟩], [], []⟩) (.leaf ⟨false, false, true, [], [.alt true ⟨1,0,0⟩], [], []⟩),
    .leaf ⟨false, false, true, [], [.alt true ⟨1,0,0⟩], [], []⟩,
    .y (.leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩], [], []⟩) (.leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩], [], []⟩),
    .leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩], [], []⟩]]
private theorem checked105 : trials (block 105 7) deck105 = true := by
  decide +kernel

private def deck112 : List (List Tree) :=
  [
  [
    .y (.leaf ⟨false, true, false, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨3,2,0⟩], [], []⟩) (.leaf ⟨false, true, false, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,2,4⟩], [], []⟩),
    .leaf ⟨false, true, false, [], [.alt true ⟨2,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨5,2,4⟩], [], []⟩,
    .y (.leaf ⟨false, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨4,2,0⟩], [], []⟩) (.leaf ⟨false, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨8,2,4⟩], [], []⟩),
    .leaf ⟨false, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,2,4⟩], [], []⟩],
  [
    .y (.leaf ⟨false, false, true, [], [.alt true ⟨1,0,0⟩], [], []⟩) (.leaf ⟨false, false, true, [], [.alt true ⟨1,0,0⟩], [], []⟩),
    .leaf ⟨false, false, true, [], [.alt true ⟨1,0,0⟩], [], []⟩,
    .y (.leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩], [], []⟩) (.leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩], [], []⟩),
    .leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩], [], []⟩],
  [
    .leaf ⟨false, false, true, [.alt true ⟨1,0,0⟩], [], [], []⟩,
    .leaf ⟨false, false, true, [.alt false ⟨1,0,0⟩], [], [], []⟩],
  [
    .leaf ⟨false, true, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨4,2,0⟩], [], []⟩,
    .leaf ⟨false, true, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨5,2,0⟩], [], []⟩],
  [
    .leaf ⟨false, false, true, [], [.alt false ⟨3,2,0⟩], [], []⟩,
    .leaf ⟨false, false, true, [], [.alt true ⟨4,2,0⟩], [], []⟩],
  [
    .leaf ⟨false, false, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,2,0⟩, .alt false ⟨2,2,0⟩], [], []⟩,
    .leaf ⟨false, false, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,2,0⟩, .alt true ⟨3,2,0⟩], [], []⟩],
  [
    .leaf ⟨false, true, true, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true)], [], []⟩,
    .leaf ⟨false, true, true, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true)], [], []⟩]]
private theorem checked112 : trials (block 112 7) deck112 = true := by
  decide +kernel

private def deck119 : List (List Tree) :=
  [
  [
    .leaf ⟨false, false, true, [], [], [], []⟩,
    .leaf ⟨false, false, true, [], [], [], []⟩],
  [
    .leaf ⟨false, false, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,2,0⟩, .alt false ⟨2,2,0⟩], [], []⟩,
    .leaf ⟨false, false, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,2,0⟩, .alt true ⟨3,2,0⟩], [], []⟩],
  [
    .leaf ⟨false, true, true, [.alt false ⟨4,2,0⟩], [], [], []⟩,
    .leaf ⟨false, true, true, [.alt false ⟨5,2,0⟩], [], [], []⟩],
  [
    .leaf ⟨false, false, false, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨6,2,0⟩, .alt false ⟨2,2,0⟩], [], []⟩,
    .leaf ⟨false, false, false, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨7,2,0⟩, .alt true ⟨3,2,0⟩], [], []⟩],
  [
    .leaf ⟨false, true, true, [.alt true ⟨3,2,0⟩], [], [], []⟩,
    .leaf ⟨false, true, true, [.alt true ⟨4,2,0⟩], [], [], []⟩],
  [
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [], [], [], []⟩],
  [
    .leaf ⟨false, true, true, [], [.alt false ⟨3,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨4,2,0⟩], [], []⟩,
    .leaf ⟨false, true, true, [], [.alt true ⟨4,2,0⟩, .literal (false,false,true), .literal (true,false,false), .alt false ⟨5,2,0⟩], [], []⟩]]
private theorem checked119 : trials (block 119 7) deck119 = true := by
  decide +kernel

private def deck126 : List (List Tree) :=
  [
  [
    .leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩], [], []⟩,
    .leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩], [], []⟩],
  [
    .leaf ⟨false, true, true, [], [.alt false ⟨1,0,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨7,4,0⟩], [], []⟩,
    .leaf ⟨false, true, true, [], [.alt false ⟨1,0,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨9,4,0⟩], [], []⟩],
  [
    .leaf ⟨false, true, false, [], [], [], []⟩,
    .leaf ⟨false, true, false, [], [], [], []⟩],
  [
    .leaf ⟨false, true, false, [], [], [], []⟩,
    .leaf ⟨false, true, false, [], [], [], []⟩],
  [
    .leaf ⟨false, true, false, [], [], [], []⟩,
    .leaf ⟨false, true, false, [], [], [], []⟩],
  [
    .leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨8,4,0⟩], [], []⟩,
    .leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨10,4,0⟩], [], []⟩],
  [
    .leaf ⟨false, true, false, [], [.alt false ⟨1,0,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨7,4,0⟩], [], []⟩,
    .leaf ⟨false, true, false, [], [.alt false ⟨1,0,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨9,4,0⟩], [], []⟩]]
private theorem checked126 : trials (block 126 7) deck126 = true := by
  decide +kernel

private def deck133 : List (List Tree) :=
  [
  [
    .leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩], [], []⟩,
    .leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩], [], []⟩],
  [
    .leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩], [], []⟩,
    .leaf ⟨false, false, true, [], [.alt false ⟨1,0,0⟩], [], []⟩],
  [
    .leaf ⟨false, false, false, [], [.alt false ⟨1,0,0⟩, .literal (true,false,false)], [], []⟩,
    .leaf ⟨false, false, false, [], [.alt false ⟨1,0,0⟩, .literal (true,false,false)], [], []⟩],
  [
    .leaf ⟨false, false, false, [], [.alt false ⟨1,0,0⟩, .literal (true,false,false)], [], []⟩,
    .leaf ⟨false, false, false, [], [.alt false ⟨1,0,0⟩, .literal (true,false,false)], [], []⟩],
  [
    .leaf ⟨false, true, true, [], [.alt false ⟨1,0,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨5,4,0⟩], [], []⟩,
    .leaf ⟨false, true, true, [], [.alt false ⟨1,0,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨7,4,0⟩], [], []⟩],
  [
    .leaf ⟨false, false, false, [], [.alt false ⟨1,0,0⟩, .literal (true,false,false)], [], []⟩,
    .leaf ⟨false, false, false, [], [.alt false ⟨1,0,0⟩, .literal (true,false,false)], [], []⟩],
  [
    .leaf ⟨false, true, true, [], [.alt false ⟨1,0,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨5,4,0⟩], [], []⟩,
    .leaf ⟨false, true, true, [], [.alt false ⟨1,0,0⟩, .literal (true,false,false), .literal (false,false,true), .alt false ⟨7,4,0⟩], [], []⟩]]
private theorem checked133 : trials (block 133 7) deck133 = true := by
  decide +kernel

private def deck140 : List (List Tree) :=
  [
  [
    .leaf ⟨false, false, false, [], [.alt false ⟨1,0,0⟩, .literal (true,false,false)], [], []⟩,
    .leaf ⟨false, false, false, [], [.alt false ⟨1,0,0⟩, .literal (true,false,false)], [], []⟩],
  [
    .leaf ⟨false, true, false, [.alt true ⟨2,0,0⟩], [], [], []⟩,
    .leaf ⟨false, true, false, [.alt true ⟨2,0,0⟩], [], [], []⟩],
  [
    .leaf ⟨false, true, false, [.alt false ⟨1,0,0⟩], [], [], []⟩,
    .leaf ⟨false, true, false, [.alt false ⟨1,0,0⟩], [], [], []⟩],
  [
    .leaf ⟨false, false, true, [], [], [], []⟩,
    .leaf ⟨false, false, true, [], [], [], []⟩],
  [
    .leaf ⟨false, true, false, [.alt false ⟨2,0,0⟩], [], [], []⟩,
    .leaf ⟨false, true, false, [.alt false ⟨2,0,0⟩], [], [], []⟩],
  [
    .leaf ⟨false, true, false, [.alt true ⟨1,0,0⟩], [], [], []⟩,
    .leaf ⟨false, true, false, [.alt true ⟨1,0,0⟩], [], [], []⟩],
  [
    .leaf ⟨false, false, true, [], [], [], []⟩,
    .leaf ⟨false, false, true, [], [], [], []⟩]]
private theorem checked140 : trials (block 140 7) deck140 = true := by
  decide +kernel

private def deck147 : List (List Tree) :=
  [
  [
    .leaf ⟨false, false, false, [.alt true ⟨2,2,0⟩, .literal (true,false,false)], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt false ⟨3,2,0⟩, .literal (true,false,false)], [], [], []⟩],
  [
    .leaf ⟨false, true, false, [.alt true ⟨6,4,0⟩, .literal (true,false,false)], [], [], []⟩,
    .leaf ⟨false, true, false, [.alt true ⟨8,4,0⟩, .literal (true,false,false)], [], [], []⟩],
  [
    .leaf ⟨false, false, true, [], [.literal (false,false,true), .alt false ⟨9,4,0⟩], [], []⟩,
    .leaf ⟨false, false, true, [], [.literal (false,false,true), .alt false ⟨11,4,0⟩], [], []⟩],
  [
    .leaf ⟨false, true, false, [.alt false ⟨5,4,0⟩, .literal (true,false,false)], [], [], []⟩,
    .leaf ⟨false, true, false, [.alt false ⟨7,4,0⟩, .literal (true,false,false)], [], [], []⟩],
  [
    .leaf ⟨false, false, true, [], [.literal (false,false,true), .alt false ⟨9,4,0⟩], [], []⟩,
    .leaf ⟨false, false, true, [], [.literal (false,false,true), .alt false ⟨11,4,0⟩], [], []⟩],
  [
    .leaf ⟨false, false, true, [], [.literal (false,false,true), .alt false ⟨8,4,0⟩], [], []⟩,
    .leaf ⟨false, false, true, [], [.literal (false,false,true), .alt false ⟨10,4,0⟩], [], []⟩],
  [
    .leaf ⟨false, true, false, [.alt true ⟨6,4,0⟩, .literal (true,false,false)], [], [], []⟩,
    .leaf ⟨false, true, false, [.alt true ⟨8,4,0⟩, .literal (true,false,false)], [], [], []⟩]]
private theorem checked147 : trials (block 147 7) deck147 = true := by
  decide +kernel

private def deck154 : List (List Tree) :=
  [
  [
    .leaf ⟨false, true, true, [.literal (false,false,true), .literal (true,false,false), .alt false ⟨9,4,0⟩], [], [], []⟩,
    .leaf ⟨false, true, true, [.literal (false,false,true), .literal (true,false,false), .alt false ⟨11,4,0⟩], [], [], []⟩],
  [
    .leaf ⟨false, true, true, [.literal (false,false,true), .literal (true,false,false), .alt false ⟨9,4,0⟩], [], [], []⟩,
    .leaf ⟨false, true, true, [.literal (false,false,true), .literal (true,false,false), .alt false ⟨11,4,0⟩], [], [], []⟩],
  [
    .leaf ⟨false, true, true, [.literal (false,false,true), .literal (true,false,false), .alt false ⟨9,4,0⟩], [], [], []⟩,
    .leaf ⟨false, true, true, [.literal (false,false,true), .literal (true,false,false), .alt false ⟨11,4,0⟩], [], [], []⟩],
  [
    .leaf ⟨false, false, false, [], [.literal (false,false,true)], [], []⟩,
    .leaf ⟨false, false, false, [], [.literal (false,false,true)], [], []⟩],
  [
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [], [], [], []⟩],
  [
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [], [], [], []⟩],
  [
    .x (.leaf ⟨false, false, false, [], [], [], []⟩) (.leaf ⟨false, false, false, [], [], [], []⟩),
    .leaf ⟨false, false, false, [], [], [], []⟩]]
private theorem checked154 : trials (block 154 7) deck154 = true := by
  decide +kernel

private def deck161 : List (List Tree) :=
  [
  [
    .x (.leaf ⟨false, false, false, [], [], [], []⟩) (.leaf ⟨false, false, false, [], [], [], []⟩),
    .leaf ⟨false, false, false, [], [], [], []⟩],
  [
    .x (.leaf ⟨false, false, false, [], [.alt false ⟨3,0,0⟩], [], []⟩) (.leaf ⟨false, false, false, [], [.alt false ⟨5,2,0⟩], [], []⟩),
    .leaf ⟨false, false, false, [], [.alt true ⟨4,2,0⟩], [], []⟩],
  [
    .x (.leaf ⟨false, true, true, [.alt true ⟨1,0,0⟩], [], [], []⟩) (.leaf ⟨false, true, true, [.alt true ⟨1,0,0⟩], [], [], []⟩),
    .leaf ⟨false, true, true, [.alt false ⟨1,0,0⟩], [], [], []⟩],
  [
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [], [], [], []⟩],
  [
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [], [], [], []⟩],
  [
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [], [], [], []⟩],
  [
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [], [], [], []⟩]]
private theorem checked161 : trials (block 161 7) deck161 = true := by
  decide +kernel

private def deck168 : List (List Tree) :=
  [
  [
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [], [], [], []⟩],
  [
    .leaf ⟨false, true, false, [], [], [], []⟩,
    .leaf ⟨false, true, false, [], [], [], []⟩],
  [
    .leaf ⟨false, true, false, [], [], [], []⟩,
    .leaf ⟨false, true, false, [], [], [], []⟩],
  [
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt false ⟨1,0,0⟩], [], [], []⟩,
    .x (.leaf ⟨false, false, false, [.alt true ⟨2,0,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt true ⟨2,0,0⟩], [], [], []⟩),
    .y (.leaf ⟨false, false, false, [.alt false ⟨3,2,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt false ⟨3,2,0⟩], [], [], []⟩),
    .y (.leaf ⟨false, false, false, [.alt false ⟨3,2,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt false ⟨3,2,0⟩], [], [], []⟩),
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt false ⟨1,0,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt true ⟨2,0,0⟩], [], [], []⟩,
    .y (.leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩),
    .y (.leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩)],
  [
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt false ⟨1,0,0⟩], [], [], []⟩,
    .x (.leaf ⟨false, false, false, [.alt true ⟨2,0,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt true ⟨2,0,0⟩], [], [], []⟩),
    .y (.leaf ⟨false, false, false, [.alt false ⟨3,2,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt false ⟨3,2,0⟩], [], [], []⟩),
    .y (.leaf ⟨false, false, false, [.alt false ⟨3,2,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt false ⟨3,2,0⟩], [], [], []⟩),
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt false ⟨1,0,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt true ⟨2,0,0⟩], [], [], []⟩,
    .y (.leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩),
    .y (.leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩)],
  [
    .leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt false ⟨5,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt true ⟨6,2,0⟩], [], [], []⟩,
    .y (.leaf ⟨false, false, false, [.alt false ⟨7,4,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt false ⟨9,4,2⟩], [], [], []⟩),
    .leaf ⟨false, false, false, [.alt true ⟨8,4,2⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt false ⟨5,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt true ⟨6,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt false ⟨7,2,0⟩], [], [], []⟩,
    .y (.leaf ⟨false, false, false, [.alt false ⟨9,4,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt false ⟨11,4,2⟩], [], [], []⟩),
    .leaf ⟨false, false, false, [.alt true ⟨10,4,2⟩], [], [], []⟩],
  [
    .leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt false ⟨5,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt true ⟨6,2,0⟩], [], [], []⟩,
    .y (.leaf ⟨false, false, false, [.alt false ⟨7,4,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt false ⟨9,4,2⟩], [], [], []⟩),
    .leaf ⟨false, false, false, [.alt true ⟨8,4,2⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt false ⟨5,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt true ⟨6,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt false ⟨7,2,0⟩], [], [], []⟩,
    .y (.leaf ⟨false, false, false, [.alt false ⟨9,4,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt false ⟨11,4,2⟩], [], [], []⟩),
    .leaf ⟨false, false, false, [.alt true ⟨10,4,2⟩], [], [], []⟩]]
private theorem checked168 : trials (block 168 7) deck168 = true := by
  decide +kernel

private def deck175 : List (List Tree) :=
  [
  [
    .leaf ⟨false, true, false, [.alt false ⟨1,0,0⟩], [], [], []⟩,
    .leaf ⟨false, true, false, [.alt true ⟨2,0,0⟩], [], [], []⟩,
    .leaf ⟨false, true, false, [.alt false ⟨3,2,0⟩], [], [], []⟩,
    .leaf ⟨false, true, false, [.alt false ⟨3,2,0⟩], [], [], []⟩,
    .leaf ⟨false, true, false, [.alt false ⟨1,0,0⟩], [], [], []⟩,
    .leaf ⟨false, true, false, [.alt true ⟨2,0,0⟩], [], [], []⟩,
    .leaf ⟨false, true, false, [.alt true ⟨4,2,0⟩], [], [], []⟩,
    .leaf ⟨false, true, false, [.alt true ⟨4,2,0⟩], [], [], []⟩],
  [
    .leaf ⟨false, true, false, [.alt false ⟨1,0,0⟩], [], [], []⟩,
    .leaf ⟨false, true, false, [.alt true ⟨2,0,0⟩], [], [], []⟩,
    .y (.leaf ⟨false, true, false, [.alt false ⟨3,2,0⟩], [], [], []⟩) (.leaf ⟨false, true, false, [.alt false ⟨3,2,0⟩], [], [], []⟩),
    .leaf ⟨false, true, false, [.alt false ⟨3,2,0⟩], [], [], []⟩,
    .leaf ⟨false, true, false, [.alt false ⟨1,0,0⟩], [], [], []⟩,
    .leaf ⟨false, true, false, [.alt true ⟨2,0,0⟩], [], [], []⟩,
    .y (.leaf ⟨false, true, false, [.alt true ⟨4,2,0⟩], [], [], []⟩) (.leaf ⟨false, true, false, [.alt true ⟨4,2,0⟩], [], [], []⟩),
    .leaf ⟨false, true, false, [.alt true ⟨4,2,0⟩], [], [], []⟩],
  [
    .leaf ⟨false, true, false, [.alt false ⟨5,2,0⟩], [], [], []⟩,
    .y (.leaf ⟨false, true, false, [.alt true ⟨6,4,0⟩], [], [], []⟩) (.leaf ⟨false, true, false, [.alt true ⟨8,4,2⟩], [], [], []⟩),
    .leaf ⟨false, true, false, [.alt false ⟨7,4,2⟩], [], [], []⟩,
    .leaf ⟨false, true, false, [.alt true ⟨6,2,0⟩], [], [], []⟩,
    .y (.leaf ⟨false, true, false, [.alt true ⟨8,4,0⟩], [], [], []⟩) (.leaf ⟨false, true, false, [.alt true ⟨10,4,2⟩], [], [], []⟩),
    .leaf ⟨false, true, false, [.alt false ⟨9,4,2⟩], [], [], []⟩],
  [
    .leaf ⟨false, false, false, [.alt false ⟨1,0,0⟩], [], [], []⟩,
    .x (.leaf ⟨false, false, false, [.alt true ⟨2,0,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt true ⟨2,0,0⟩], [], [], []⟩),
    .y (.leaf ⟨false, false, false, [.alt false ⟨3,2,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt false ⟨3,2,0⟩], [], [], []⟩),
    .y (.leaf ⟨false, false, false, [.alt false ⟨3,2,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt false ⟨3,2,0⟩], [], [], []⟩),
    .leaf ⟨false, false, false, [.alt false ⟨1,0,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt true ⟨2,0,0⟩], [], [], []⟩,
    .y (.leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩),
    .y (.leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩)],
  [
    .leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt false ⟨5,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt true ⟨6,2,0⟩], [], [], []⟩,
    .x (.leaf ⟨false, false, false, [.alt false ⟨7,0,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt false ⟨9,2,0⟩], [], [], []⟩),
    .y (.leaf ⟨false, false, false, [.literal (true,false,false), .alt false ⟨7,4,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt true ⟨10,4,2⟩], [], [], []⟩),
    .y (.leaf ⟨false, false, false, [.alt false ⟨9,4,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt false ⟨11,4,2⟩], [], [], []⟩),
    .leaf ⟨false, false, false, [.alt false ⟨5,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt true ⟨6,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt false ⟨7,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt true ⟨8,2,0⟩], [], [], []⟩,
    .y (.leaf ⟨false, false, false, [.literal (true,false,false), .alt false ⟨9,4,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt true ⟨12,4,2⟩], [], [], []⟩),
    .y (.leaf ⟨false, false, false, [.alt false ⟨11,4,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt false ⟨13,4,2⟩], [], [], []⟩)],
  [
    .leaf ⟨false, true, false, [.alt true ⟨4,2,0⟩], [], [], []⟩,
    .leaf ⟨false, true, false, [.alt false ⟨5,2,0⟩], [], [], []⟩,
    .y (.leaf ⟨false, true, false, [.literal (true,false,false), .alt false ⟨5,4,0⟩], [], [], []⟩) (.leaf ⟨false, true, false, [.alt true ⟨8,4,2⟩], [], [], []⟩),
    .leaf ⟨false, true, false, [.alt false ⟨7,4,2⟩], [], [], []⟩,
    .leaf ⟨false, true, false, [.alt false ⟨5,2,0⟩], [], [], []⟩,
    .leaf ⟨false, true, false, [.alt true ⟨6,2,0⟩], [], [], []⟩,
    .y (.leaf ⟨false, true, false, [.literal (true,false,false), .alt false ⟨7,4,0⟩], [], [], []⟩) (.leaf ⟨false, true, false, [.alt true ⟨10,4,2⟩], [], [], []⟩),
    .leaf ⟨false, true, false, [.alt false ⟨9,4,2⟩], [], [], []⟩],
  [
    .x (.leaf ⟨false, false, false, [.alt false ⟨1,0,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt false ⟨3,2,0⟩], [], [], []⟩),
    .x (.leaf ⟨false, false, false, [.alt false ⟨1,0,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt false ⟨3,2,0⟩], [], [], []⟩),
    .leaf ⟨false, false, false, [.alt true ⟨2,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt true ⟨2,2,0⟩], [], [], []⟩]]
private theorem checked175 : trials (block 175 7) deck175 = true := by
  decide +kernel

private def deck182 : List (List Tree) :=
  [
  [
    .x (.leaf ⟨false, false, false, [.alt false ⟨1,0,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt false ⟨3,2,0⟩], [], [], []⟩),
    .x (.leaf ⟨false, false, false, [.alt false ⟨1,0,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt false ⟨3,2,0⟩], [], [], []⟩),
    .x (.leaf ⟨false, false, false, [.alt true ⟨2,0,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩),
    .x (.leaf ⟨false, false, false, [.alt true ⟨2,0,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩)],
  [
    .leaf ⟨false, false, false, [.alt true ⟨2,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt false ⟨3,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt false ⟨5,2,0⟩], [], [], []⟩,
    .y (.leaf ⟨false, false, false, [.literal (true,false,false), .alt false ⟨5,4,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt true ⟨8,4,2⟩], [], [], []⟩),
    .leaf ⟨false, false, false, [.alt false ⟨7,4,2⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt false ⟨3,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt false ⟨5,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt true ⟨6,2,0⟩], [], [], []⟩,
    .y (.leaf ⟨false, false, false, [.literal (true,false,false), .alt false ⟨7,4,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt true ⟨10,4,2⟩], [], [], []⟩),
    .leaf ⟨false, false, false, [.alt false ⟨9,4,2⟩], [], [], []⟩],
  [
    .x (.leaf ⟨false, false, false, [.alt true ⟨2,0,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩),
    .leaf ⟨false, false, false, [.alt false ⟨3,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt false ⟨5,2,0⟩], [], [], []⟩,
    .y (.leaf ⟨false, false, false, [.literal (true,false,false), .alt false ⟨5,4,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt true ⟨8,4,2⟩], [], [], []⟩),
    .leaf ⟨false, false, false, [.alt false ⟨7,4,2⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt false ⟨3,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt false ⟨5,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt true ⟨6,2,0⟩], [], [], []⟩,
    .y (.leaf ⟨false, false, false, [.literal (true,false,false), .alt false ⟨7,4,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt true ⟨10,4,2⟩], [], [], []⟩),
    .leaf ⟨false, false, false, [.alt false ⟨9,4,2⟩], [], [], []⟩],
  [
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .x (.leaf ⟨false, false, false, [.alt false ⟨1,0,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt false ⟨3,2,0⟩], [], [], []⟩),
    .x (.leaf ⟨false, false, false, [.alt false ⟨1,0,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt false ⟨3,2,0⟩], [], [], []⟩),
    .leaf ⟨false, false, false, [], [], [], []⟩,
    .x (.leaf ⟨false, false, false, [.alt true ⟨2,0,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩),
    .x (.leaf ⟨false, false, false, [.alt true ⟨2,0,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩)],
  [
    .x (.leaf ⟨false, false, false, [.alt true ⟨2,0,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩),
    .leaf ⟨false, false, false, [.alt false ⟨3,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt false ⟨5,2,0⟩], [], [], []⟩,
    .x (.leaf ⟨false, false, false, [.literal (true,false,false), .alt false ⟨5,0,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt true ⟨8,2,0⟩], [], [], []⟩),
    .y (.leaf ⟨false, false, false, [.literal (false,false,true), .literal (true,false,false), .alt false ⟨5,4,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt false ⟨9,4,2⟩], [], [], []⟩),
    .y (.leaf ⟨false, false, false, [.literal (true,false,false), .alt false ⟨7,4,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt true ⟨10,4,2⟩], [], [], []⟩),
    .leaf ⟨false, false, false, [.alt false ⟨3,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt true ⟨4,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt false ⟨5,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt true ⟨6,2,0⟩], [], [], []⟩,
    .leaf ⟨false, false, false, [.alt false ⟨7,2,0⟩], [], [], []⟩,
    .y (.leaf ⟨false, false, false, [.literal (false,false,true), .literal (true,false,false), .alt false ⟨7,4,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt false ⟨11,4,2⟩], [], [], []⟩),
    .y (.leaf ⟨false, false, false, [.literal (true,false,false), .alt false ⟨9,4,0⟩], [], [], []⟩) (.leaf ⟨false, false, false, [.alt true ⟨12,4,2⟩], [], [], []⟩)]]
private theorem checked182 : trials (block 182 5) deck182 = true := by
  decide +kernel


theorem jobs_proved {h : ℕ} {D : Wedge → ZMod (gir h)} (hh : 5 ≤ h)
    (H : Inv D) : Proven jobs h D := by
  refine chain hh H checked0 ?_
  refine chain hh H checked7 ?_
  refine chain hh H checked14 ?_
  refine chain hh H checked21 ?_
  refine chain hh H checked28 ?_
  refine chain hh H checked35 ?_
  refine chain hh H checked42 ?_
  refine chain hh H checked49 ?_
  refine chain hh H checked56 ?_
  refine chain hh H checked63 ?_
  refine chain hh H checked70 ?_
  refine chain hh H checked77 ?_
  refine chain hh H checked84 ?_
  refine chain hh H checked91 ?_
  refine chain hh H checked98 ?_
  refine chain hh H checked105 ?_
  refine chain hh H checked112 ?_
  refine chain hh H checked119 ?_
  refine chain hh H checked126 ?_
  refine chain hh H checked133 ?_
  refine chain hh H checked140 ?_
  refine chain hh H checked147 ?_
  refine chain hh H checked154 ?_
  refine chain hh H checked161 ?_
  refine chain hh H checked168 ?_
  refine chain hh H checked175 ?_
  refine chain hh H checked182 ?_

  show Proven [] h D
  intro z hz
  contradiction

#print axioms jobs_proved

end Shortest.Tel.Master.Ribbon



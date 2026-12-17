import RForms

/-! ## The symbolic tiles specialize to the original twenty families
with the same splitting convention. -/

namespace Shortest.Tel.Master.Ribbon
open Aff

def whole (a : Aff) (r : ℕ) : Shape Seg :=
  let g := a+a+1
  let F := fun l r => [Seg.asc l r]
  let B := fun r l => [Seg.desc r l]
  let u := fun i => [Seg.spot i [0]]
  let d := fun i => [Seg.spot i [0,2]]
  let P := F 0 (g-1)
  let J := u (-2)
  let H := B (g-2) 5
  let t := fun A i C => Shape.two P A (B i (i-g+1)) C
  let s := fun A => Shape.one P A
  match r with
  | 0 => t (F 0 (a-2) ++ u (a-1) ++ F (a+2) (g-2)) (-1)
      (B (g-1) (a+1) ++ u (a-2) ++ B (a-3) (-1))
  | 1 => t (F 0 (a-3) ++ u (a-2) ++ F (a+1) (g-2)) (-3)
      (B (g-1) (a+2) ++ u (a-1) ++ B (a-2) (-1))
  | 2 => t (u 0 ++ F 3 a) (a+1) (F (a+1) (g-1) ++ u 0 ++ F 3 (g-1))
  | 3 => t (u 0 ++ F 3 (g-2)) (-3) (B (g-1) (a+2) ++ u (a-1) ++ B (a-2) (-1))
  | 4 => t J (-3) (B (g-3) (-1) ++ u (-4) ++ B (g-5) 1)
  | 5 => t (u 0 ++ F 3 (a+1)) (a+2) (F (a+2) g ++ u 1 ++ F 4 (g-1))
  | 6 => t (u 0 ++ F 3 a) (a+1) (F (a+1) (g-2) ++ u (-1) ++ F 2 (g-1))
  | 7 => t J (-3) (B (g-3) (a+2-g) ++ u (a-1) ++ B (a-2) 1)
  | 8 => s (d 0 ++ F 5 (g+g-1))
  | 9 => t J (-3) (B (g-3) 0 ++ u 1 ++ F 4 (g-1))
  | 10 => t J (-3) (B (g-3) 4 ++ u 1 ++ F 0 (g-1))
  | 11 => t J (-3) (B (g-3) 1 ++ u 0 ++ F 3 (g-1))
  | 12 => t J (-3) (B (g-3) 3 ++ u 0 ++ F 1 (g-1))
  | 13 => s (H ++ d 0 ++ F (-1) (g-1))
  | 14 => s (H ++ u 2 ++ u (-1) ++ F 0 (g-1))
  | 15 => s (B (g-2) 4 ++ d (-1) ++ F 0 (g-1))
  | 16 => s (u 0 ++ u 3 ++ F 6 (g+g-1))
  | 17 => s ([.spot 0 [2],.spot 5 [g-5]] ++ F 6 (g+g-1))
  | 18 => s (J ++ F 1 (g-2) ++ B (g-3) (a+1) ++ u (a-2) ++ B (a-3) (-1))
  | _ => s (J ++ F 1 (g-2) ++ u (-5) ++ B (g-6) (-1))

def splitShape (flag : Option Bool) (tag : Tag) : Shape Seg → Shape Seg
  | .one x a => .one x a
  | .two x a y b =>
    match tag with
    | .U => .two x a y b
    | .L => if flag = some true then .two x (x++a) y b else .two x a y (y++b)
    | .C => if flag = some true then .one y (b++a) else .one x (a++b)

def template (a : Aff) (r : ℕ) (flag : Option Bool) (tag : Tag) : Shape Seg :=
  splitShape flag tag (whole a r)

private theorem split_spec (p : Point) (h j : ℕ) (flag : Option Bool) (tag : Tag) (S : Shape Seg) :
    outline p h j (splitShape flag tag S) = refineTile flag (outline p h j S) tag := by
  by_cases he : flag = some true <;> cases S <;> cases tag <;>
    simp [splitShape,outline,asTile,refineTile,he,ground,proj]

private theorem whole_spec {p : Point} {h : ℕ} {a : Aff} (ha : Aff.eval p a = h)
    (r j : ℕ) : outline p h j (whole a r) = raw h r j := by
  have hg : Aff.eval p (a+a+1) = (gir h:ℤ) := by
    rw [val_add,val_add,val_one,ha]; unfold gir; omega
  have hd : (gir h:ℤ)+(gir h:ℤ) = 2*(gir h:ℤ) := by omega
  have e2 : eval p 2 = 2 := val_K (n:=2)
  have e3 : eval p 3 = 3 := val_K (n:=3)
  have e4 : eval p 4 = 4 := val_K (n:=4)
  have e5 : eval p 5 = 5 := val_K (n:=5)
  have e6 : eval p 6 = 6 := val_K (n:=6)
  rcases r with _|(_|(_|(_|(_|(_|(_|(_|(_|(_|(_|(_|(_|(_|(_|(_|(_|(_|(_|(r)))))))))))))))))))
  all_goals simp [whole,raw,terms,single,outline,asTile,ground,Seg.word,hg,ha,hd,e2,e3,e4,e5,e6,List.append_assoc]

theorem template_spec {p : Point} {h : ℕ} {a : Aff} (ha : Aff.eval p a = h)
    (r j : ℕ) (flag : Option Bool) (tag : Tag) :
    outline p h j (template a r flag tag) = refineTile flag (raw h r j) tag := by
  rw [template,split_spec,whole_spec ha]

#print axioms template_spec
end Shortest.Tel.Master.Ribbon

import BitLetter

/-!
# Formal finite strings of variable length

An affine parameter is evaluated at any pair of nonnegative integers.
Runs alternate centre-only and both-outside letters.  We only need
one implication: successful compression comparisons give word equalities.
-/

namespace Shortest.Tel.Master

abbrev Point := ℕ × ℕ

structure Aff where
  b : ℤ
  s : ℤ
  t : ℤ
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

namespace Aff

def K (k : ℤ) : Aff := ⟨k,0,0⟩
instance (n : ℕ) : OfNat Aff n := ⟨K n⟩
instance : Add Aff := ⟨fun u v => ⟨u.b+v.b,u.s+v.s,u.t+v.t⟩⟩
instance : Sub Aff := ⟨fun u v => ⟨u.b-v.b,u.s-v.s,u.t-v.t⟩⟩
instance : Neg Aff := ⟨fun u => ⟨-u.b,-u.s,-u.t⟩⟩

def eval (p : Point) (u : Aff) : ℤ := u.b + u.s*p.1 + u.t*p.2

variable {p : Point} {u v : Aff}

@[simp] theorem val_add : eval p (u + v) = eval p u + eval p v := by
  change (u.b+v.b) + (u.s+v.s)*p.1 + (u.t+v.t)*p.2 = _
  simp only [eval,Int.add_mul]
  omega
@[simp] theorem val_sub : eval p (u - v) = eval p u - eval p v := by
  change (u.b-v.b) + (u.s-v.s)*p.1 + (u.t-v.t)*p.2 = _
  simp only [eval,Int.sub_mul]
  omega
@[simp] theorem val_neg : eval p (-u) = -eval p u := by
  change (-u.b) + (-u.s)*p.1 + (-u.t)*p.2 = _
  simp only [eval,Int.neg_mul]
  omega
@[simp] theorem val_nat {n : ℕ} [n.AtLeastTwo] :
    eval p (OfNat.ofNat n : Aff) = n := by
  change (n:ℤ) + 0*p.1 + 0*p.2 = _
  simp
@[simp] theorem val_K {n : ℤ} : eval p (K n) = n := by simp [eval,K]
@[simp] theorem val_zero : eval p 0 = 0 := val_K
@[simp] theorem val_one : eval p 1 = 1 := val_K

def below (u v : Aff) : Bool :=
  decide (u.b ≤ v.b) && decide (u.s ≤ v.s) && decide (u.t ≤ v.t)

theorem le (h : below u v) : eval p u ≤ eval p v := by
  simp only [below,Bool.and_eq_true,decide_eq_true_eq] at h
  have hs := Int.mul_le_mul_of_nonneg_right h.1.2 (Int.natCast_nonneg p.1)
  have ht := Int.mul_le_mul_of_nonneg_right h.2 (Int.natCast_nonneg p.2)
  unfold eval
  omega

def steady (u : Aff) : Bool := u.s%2 == 0 && u.t%2 == 0

theorem parity (h : steady u) : eval p u % 2 = u.b%2 := by
  simp only [steady,Bool.and_eq_true,beq_iff_eq] at h
  have hs : u.s*p.1 % 2 = 0 := by rw [Int.mul_emod,h.1]; simp
  have ht : u.t*p.2 % 2 = 0 := by rw [Int.mul_emod,h.2]; simp
  unfold eval
  omega

end Aff

namespace Ribbon

open Aff

inductive Atom
  | literal (a : Bit)
  | alt (even : Bool) (len : Aff)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

abbrev Strip := List Atom

def shift (e : Bool) (n : ℕ) := if n%2=0 then e else !e

def run (e : Bool) (n : ℕ) : Wedge :=
  (List.range n).map fun i => neutral (shift e i)

theorem run_append (e : Bool) (n m : ℕ) :
    run e (n+m) = run e n ++ run (shift e n) m := by
  simp only [run,List.range_add,List.map_append,List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  dsimp only [Function.comp_apply,shift]
  split <;> split <;> split <;> first | omega | simp

theorem run_flip (e : Bool) (n : ℕ) :
    (run e n).map swap = run e n := by
  simp only [run,List.map_map,Function.comp_def,neutral,swap]

theorem run_rev (e : Bool) (n : ℕ) :
    (run e n).reverse = run (if n%2=0 then !e else e) n := by
  apply List.ext_getElem
  · simp [run]
  intro i hi hi'
  simp only [List.getElem_reverse,run,List.length_map,List.length_range,List.getElem_map,
    List.getElem_range,shift]
  simp only [run,List.length_map,List.length_range] at hi'
  split <;> split <;> split <;> first | omega | simp

def emit (p : Point) : Atom → Wedge
  | .literal b => [b]
  | .alt e n => run e (eval p n).toNat

def read (p : Point) (w : Strip) : Wedge := w.flatMap (emit p)

variable {p : Point} {w v : Strip}

@[simp] theorem read_append (p : Point) (s t : Strip) :
    read p (s ++ t) = read p s ++ read p t := List.flatMap_append

@[simp] theorem read_cons {a : Atom} :
    read p (a::w) = emit p a ++ read p w := rfl

@[simp] theorem read_nil : read p [] = [] := rfl

def encode (a : Bit) : Atom :=
  if a = neutral true then .alt true 1
  else if a = neutral false then .alt false 1 else .literal a

@[simp] theorem emit_encode (p : Point) (a : Bit) : emit p (encode a) = [a] := by
  unfold encode
  split
  · subst a; simp [emit,run,shift]
  split
  · subst a; simp [emit,run,shift]
  rfl

def mirror : Atom → Atom
  | .literal a => .literal (swap a)
  | .alt e n => .alt e n

theorem read_mirror (p : Point) (w : Strip) :
    read p (w.map mirror) = (read p w).map swap := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp only [List.map_cons,read_cons,ih,mirror,emit,List.map_append,run_flip,
      List.map_nil]

def reversible : Atom → Bool
  | .literal _ => true
  | .alt _ n => below 0 n && steady n

def backwards : Atom → Atom
  | .literal a => .literal a
  | .alt e n => .alt (if n.b%2=0 then !e else e) n

theorem emit_back {a : Atom} (h : reversible a) :
    emit p (backwards a) = (emit p a).reverse := by
  cases a with
  | literal b => rfl
  | alt e n =>
    simp only [reversible,Bool.and_eq_true] at h
    have hp := parity (p:=p) h.2
    have hn := le (p:=p) h.1
    rw [val_zero] at hn
    simp only [backwards,emit,run_rev]
    congr 1
    split <;> split <;> first | rfl | omega

theorem read_backwards (h : w.all reversible) :
    read p (w.reverse.map backwards) = (read p w).reverse := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    simp only [List.reverse_cons,List.map_append,read_append,ih h.2,List.map_cons,List.map_nil,
      read_cons,emit_back h.1,read_nil,List.append_nil,List.reverse_append]

def nextEven (e : Bool) (n : Aff) : Bool := if n.b%2=0 then e else !e

def push : Atom → Strip → Strip
  | .alt e n, .alt f m :: z =>
    if below 0 n && below 0 m && steady n && (nextEven e n == f)
    then .alt e (n+m) :: z else .alt e n :: .alt f m :: z
  | a, z => a :: z

theorem read_push (p : Point) (a : Atom) (w : Strip) :
    read p (push a w) = emit p a ++ read p w := by
  unfold push
  split
  · rename_i e n f m z
    split
    · rename_i guard
      simp only [Bool.and_eq_true,beq_iff_eq] at guard
      have hn := le (p:=p) guard.1.1.1
      have hm := le (p:=p) guard.1.1.2
      have hp := parity (p:=p) guard.1.2
      rw [val_zero] at hn hm
      have ht : shift e (eval p n).toNat = f := by
        rw [← guard.2,shift,nextEven]
        split <;> split <;> first | rfl | omega
      have huv : (eval p (n+m)).toNat = (eval p n).toNat + (eval p m).toNat := by
        rw [val_add]; omega
      simp only [read_cons,emit,huv,run_append,ht,List.append_assoc]
    · rfl
  · rfl

def pack (w : Strip) := w.foldr push []

theorem read_pack (p : Point) (w : Strip) : read p (pack w) = read p w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [pack,List.foldr_cons,read_push,← pack,ih,read_cons]

def same (w v : Strip) := pack w == pack v

theorem eq_read (h : same w v) : read p w = read p v := by
  unfold same at h
  rw [← read_pack p w,← read_pack p v,eq_of_beq h]

end Ribbon
end Shortest.Tel.Master


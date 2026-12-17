import Segment

/-! ## Projecting arithmetic phase runs

Read one of the two exceptional phase markers, or a stretch within
3,...,g.  Fuel bounds algorithmic effort only; a successful reading
is proved correct without a size assumption on the represented word.
-/

namespace Shortest.Tel.Master.Ribbon

open Aff

def column (h j : ℕ) (q : ℤ) : Bit :=
  let a := mask h q []
  (a.testBit ((j+gir h-1)%gir h), a.testBit j, a.testBit ((j+1)%gir h))

def series (h j : ℕ) (q : ℤ) (n : ℕ) : Wedge :=
  (List.range n).map (fun i : ℕ => column h j (q+i))

variable {h j k : ℕ} {p : Point} {G J q d n t : Aff} {a : Atom}

theorem column_spec {u z : ℤ}
    (hh : 3 ≤ h) (hj : j < gir h) (hl : 1 ≤ z) (hr : z ≤ (gir h : ℤ))
    (i : ℤ) (he : u - j = z + i*(gir h : ℤ)) :
    column h j u = letter z := by
  have hcol := proj_mask (drops:=[]) hh hj hl hr i he (by simp)
  change [column h j u] = _ at hcol
  simpa only [List.cons.injEq,and_true,remove,List.any_nil,Bool.not_false,
    Bool.and_true,Prod.mk.eta] using hcol

theorem series_append (h j : ℕ) (q : ℤ) (n m : ℕ) :
    series h j q (n+m) = series h j q n ++ series h j (q+n) m := by
  simp only [series,List.range_add,List.map_append,List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  dsimp only [Function.comp_apply]
  congr 1
  omega

def chunk (G J q n : Aff) : Option (Atom × Aff) :=
  (adjust 5 G (q-J)).bind fun d =>
    if below 1 n && (d == 1 || d == 2) then some (encode (letter d.b), 1) else
    let t := if below (d+n-1) G then n else G-d+1
    if below 3 d && steady d && below 0 t && below t n && below (d+t-1) G
    then some (.alt (decide (d.b%2=0)) t,t) else none

theorem series_alt {z : ℤ} (hh : 3 ≤ h) (hj : j < gir h)
    (hd : 3 ≤ eval p d) (hs : steady d) (hr : eval p d+eval p t-1 ≤ (gir h : ℤ))
    (hz : eval p q - j = eval p d + z*(gir h : ℤ)) :
    run (decide (d.b%2=0)) (eval p t).toNat =
      series h j (eval p q) (eval p t).toNat := by
  unfold run series
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have h₁ : 1 ≤ eval p d + i := by omega
  have h₂ : eval p d + i ≤ (gir h : ℤ) := by omega
  rw [column_spec hh hj h₁ h₂ z (by omega),letter,ite_eq_right (by omega),ite_eq_right (by omega)]
  have hp := parity (p:=p) hs
  unfold shift
  congr 1
  split
  · rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    omega
  · rw [Bool.eq_iff_iff,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    omega

theorem chunk_spec (hh : 3 ≤ h) (hj : j < gir h)
    (hg : eval p G = gir h) (he : eval p J = j) (e : chunk G J q n = some (a,t)) :
    0 ≤ eval p t ∧ eval p t ≤ eval p n ∧
      emit p a = series h j (eval p q) (eval p t).toNat := by
  rw [chunk,Option.bind_eq_some_iff] at e
  obtain ⟨z,adj,e⟩ := e
  obtain ⟨hl,hr,i,hi⟩ := adjust_spec (p:=p) adj
  rw [hg] at hr
  rw [val_sub,he,hg] at hi
  split at e
  · rename_i guard
    cases e
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at guard
    have h₀ := le (p:=p) guard.1
    have hs : safePhase z := by rcases guard.2 with rfl|rfl <;> decide
    rw [val_one] at h₀
    refine ⟨by rw [val_one]; omega, by rw [val_one]; exact h₀, ?_⟩
    rw [emit_encode,val_one,← letter_spec (p:=p) hs,← column_spec hh hj hl hr i hi]
    simp [series]
  · dsimp only at e
    generalize (if below (z+n-1) G then n else G-z+1) = t' at e
    split at e
    · rename_i guard
      cases e
      simp only [Bool.and_eq_true] at guard
      obtain ⟨⟨⟨⟨hz,hs⟩,h₀⟩,ht⟩,hr'⟩ := guard
      refine ⟨by simpa only [val_zero] using le (p:=p) h₀,le ht,?_⟩
      have h₁ := le (p:=p) hz
      have h₂ := le (p:=p) hr'
      rw [show eval p 3 = 3 from val_K] at h₁
      rw [val_sub,val_one,val_add,hg] at h₂
      exact series_alt hh hj h₁ hs h₂ hi
    · cases e

def seriesCode : ℕ → Aff → Aff → Aff → Aff → Option Strip
  | 0, _, _, _, _ => none
  | k+1, G, J, q, n =>
    if n == 0 then some [] else
    (chunk G J q n).bind fun z =>
      (seriesCode k G J (q+z.2) (n-z.2)).map (fun tail => z.1 :: tail)

theorem seriesCode_spec {w : Strip} (hh : 3 ≤ h) (hj : j < gir h)
    (hg : eval p G = gir h) (he : eval p J = j)
    (e : seriesCode k G J q n = some w) :
    read p w = series h j (eval p q) (eval p n).toNat := by
  induction k generalizing q n w with
  | zero => cases e
  | succ k ih =>
    rw [seriesCode] at e
    split at e
    · rename_i hn
      rw [beq_iff_eq] at hn
      cases e
      subst n
      simp [series]
    · rw [Option.bind_eq_some_iff] at e
      obtain ⟨⟨a,t⟩,head,tail⟩ := e
      rw [Option.map_eq_some_iff] at tail
      obtain ⟨v,code,rfl⟩ := tail
      dsimp only at code ⊢
      obtain ⟨ht,htn,ha⟩ := chunk_spec hh hj hg he head
      have hx : (eval p n).toNat = (eval p t).toNat + (eval p (n-t)).toNat := by
        rw [val_sub]
        omega
      rw [read_cons,ha,ih code,hx,series_append,val_add,Int.toNat_of_nonneg ht]

end Shortest.Tel.Master.Ribbon


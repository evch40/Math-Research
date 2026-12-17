import RForms
import PhaseLetter

/-!
# Projecting an affine column

A phase lies in 1,...,g.  The guards below verify which multiple of g was
added, each exceptional phase, and the effect of every omitted row.
-/

namespace Shortest.Tel.Master.Ribbon
open Aff

def adjust : ℕ → Aff → Aff → Option Aff
  | 0, _, _ => none
  | k+1, G, d =>
    if below 1 d && below d G then some d
    else if below d 0 then adjust k G (d+G) else adjust k G (d-G)

variable {h j k : ℕ} {p : Point} {G x z d : Aff}

theorem adjust_spec (e : adjust k G x = some d) :
    1 ≤ eval p d ∧ eval p d ≤ eval p G ∧
      ∃ t : ℤ, eval p x = eval p d + t * eval p G := by
  induction k generalizing x with
  | zero => cases e
  | succ k ih =>
    rw [adjust] at e
    split at e
    · rename_i guard
      cases e
      rw [Bool.and_eq_true] at guard
      exact ⟨by simpa only [val_one] using le (p:=p) guard.1, le guard.2,0,by simp⟩
    split at e
    · obtain ⟨ho,hg,t,ht⟩ := ih e
      rw [val_add] at ht
      exact ⟨ho,hg,t-1,by rw [Int.sub_mul,Int.one_mul]; omega⟩
    · obtain ⟨ho,hg,t,ht⟩ := ih e
      rw [val_sub] at ht
      exact ⟨ho,hg,t+1,by rw [Int.add_mul,Int.one_mul]; omega⟩

def locked (x y : Aff) : Bool :=
  x == y || below (x+1) y || below (y+1) x

theorem locked_spec {x y : Aff} (e : locked x y) :
    (eval p x = eval p y) ↔ x.b = y.b := by
  simp only [locked,Bool.or_eq_true,beq_iff_eq] at e
  rcases e with (e|e)|e
  · subst y; simp
  · have h₁ := le (p:=p) e
    rw [val_add,val_one] at h₁
    have h₂ := le (p:=(0,0)) e
    rw [val_add,val_one] at h₂
    simp [eval] at h₂
    omega
  · have h₁ := le (p:=p) e
    rw [val_add,val_one] at h₁
    have h₂ := le (p:=(0,0)) e
    rw [val_add,val_one] at h₂
    simp [eval] at h₂
    omega

def safeBit (G q : Aff) (i : ℤ) : Bool :=
  locked q (K i) && locked q (K i + G) && locked q (K i + G + G)

def safeDrop (G d a : Aff) : Bool :=
  (below 0 a && below a (G-3)) &&
    (safeBit G (d+a) (-1) && safeBit G (d+a) 0 && safeBit G (d+a) 1)

def omitted (g q : ℤ) (l : List ℤ) (i : ℤ) :=
  l.any fun a => q+a==i || q+a==i+g || q+a==i+2*g

theorem omitted_spec {l : List Aff} {i : ℤ}
    (H : ∀ a ∈ l, safeBit G (d+a) i) :
    omitted (eval p G) (eval p d) (l.map (eval p)) i =
      omitted G.b d.b (l.map Aff.b) i := by
  rw [omitted,omitted,List.any_map,List.any_map,Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
  apply exists_congr
  intro a
  apply and_congr_right
  intro ha
  have e := H a ha
  simp only [safeBit,Bool.and_eq_true] at e
  have h₀ := locked_spec (p:=p) e.1.1
  have h₁ := locked_spec (p:=p) e.1.2
  have h₂ := locked_spec (p:=p) e.2
  simp only [val_add,val_K] at h₀ h₁ h₂
  change (_ ↔ d.b + a.b = i) at h₀
  change (_ ↔ d.b + a.b = i + G.b) at h₁
  change (_ ↔ d.b + a.b = i + G.b + G.b) at h₂
  simp only [Function.comp_apply,Bool.or_eq_true,beq_iff_eq]
  omega

def safePhase (d : Aff) : Bool := steady d && (d == 1 || d == 2 || below 3 d)

theorem letter_spec (e : safePhase d) : letter (eval p d) = letter d.b := by
  simp only [safePhase,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at e
  rcases e with ⟨he,(e|e)|e⟩
  · subst d; rw [val_one]; rfl
  · subst d; rw [val_nat]; rfl
  · have h₁ := le (p:=p) e
    have h₂ := le (p:=(0,0)) e
    rw [show eval p 3 = 3 from val_K] at h₁
    rw [show eval (0,0) 3 = 3 from val_K] at h₂
    simp [eval] at h₂
    have hp := parity (p:=p) he
    unfold letter
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),hp]

def spot (G J q : Aff) (l : List Aff) : Option Atom :=
  (adjust 5 G (q-J)).bind fun d =>
    if safePhase d && l.all (safeDrop G d)
    then some (encode (remove G.b d.b (l.map Aff.b) (letter d.b))) else none

theorem spot_spec {J q : Aff} {l : List Aff} {a : Atom}
    (hh : 3 ≤ h) (hj : j < gir h) (hg : eval p G = gir h) (he : eval p J = j)
    (e : spot G J q l = some a) :
    emit p a = proj (gir h) j [mask h (eval p q) (l.map (eval p))] := by
  rw [spot,Option.bind_eq_some_iff] at e
  obtain ⟨y,adj,e⟩ := e
  split at e
  · rename_i guard
    cases e
    simp only [Bool.and_eq_true,List.all_eq_true,safeDrop] at guard
    obtain ⟨h₁,h₂,t,ht⟩ := adjust_spec (p:=p) adj
    rw [hg] at h₂
    rw [val_sub,he,hg] at ht
    have hdrop : ∀ a ∈ l.map (eval p), 0 ≤ a ∧ a ≤ (gir h : ℤ)-3 := by
      intro a ha
      obtain ⟨a,ha',rfl⟩ := List.mem_map.mp ha
      have u := le (p:=p) (guard.2 a ha').1.1
      have v := le (p:=p) (guard.2 a ha').1.2
      rw [val_zero] at u
      rw [val_sub,hg,show eval p 3 = 3 from val_K] at v
      exact ⟨u,v⟩
    have e₀ := omitted_spec (p:=p) (fun a ha => (guard.2 a ha).2.1.1)
    have e₁ := omitted_spec (p:=p) (fun a ha => (guard.2 a ha).2.1.2)
    have e₂ := omitted_spec (p:=p) (fun a ha => (guard.2 a ha).2.2)
    rw [hg] at e₀ e₁ e₂
    rw [emit_encode,proj_mask hh hj h₁ h₂ t ht hdrop,letter_spec guard.1]
    simp only [remove]
    unfold omitted at e₀ e₁ e₂
    rw [e₀,e₁,e₂]
  · cases e

end Shortest.Tel.Master.Ribbon


import CFDouble

/-! Unit bins for t ± d(t,v). Each vertex sends through two slots, with
the centre recovered uniquely from a vertex, sign and slot image. -/
open Finset
namespace CycleFill.Metric
variable {n : ℕ} [NeZero n] {V : Type*} (G : Metric n V)

def width (t : ZMod n) (v : V) (σ : Bool) :=
  if σ then G.d (G.c (t+1)) v + 1 - G.d (G.c t) v
  else G.d (G.c t) v + 1 - G.d (G.c (t+1)) v

abbrev Ticket := (_ : Bool) × (_ : ℕ) × Bool

def tickets (t : ZMod n) (v : V) : Finset Ticket :=
  univ.sigma fun σ => (range (G.width t v σ)).sigma fun _ => (univ : Finset Bool)

theorem mem_tickets {t : ZMod n} {v : V} {i : Ticket} :
    i ∈ G.tickets t v ↔ i.2.1 < G.width t v i.1 := by
  simp [tickets]

theorem widths (t : ZMod n) (v : V) :
    G.width t v false + G.width t v true = 2 := by
  have h : G.d (G.c t) (G.c (t+1)) ≤ 1 := by simpa using G.along t 1
  have u := G.tri (G.c t) (G.c (t+1)) v
  have w := G.tri (G.c (t+1)) (G.c t) v
  rw [G.sym (G.c (t+1)) (G.c t)] at w
  simp [width]
  omega

theorem card_tickets (t : ZMod n) (v : V) : #(G.tickets t v) = 4 := by
  have := G.widths t v
  simp [tickets,card_sigma]
  omega

theorem slot (t : ZMod n) (v : V) {σ : Bool} {u : ℕ}
    (h : u < G.width t v σ) : u ≤ 1 := by
  have := G.widths t v
  cases σ <;> omega

private theorem growth (t : ZMod n) (v : V) {σ : Bool} {u j : ℕ}
    (h : u < G.width t v σ) (hj : 1 ≤ j) :
    (if σ then G.d (G.c t) v else G.d (G.c (t+j)) v) + u <
      j + (if σ then G.d (G.c (t+j)) v else G.d (G.c t) v) := by
  have w := G.along (t+1) (j-1)
  have e : t+1+↑(j-1)=t+j := by rw [Nat.cast_sub hj]; push_cast; ring
  rw [e] at w
  have l := G.tri (G.c (t+1)) (G.c (t+j)) v
  have r := G.tri (G.c (t+j)) (G.c (t+1)) v
  rw [G.sym (G.c (t+j)) (G.c (t+1))] at r
  cases σ <;> simp [width] at h ⊢ <;> omega

omit [NeZero n] in
private theorem impossible {a b : ℕ} (lo : a<b) (hi : b<a+n)
    (he : (a : ZMod n) = (b : ZMod n)) : False := by
  have e : ((↑(b-a)) : ZMod n) = 0 := by
    rw [Nat.cast_sub lo.le, he, sub_self]
  have := Nat.le_of_dvd (show 0 < b-a by omega) ((ZMod.natCast_eq_zero_iff _ _).mp e)
  omega

theorem slot_inj {t t' : ZMod n} {v : V} {σ opp : Bool} {u u' : ℕ}
    (hn : 3 ≤ n) (h : u < G.width t v σ) (h' : u' < G.width t' v σ)
    (he : receiver t (G.d (G.c t) v) σ u opp =
          receiver t' (G.d (G.c t') v) σ u' opp) : t = t' ∧ u = u' := by
  unfold receiver at he
  replace he := add_right_cancel he
  by_cases same : t=t'
  · subst t'
    replace he := add_left_cancel he
    have a := G.slot _ _ h
    have b := G.slot _ _ h'
    refine ⟨rfl,?_⟩
    by_contra e
    rcases Nat.lt_or_gt_of_ne e with h|h
    · exact impossible h (by omega) he
    · exact impossible h (by omega) he.symm
  exfalso
  let j := (t'-t).val
  have hj : j < n := ZMod.val_lt _
  have e : t+↑j = t' := by dsimp [j]; rw [ZMod.natCast_zmod_val,add_sub_cancel]
  have f : t'+↑(n-j) = t := by
    rw [Nat.cast_sub hj.le,ZMod.natCast_self,← e]
    ring
  have pos : 1 ≤ j := by
    by_contra z
    have := show j=0 by omega
    rw [this,Nat.cast_zero,add_zero] at e
    exact same e
  have g := G.growth _ _ h pos
  have k := G.growth _ _ h' (show 1 ≤ n-j by omega)
  rw [e] at g
  rw [f] at k
  cases σ
  · simp only [Bool.false_eq_true, ↓reduceIte] at g k he
    apply impossible (n:=n) (a:=G.d (G.c t') v + u) (b:=j+G.d (G.c t) v+u')
      (by omega) (by omega)
    push_cast
    apply add_left_cancel (a:=(t - ↑(G.d (G.c t) v) - ↑(G.d (G.c t') v)))
    calc
      _ = t - ↑(G.d (G.c t) v) + ↑u := by ring
      _ = _ := he
      _ = _ := by rw [← e]; ring
  · simp only [↓reduceIte] at g k he
    apply impossible (n:=n) (a:=G.d (G.c t) v + u) (b:=j+G.d (G.c t') v+u')
      (by omega) (by omega)
    push_cast
    apply add_left_cancel (a:=t)
    calc
      _ = t + ↑(G.d (G.c t) v) + ↑u := by ring
      _ = _ := he
      _ = _ := by rw [← e]; ring

#print axioms slot_inj
end CycleFill.Metric

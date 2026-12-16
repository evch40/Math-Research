import FourUpper

/-!
# The sharp degree count after singleton switches

Write the four units of total window deficit as four tokens in nine
boxes. Three consecutive empty boxes require at least two tokens immediately after.
The kernel computes the resulting minimum loss over all 9^4 placements.
-/

namespace FourColours
open Finset
open scoped Classical

private def atom (x i : Z) : ℕ := if x = i then 1 else 0

private theorem peel (d : Z → ℕ) (n : ℕ) (h : ∑ j, d j = n+1) :
    ∃ (x : Z) (q : Z → ℕ), (∑ j, q j) = n ∧ ∀ i, d i = atom x i + q i := by
  have hex : ∃ i, d i ≠ 0 := by
    by_contra! hn
    simp [hn] at h
  obtain ⟨x,hx⟩ := hex
  let q (i : Z) := d i - atom x i
  have ha (i : Z) : d i = atom x i + q i := by
    by_cases hi : x = i
    · subst i; simp [q,atom];omega
    · simp [q,atom,hi]
  refine ⟨x,q,?_,ha⟩
  have hs : (∑ i, d i) = ∑ i, (atom x i + q i) := sum_congr rfl fun i _ => ha i
  rw [sum_add_distrib,h] at hs
  have one : ∑ i, atom x i = 1 := by simp [atom]
  omega

private def four (a b c e i : Z) := atom a i + (atom b i + (atom c i + atom e i))

private theorem atoms (d : Z → ℕ) (h : ∑ i, d i = 4) : ∃ a b c e : Z, d = four a b c e := by
  obtain ⟨a,X,hX,m⟩ := peel d 3 h
  obtain ⟨b,Y,hY,n⟩ := peel X 2 hX
  obtain ⟨c,Z',hZ,p⟩ := peel Y 1 hY
  obtain ⟨e,R,hR,q⟩ := peel Z' 0 hZ
  refine ⟨a,b,c,e,?_⟩
  funext i
  have z : R i = 0 := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hR i (mem_univ i)
  rw [m,n,p,q,z,Nat.add_zero]
  rfl

private def full (d : Z → ℕ) : Prop := ∀ i, 0 < d i + d (i+1) + d (i+2) ∨ 2 ≤ d (i+3)
private def cost (d : Z → ℕ) (i : Z) := d (i+2) + 2*d (i+3) + 2*d (i+4)
private def fee (a b c e : Z) := let f := cost (four a b c e); f a + (f b + (f c + f e))
private theorem pay (a b c e : Z) : loss (four a b c e) = fee a b c e := by
  have line (i : Z) (f : Z → ℕ) : ∑ j, atom i j * f j = f i := by
    simp [atom]
  let f := cost (four a b c e)
  change ∑ j, four a b c e j * f j = _
  simp only [four,add_mul,sum_add_distrib,line]
  rfl
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
private theorem raw : ∀ a b c e : Z, full (four a b c e) → 8 ≤ fee a b c e := by
  unfold full
  decide +kernel


theorem sharp {E : Graph} {X : V → Z} (hs : small E)
    (hx : ∀ v w, E v w → contact (X v) (X w)) (h : ∀ i : Z, mult X i = 1 → mult X (i+1) = 1 → 3 ≤ mult X (i+2)) :
    volume E ≤ 66 := by
  obtain ⟨sm,hw,hb,_⟩ := chart_data hs hx
  obtain ⟨d,sd,hm⟩ := d_formula _ sm hw
  have he := count_id _ _ hm
  rw [sd] at he
  have hd : full d := by
    intro i
    have hh := h (i+8)
    have ha : ∀ j : Z, j+8+1=j ∧ j+8+2=j+1 ∧ j+1+1=j+2 ∧ j+1+2=j+3 := by decide +kernel
    obtain ⟨a,b,c,e⟩ := ha i
    change freq X (i+8) = 1 → freq X (i+8+1) = 1 → 3 ≤ freq X (i+8+2) at hh
    rw [a,b,hm,hm,hm,a,b,c,e] at hh
    omega
  have hl : 8 ≤ loss d := by
    obtain ⟨a,b,c,e,rfl⟩ := atoms d sd
    rw [pay]
    exact raw a b c e hd
  omega
#print axioms sharp
end FourColours


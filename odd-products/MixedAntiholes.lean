import Std

/-!
# Four mixed antiholes

The parameters in `sizes` are half-length offsets: t denotes 7 + 2 t.
We prove the two 17-word lower bounds by kernel computation, as well
as the universal 16-word lower bound and a general coordinate folding
lemma. The final reduction takes explicit *hypotheses* for the three
C++-checked exclusions and for the equal-length 7-cycle upper bound.
These finite upper bounds are not imported as axioms or proved here.
-/

namespace MixedAntiholes

structure Word where
  x : Nat
  y : Nat
  z : Nat
  w : Nat
  deriving DecidableEq, Repr

def sizes (p : Word) : Word :=
  ⟨7+2*p.x, 7+2*p.y, 7+2*p.z, 7+2*p.w⟩

def valid (q a : Word) : Prop :=
  a.x < q.x ∧ a.y < q.y ∧ a.z < q.z ∧ a.w < q.w

def contact (q x y : Nat) : Prop :=
  x + 1 = y ∨ y + 1 = x ∨ (x + 1 = q ∧ y = 0) ∨ (y + 1 = q ∧ x = 0)

def separate (q a b : Word) : Prop :=
  contact q.x a.x b.x ∨ contact q.y a.y b.y ∨
  contact q.z a.z b.z ∨ contact q.w a.w b.w

def good {n : Nat} (q : Word) (f : Fin n → Word) : Prop :=
  (∀ i, valid q (f i)) ∧ (∀ i j, i ≠ j → separate q (f i) (f j))

def admits (p : Word) (n : Nat) : Prop :=
  ∃ f : Fin n → Word, good (sizes p) f

-- The indexed definition entails pairwise distinct words.
theorem different {q : Word} {n : Nat} {f : Fin n → Word}
    (hq : 1 < q.x ∧ 1 < q.y ∧ 1 < q.z ∧ 1 < q.w)
    (hf : good q f) (i j : Fin n) (hne : i ≠ j) : f i ≠ f j := by
  intro he
  have h := hf.2 i j hne
  rw [he] at h
  unfold separate contact at h
  omega

def words13 (i : Fin 17) : Word :=
  match i.val with
  | 0 => ⟨1, 2, 5, 1⟩
  | 1 => ⟨6, 4, 4, 3⟩
  | 2 => ⟨3, 1, 3, 5⟩
  | 3 => ⟨6, 3, 2, 7⟩
  | 4 => ⟨0, 1, 2, 9⟩
  | 5 => ⟨4, 3, 1, 9⟩
  | 6 => ⟨0, 0, 0, 12⟩
  | 7 => ⟨5, 0, 6, 12⟩
  | 8 => ⟨3, 2, 3, 0⟩
  | 9 => ⟨6, 4, 2, 2⟩
  | 10 => ⟨3, 1, 1, 4⟩
  | 11 => ⟨1, 3, 0, 6⟩
  | 12 => ⟨4, 5, 6, 8⟩
  | 13 => ⟨0, 6, 2, 10⟩
  | 14 => ⟨2, 6, 3, 10⟩
  | 15 => ⟨2, 4, 3, 11⟩
  | _ => ⟨5, 2, 4, 11⟩

def words99 (i : Fin 17) : Word :=
  match i.val with
  | 0 => ⟨4, 6, 0, 0⟩
  | 1 => ⟨4, 4, 0, 1⟩
  | 2 => ⟨2, 6, 1, 0⟩
  | 3 => ⟨2, 4, 1, 1⟩
  | 4 => ⟨5, 3, 2, 3⟩
  | 5 => ⟨5, 1, 2, 4⟩
  | 6 => ⟨3, 3, 3, 3⟩
  | 7 => ⟨3, 1, 3, 4⟩
  | 8 => ⟨6, 5, 4, 7⟩
  | 9 => ⟨6, 3, 4, 8⟩
  | 10 => ⟨4, 5, 5, 7⟩
  | 11 => ⟨4, 3, 5, 8⟩
  | 12 => ⟨0, 0, 6, 2⟩
  | 13 => ⟨3, 4, 7, 5⟩
  | 14 => ⟨3, 2, 7, 6⟩
  | 15 => ⟨1, 4, 8, 5⟩
  | _ => ⟨1, 2, 8, 6⟩

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem witness13 : admits ⟨0,0,0,3⟩ 17 := by
  refine ⟨words13, ?_⟩
  unfold good valid separate contact
  decide +kernel

theorem noApex13 : ∀ i : Fin 17, ∃ j : Fin 17, i ≠ j ∧ (words13 i).x = (words13 j).x := by
  decide +kernel

theorem witness99 : admits ⟨0,0,1,1⟩ 17 := by
  refine ⟨words99, ?_⟩
  unfold good valid separate contact
  decide +kernel

def cube (i : Fin 16) : Word :=
  ⟨i.val % 2, i.val / 2 % 2, i.val / 4 % 2, i.val / 8 % 2⟩

theorem cubeDiff : ∀ i j : Fin 16, i ≠ j →
    (cube i).x + 1 = (cube j).x ∨ (cube j).x + 1 = (cube i).x ∨
    (cube i).y + 1 = (cube j).y ∨ (cube j).y + 1 = (cube i).y ∨
    (cube i).z + 1 = (cube j).z ∨ (cube j).z + 1 = (cube i).z ∨
    (cube i).w + 1 = (cube j).w ∨ (cube j).w + 1 = (cube i).w := by
  decide +kernel

theorem lower16 (p : Word) : admits p 16 := by
  refine ⟨cube, ?_⟩
  constructor
  · intro i
    unfold valid cube sizes
    simp only
    omega
  · intro i j h
    rcases cubeDiff i j h with hx | hx | hy | hy | hz | hz | hw | hw
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr (Or.inl hx))
    · exact Or.inr (Or.inl (Or.inl hy))
    · exact Or.inr (Or.inl (Or.inr (Or.inl hy)))
    · exact Or.inr (Or.inr (Or.inl (Or.inl hz)))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hz))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hw)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw))))

def smaller (a b : Word) : Prop :=
  a.x ≤ b.x ∧ a.y ≤ b.y ∧ a.z ≤ b.z ∧ a.w ≤ b.w

def foldLetter (a x : Nat) : Nat :=
  if x < 7 + 2*a then x else (x - (7 + 2*a)) % 2

theorem foldValid (a x : Nat) : foldLetter a x < 7 + 2*a := by
  unfold foldLetter
  split <;> omega

theorem foldContact {a b x y : Nat}
    (hab : a ≤ b) (_hx : x < 7 + 2*b) (_hy : y < 7 + 2*b)
    (h : contact (7 + 2*b) x y) :
    contact (7 + 2*a) (foldLetter a x) (foldLetter a y) := by
  unfold contact at h ⊢
  unfold foldLetter
  split <;> split <;> omega

def foldWord (p u : Word) : Word :=
  ⟨foldLetter p.x u.x, foldLetter p.y u.y, foldLetter p.z u.z, foldLetter p.w u.w⟩

theorem foldDown {a b : Word} {n : Nat}
    (h : smaller a b) (g : admits b n) : admits a n := by
  obtain ⟨f, hv, hs⟩ := g
  refine ⟨fun i => foldWord a (f i), ?_, ?_⟩
  · exact fun _ => ⟨foldValid _ _, foldValid _ _, foldValid _ _, foldValid _ _⟩
  · intro i j e
    obtain ⟨ix, iy, iz, iw⟩ := hv i
    obtain ⟨jx, jy, jz, jw⟩ := hv j
    obtain ⟨xx, yy, zz, ww⟩ := h
    rcases hs i j e with hx | hy | hz | hw
    · exact Or.inl (foldContact xx ix jx hx)
    · exact Or.inr (Or.inl (foldContact yy iy jy hy))
    · exact Or.inr (Or.inr (Or.inl (foldContact zz iz jz hz)))
    · exact Or.inr (Or.inr (Or.inr (foldContact ww iw jw hw)))

def ordered (p : Word) : Prop := p.x ≤ p.y ∧ p.y ≤ p.z ∧ p.z ≤ p.w

theorem threshold
    (h7999 : ¬ admits ⟨0,1,1,1⟩ 17)
    (h77911 : ¬ admits ⟨0,0,1,2⟩ 17)
    (h77715 : ¬ admits ⟨0,0,0,4⟩ 17)
    (p : Word) (hp : ordered p) :
    admits p 17 ↔ smaller p ⟨0,0,0,3⟩ ∨ smaller p ⟨0,0,1,1⟩ := by
  constructor
  · intro h
    have a : ¬ smaller ⟨0,1,1,1⟩ p := fun s => h7999 (foldDown s h)
    have b : ¬ smaller ⟨0,0,1,2⟩ p := fun s => h77911 (foldDown s h)
    have c : ¬ smaller ⟨0,0,0,4⟩ p := fun s => h77715 (foldDown s h)
    unfold ordered at hp
    unfold smaller at *
    simp only at *
    omega
  · rintro (s|s)
    · exact foldDown s witness13
    · exact foldDown s witness99

theorem upper17 (h7777 : ¬ admits ⟨0,0,0,0⟩ 18) (p : Word) : ¬ admits p 18 := by
  intro h
  exact h7777 (foldDown ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩ h)

#print axioms witness13
#print axioms witness99
#print axioms noApex13
#print axioms lower16
#print axioms threshold
#print axioms upper17
end MixedAntiholes


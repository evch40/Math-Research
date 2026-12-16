import SGPositive

/-!
# Odd girth of Schrijver graphs

Let g=2r+1.  Take a row for each residue i modulo g, containing the r
residues i+2a (0≤a<r).  Shortening this block by two columns and erasing
the maximum of each row costs one mark per row.  Both full and shortened
blocks concatenate in arbitrary order without creating boundary conflicts.
-/

open Finset
namespace Shortest
namespace Strips
variable {r i n k : ℕ}

private def position (r i a : ℕ) : ℕ :=
  if i+2*a < 2*r+1 then i+2*a else i+2*a-(2*r+1)

private def row (r i : ℕ) : Finset ℕ := (range r).image (position r i)

private theorem row_card (_hi : i < 2*r+1) : (row r i).card = r := by
  unfold row
  rw [card_image_of_injOn,card_range]
  intro a ha b hb h
  have := mem_range.mp ha
  have := mem_range.mp hb
  unfold position at h
  split_ifs at h <;> omega

private theorem row_bound (hi : i < 2*r+1) {x : ℕ} (hx : x ∈ row r i) : x < 2*r+1 := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  have := mem_range.mp ha
  unfold position
  split <;> omega

private theorem row_stable (hi : i < 2*r+1) : Stable (2*r+1) (row r i) := by
  constructor
  · intro x hx h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,e⟩ := mem_image.mp h
    have := mem_range.mp ha
    have := mem_range.mp hb
    unfold position at e
    split_ifs at e <;> omega
  · intro hx h
    obtain ⟨a,ha,ea⟩ := mem_image.mp hx
    obtain ⟨b,hb,eb⟩ := mem_image.mp h
    have := mem_range.mp ha
    have := mem_range.mp hb
    unfold position at ea eb
    split_ifs at ea eb <;> omega

private theorem row_disjoint (hi : i < 2*r+1) :
    Disjoint (row r i) (row r (if i+1 < 2*r+1 then i+1 else 0)) := by
  apply disjoint_left.mpr
  intro x hx h
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,e⟩ := mem_image.mp h
  have := mem_range.mp ha
  have := mem_range.mp hb
  unfold position at e
  split_ifs at e <;> omega

private structure Tape (r n k : ℕ) (A : ℕ → Finset ℕ) : Prop where
  size : ∀ i < 2*r+1, (A i).card = k
  bound : ∀ i < 2*r+1, ∀ x ∈ A i, x < n
  apart : ∀ i < 2*r+1, Disjoint (A i) (A (if i+1 < 2*r+1 then i+1 else 0))
  start : ∀ i < 2*r+1, 0 ∈ A i → 0 ∈ row r i
  finish : ∀ i < 2*r+1, 0 ∈ row r i → n-1 ∉ A i
  inner : ∀ i < 2*r+1, ∀ x ∈ A i, x+1 ∉ A i

private theorem full (r : ℕ) : Tape r (2*r+1) r (row r) :=
  ⟨fun _ hi => row_card hi, fun _ hi _ => row_bound hi, fun _ hi => row_disjoint hi,
    fun _ _ h => h,fun _ hi => (row_stable hi).2,fun _ hi => (row_stable hi).1⟩

private theorem cut (hr : 1 ≤ r) : ∃ A, Tape r (2*r-1) (r-1) A := by
  let M (i : ℕ) := if h : (row r i).Nonempty then (row r i).max' h else 0
  have pos (i) (hi : i < 2*r+1) : (row r i).Nonempty := by
    rw [← card_pos,row_card hi]
    exact hr
  have hm (i) (hi : i < 2*r+1) : M i ∈ row r i := by
    simp only [M,dite_eq_left (pos i hi)]
    exact max'_mem _ _
  let A (i : ℕ) := (row r i).erase (M i)
  have sub (i) : A i ⊆ row r i := erase_subset _ _
  have upper (i) (hi : i < 2*r+1) (x) (hx : x ∈ A i) : x+1 < M i := by
    obtain ⟨hne,ha⟩ := mem_erase.mp hx
    have hle : x ≤ M i := by
      simp only [M,dite_eq_left (pos i hi)]
      exact le_max' _ _ ha
    have hne' : x+1 ≠ M i := fun e => (row_stable hi).1 _ ha (e.symm ▸ hm i hi)
    omega
  refine ⟨A,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    unfold A
    rw [card_erase_of_mem (hm i hi), row_card hi]
  · intro i hi x hx
    have := upper i hi x hx
    have := row_bound hi (hm i hi)
    omega
  · intro i hi
    exact Disjoint.mono (sub _) (sub _) (row_disjoint hi)
  · exact fun i _ => @sub i 0
  · intro i hi h0 ht
    have := upper i hi _ ht
    have := row_bound hi (hm i hi)
    exact (row_stable hi).2 h0 ((show M i = 2*r+1-1 by omega) ▸ hm i hi)
  · intro i hi x hx h
    exact (row_stable hi).1 x (sub i hx) (sub i h)

private theorem join {m l : ℕ} {A B : ℕ → Finset ℕ}
    (hm : 0 < m) (hn : 0 < n) (h : Tape r n k A) (g : Tape r m l B) :
    ∃ C, Tape r (n+m) (k+l) C := by
  let C (i : ℕ) := A i ∪ (B i).image (n+·)
  have mem (i x : ℕ) : x ∈ C i ↔ x ∈ A i ∨ ∃ y ∈ B i, n+y=x := by
    simp only [C,mem_union,mem_image]
  refine ⟨C,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have hd : Disjoint (A i) ((B i).image (n+·)) := by
      refine disjoint_left.mpr ?_
      intro x hx hy
      obtain ⟨y,_,rfl⟩ := mem_image.mp hy
      have := h.bound i hi _ hx
      omega
    unfold C
    rw [card_union_of_disjoint hd,h.size i hi,card_image_of_injOn,g.size i hi]
    exact fun _ _ _ _ e => Nat.add_left_cancel e
  · intro i hi x hx
    rcases (mem i x).mp hx with h₁|⟨y,h₂,rfl⟩
    · have := h.bound i hi _ h₁
      omega
    · exact Nat.add_lt_add_left (g.bound i hi y h₂) _
  · intro i hi
    let j := if i+1 < 2*r+1 then i+1 else 0
    have hj : j < 2*r+1 := by unfold j; split <;> omega
    refine disjoint_left.mpr ?_
    intro x hx hy
    rcases (mem i x).mp hx with h₁|⟨y,h₂,rfl⟩
    · rcases (mem j x).mp hy with h₃|⟨z,_,rfl⟩
      · exact disjoint_left.mp (h.apart i hi) h₁ h₃
      · have := h.bound i hi _ h₁
        omega
    · rcases (mem j _).mp hy with h₃|⟨z,h₄,e⟩
      · have := h.bound j hj _ h₃
        omega
      · have : z=y := Nat.add_left_cancel e
        exact disjoint_left.mp (g.apart i hi) h₂ (this ▸ h₄)
  · intro i hi hx
    rcases (mem i _).mp hx with h₁|⟨y,_,e⟩
    · exact h.start i hi h₁
    · omega
  · intro i hi h0 ht
    rcases (mem i _).mp ht with h₁|⟨y,h₂,e⟩
    · have := h.bound i hi _ h₁
      omega
    · exact g.finish i hi h0 ((show y=m-1 by omega) ▸ h₂)
  · intro i hi x hx hy
    rcases (mem i x).mp hx with h₁|⟨y,h₂,rfl⟩
    · rcases (mem i _).mp hy with h₃|⟨z,h₄,e⟩
      · exact h.inner i hi _ h₁ h₃
      · have := h.bound i hi _ h₁
        exact h.finish i hi (g.start i hi ((show z=0 by omega) ▸ h₄))
          ((show x=n-1 by omega) ▸ h₁)
    · rcases (mem i _).mp hy with h₃|⟨z,h₄,e⟩
      · have := h.bound i hi _ h₃
        omega
      · exact g.inner i hi _ h₂ ((show z=y+1 by omega) ▸ h₄)

private theorem combine {d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d)
    (h₁ : k ≤ r*d) (h₂ : r*d < k+d) : ∃ A, Tape r (2*k+d) k A := by
  induction d generalizing k with
  | zero => omega
  | succ d ih =>
    rw [Nat.mul_succ] at h₁ h₂
    by_cases z : d = 0
    · subst d
      rw [Nat.mul_zero] at h₁ h₂
      have : k=r := by omega
      subst k
      exact ⟨row r,full r⟩
    by_cases e : k = r*d+r
    · obtain ⟨A,h⟩ := ih (k := r*d) (by omega) le_rfl (by omega)
      rw [show 2*k+d.succ = 2*(r*d)+d+(2*r+1) by omega,e]
      exact join (by omega) (by omega) h (full r)
    · have he : d ≤ r*d := by simpa using Nat.mul_le_mul_right d hr
      let l := k-(r-1)
      have e' : k = l+(r-1) := by unfold l; omega
      obtain ⟨A,h⟩ := ih (k := l) (by omega) (by omega) (by omega)
      obtain ⟨B,g⟩ := cut hr
      rw [show 2*k+d.succ = 2*l+d+(2*r-1) by omega,e']
      exact join (by omega) (by omega) h g

theorem cycle {d : ℕ} (hn : n=2*k+d) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (h₁ : k ≤ r*d) (h₂ : r*d < k+d) :
    ∃ f, Closed (sg n k) (2*r+1) f := by
  subst n
  obtain ⟨A,h⟩ := combine hr hd h₁ h₂
  let j (i : ℕ) := if i < 2*r+1 then i else 0
  have hj (i : ℕ) : j i < 2*r+1 := by unfold j; split <;> omega
  let f (i : ℕ) : SVertex (2*k+d) k :=
    ⟨⟨A (j i),mem_powersetCard.mpr
      ⟨fun x hx => mem_range.mpr (h.bound _ (hj i) x hx),h.size _ (hj i)⟩⟩,
      ⟨h.inner _ (hj i),fun h0 => h.finish _ (hj i) (h.start _ (hj i) h0)⟩⟩
  refine ⟨f,?_,?_⟩
  · intro i hi
    change Disjoint (A (j i)) (A (j (i+1)))
    rw [show j i=i from ite_eq_left hi]
    exact h.apart i hi
  · apply Subtype.ext
    apply Subtype.ext
    change A (j (2*r+1)) = A (j 0)
    simp [j]

end Strips

variable {n k d r : ℕ}

/-- Exact odd girth.  The arithmetic hypotheses say r = ceil(k/d). -/
theorem sg_odd_girth (hn : n=2*k+d) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (h₁ : k ≤ r*d) (h₂ : r*d < k+d) :
    ∃ f, MinimumOdd (sg n k) (2*r+1) f ∧
      ∀ i < 2*r+1, ∀ j < 2*r+1, f i = f j → i = j := by
  obtain ⟨f,hf⟩ := Strips.cycle hn hr hd h₁ h₂
  suffices h : MinimumOdd (sg n k) (2*r+1) f from ⟨f,h,h.injective⟩
  refine ⟨by omega,hf,?_⟩
  intro m hm g hg
  have em : m = 2*(m/2)+1 := by omega
  let s := m/2
  have he : m=2*s+1 := em
  rw [he] at hg
  have b := odd_bound (t := s) (U := range n) (k := k) (d := d)
    (by rw [card_range,hn]) (fun i => (g i).val) hg.1 (congrArg Subtype.val hg.2)
  by_contra! h
  have le : s+1 ≤ r := by omega
  have c := Nat.mul_le_mul_right d le
  rw [Nat.succ_mul] at c
  omega

/-- For a deficit at most one, some orientation alternates on
    every shortest odd cycle, in every cyclic reading. -/
theorem sg_alternating (hn : n=2*k+d) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (h₁ : k ≤ r*d) (h₂ : r*d < k+d) (he : r*d ≤ k+1) :
    ∃ R, Orientation (sg n k) R ∧ ∀ m f, MinimumOdd (sg n k) m f →
      Targets.Alternates R m f := by
  have pos : 1 ≤ k := by
    have : d ≤ r*d := by simpa using Nat.mul_le_mul_right d hr
    omega
  obtain ⟨R,ho,hb⟩ := sg_positive hn hr pos he
  obtain ⟨g,hg,_⟩ := sg_odd_girth hn hr hd h₁ h₂
  refine ⟨R,ho,?_⟩
  intro m f hf
  have e : m = 2*r+1 := le_antisymm (hf.2.2 _ hg.1 g hg.2.1)
    (hg.2.2 _ hf.1 f hf.2.1)
  subst m
  exact (Targets.no_bad_iff ho hr).mp hb f hf.2.1.2 hf.2.1.1

#print axioms sg_odd_girth
#print axioms sg_alternating
end Shortest

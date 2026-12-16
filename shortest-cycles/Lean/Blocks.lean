import CapBase

/-! Moving three disjoint blocks one at a time. -/
open Finset
namespace Caps
variable {α : Type*} [DecidableEq α] {L P Q T : Finset α} {b : ℕ}

def Blocks (L : Finset α) (b : ℕ) (P Q T : Finset α) : Prop :=
  P ∈ L.powersetCard b ∧ Q ∈ L.powersetCard b ∧ T ∈ L.powersetCard b ∧
  Disjoint P Q ∧ Disjoint P T ∧ Disjoint Q T

omit [DecidableEq α] in
theorem Blocks.rot (h : Blocks L b P Q T) : Blocks L b Q T P := by
  obtain ⟨p,q,t,a,c,d⟩ := h
  exact ⟨q,t,p,d,a.symm,c.symm⟩

omit [DecidableEq α] in
theorem Blocks.swap (h : Blocks L b P Q T) : Blocks L b Q P T := by
  obtain ⟨p,q,t,a,c,d⟩ := h
  exact ⟨q,p,t,a.symm,d,c⟩

theorem spare {A : Finset α} (hc : 5*b ≤ L.card) (h : Blocks L b P Q T)
    (ha : A ∈ L.powersetCard b) :
    ∃ E, E ∈ (L \ (P ∪ Q ∪ T)).powersetCard b ∧ Disjoint E A ∧ Blocks L b E Q T := by
  obtain ⟨p,q,t,-,-,qt⟩ := h
  have bound : b ≤ (L \ (P ∪ Q ∪ T ∪ A)).card := by
    have p' := (mem_powersetCard.mp p).2
    have q' := (mem_powersetCard.mp q).2
    have t' := (mem_powersetCard.mp t).2
    have a' := (mem_powersetCard.mp ha).2
    have h₁ := card_union_le P Q
    have h₂ := card_union_le (P ∪ Q) T
    have h₃ := card_union_le (P ∪ Q ∪ T) A
    have h₄ := card_le_card (inter_subset_left (s₁:=P ∪ Q ∪ T ∪ A) (s₂:=L))
    rw [card_sdiff]
    omega
  obtain ⟨E,es,ec⟩ := exists_subset_card_eq bound
  obtain ⟨el,ed⟩ := subset_sdiff.mp es
  obtain ⟨epqt,ea⟩ := disjoint_union_right.mp ed
  obtain ⟨epq,et⟩ := disjoint_union_right.mp epqt
  exact ⟨E,mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨el,epqt⟩,ec⟩,ea,
    mem_powersetCard.mpr ⟨el,ec⟩,q,t,(disjoint_union_right.mp epq).2,et,qt⟩

theorem spread {F : Finset α → Finset α → Finset α → Prop}
    (hc : 5*b ≤ L.card)
    (swap : ∀ P Q T, F P Q T → F Q P T)
    (rot : ∀ P Q T, F P Q T → F Q T P)
    (move : ∀ P Q T E, Blocks L b P Q T → F P Q T →
      E ∈ (L \ (P ∪ Q ∪ T)).powersetCard b → F E Q T)
    {P Q T : Finset α} (h : Blocks L b P Q T) (f : F P Q T) :
    ∀ A B C, Blocks L b A B C → F A B C := by
  have put {X Y Z A : Finset α} (h : Blocks L b X Y Z) (f : F X Y Z)
      (ha : A ∈ L.powersetCard b) (ay : Disjoint A Y) (az : Disjoint A Z) :
      F A Y Z := by
    obtain ⟨E,e,ea,h'⟩ := spare hc h ha
    obtain ⟨asub,ac⟩ := mem_powersetCard.mp ha
    exact move E Y Z A h' (move _ _ _ _ h f e)
      (mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨asub, disjoint_union_right.mpr
        ⟨disjoint_union_right.mpr ⟨ea.symm,ay⟩,az⟩⟩,ac⟩)
  intro A B C h'
  obtain ⟨a,b',c,ab,ac,bc⟩ := h'
  obtain ⟨S,sm,sa,hs⟩ := spare hc h.rot a
  have fs : F S T P := move _ _ _ _ h.rot (rot _ _ _ f) sm
  obtain ⟨D,dm,da,hd⟩ := spare hc hs.rot a
  have fd : F D P S := move _ _ _ _ hs.rot (rot _ _ _ fs) dm
  have fa : F A S D := put hd.rot (rot _ _ _ fd) a sa.symm da.symm
  have ha : Blocks L b A S D := ⟨a,hs.1,hd.1,sa.symm,da.symm,
    hd.2.2.2.2.1.symm⟩
  obtain ⟨J,jm,jb,hj⟩ := spare hc ha.rot.rot b'
  have fj : F J A S := move _ _ _ _ ha.rot.rot (rot _ _ _ (rot _ _ _ fa)) jm
  have fb : F B J A := put hj.rot.rot (rot _ _ _ (rot _ _ _ fj)) b' jb.symm ab.symm
  have hb : Blocks L b B J A := ⟨b',hj.1,a,jb.symm,ab.symm,hj.2.2.2.1⟩
  have fc : F C B A := put hb.swap (swap _ _ _ fb) c bc.symm ac.symm
  exact swap _ _ _ (rot _ _ _ fc)
end Caps

import KPent
import BoundaryFrame
import KOmit

/-! Realizing the local transport rules from the absence of a Bad pattern. -/

open Finset Caps
namespace Shortest.Boundary
variable {α : Type*} [LinearOrder α] {L U V P Q T E A B W S Z : Finset α}
  {b k d : ℕ} {i j : α} {R : Vertex U k → Vertex U k → Prop}

local macro "frules" : tactic =>
  `(tactic| (simp only [Finset.disjoint_left, Finset.subset_iff, Finset.mem_union,
    Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton,
    Finset.mem_erase] at *; grind only))


omit [LinearOrder α] in
def raw (R : Vertex U k → Vertex U k → Prop) (A B : Finset α) : Prop :=
  ∃ X Y : Vertex U k, X.val = A ∧ Y.val = B ∧ R X Y

omit [LinearOrder α] in
theorem raw_iff (ha : A ∈ U.powersetCard k) (hb : B ∈ U.powersetCard k) :
    raw R A B ↔ R ⟨A,ha⟩ ⟨B,hb⟩ := by
  constructor
  · rintro ⟨⟨_,_⟩,⟨_,_⟩,rfl,rfl,h⟩
    exact h
  · exact fun h => ⟨⟨A,ha⟩,⟨B,hb⟩,rfl,rfl,h⟩

omit [LinearOrder α] in
private theorem promote (hs : L ⊆ U) (hk : k = 2*b+1)
    (ha : A ∈ L.powersetCard (2*b+1)) : A ∈ U.powersetCard k := by
  obtain ⟨al,ca⟩ := mem_powersetCard.mp ha
  exact mem_powersetCard.mpr ⟨al.trans hs,ca.trans hk.symm⟩

private theorem promote_insert (hs : L ⊆ U) (hk : k = 2*b+1)
    (hi : i ∈ U) (ni : i ∉ L) (ha : A ∈ L.powersetCard (2*b)) :
    insert i A ∈ U.powersetCard k := by
  obtain ⟨al,ca⟩ := mem_powersetCard.mp ha
  refine mem_powersetCard.mpr ⟨insert_subset hi (al.trans hs),?_⟩
  rw [card_insert_of_notMem (fun e => ni (al e)),ca,hk]

theorem realize (ho : Orientation (kg U k) R) (hn : ∀ p, ¬ Targets.Bad (kg U k) R 2 p p)
    (hk : k = 2*b+1) (hl : L.card = 5*b+1) (hL : insert i (insert j L) = U)
    (ni : i ∉ L) (nj : j ∉ L) (ij : i ≠ j) :
    Arena L b (raw R) i j := by
  have ls : L ⊆ U := by rw [← hL]; frules
  have iu : i ∈ U := by rw [← hL]; exact mem_insert_self _ _
  have ju : j ∈ U := by rw [← hL]; exact mem_insert_of_mem (mem_insert_self _ _)
  refine ⟨hl,ni,nj,ij,?_,?_,?_⟩
  · intro A B ha hb ab
    have a := promote ls hk ha
    have b := promote ls hk hb
    rw [raw_iff a b, raw_iff b a]
    exact ⟨ho.asymm _ _, fun h => ((ho.cover ⟨A,a⟩ ⟨B,b⟩).mp ab).resolve_right h⟩
  · intro W A X Z B hw hx ha hz hb wa ax xz zb bw hm
    have w := promote ls hk hw
    have x := promote ls hk hx
    rw [hL,← hk] at ha hz hb
    rw [raw_iff ha w,raw_iff hb w] at hm
    rw [raw_iff ha x,raw_iff ha w,raw_iff hz x]
    exact pentagon_edge (B:=⟨B,hb⟩) ho hn wa ax xz zb bw hm
  · intro W A S Z B p hw ha hz hb hs wa zb bw sa sz ha' hz'
    have a := promote ls hk ha
    have z := promote ls hk hz
    have b := promote ls hk hb
    have x := promote_insert ls hk iu ni hs
    have y := promote_insert ls hk ju nj hs
    rw [hL,← hk] at hw
    unfold Hue at ha' hz'
    rw [raw_iff x a,raw_iff y a] at ha'
    rw [raw_iff x z,raw_iff y z] at hz'
    rw [raw_iff hw a,raw_iff hw b,raw_iff z b]
    have aL := (mem_powersetCard.mp ha).1
    have zL := (mem_powersetCard.mp hz).1
    by_cases hp : p
    · have ya : kg U k ⟨insert j S,y⟩ ⟨A,a⟩ :=
        disjoint_insert_left.mpr ⟨fun f => nj (aL f),sa⟩
      have yz : kg U k ⟨insert j S,y⟩ ⟨Z,z⟩ :=
        disjoint_insert_left.mpr ⟨fun f => nj (zL f),sz⟩
      exact pentagon_pair ho hn wa zb bw (ha'.1.mpr hp) (hz'.1.mpr hp)
        (((ho.cover _ _).mp ya).resolve_left (fun h => ha'.2.mp h hp))
        (((ho.cover _ _).mp yz).resolve_left (fun h => hz'.2.mp h hp))
    · have xa : kg U k ⟨insert i S,x⟩ ⟨A,a⟩ :=
        disjoint_insert_left.mpr ⟨fun f => ni (aL f),sa⟩
      have xz : kg U k ⟨insert i S,x⟩ ⟨Z,z⟩ :=
        disjoint_insert_left.mpr ⟨fun f => ni (zL f),sz⟩
      exact pentagon_pair ho hn wa zb bw (ha'.2.mpr hp) (hz'.2.mpr hp)
        (((ho.cover _ _).mp xa).resolve_left (fun h => hp (ha'.1.mp h)))
        (((ho.cover _ _).mp xz).resolve_left (fun h => hp (hz'.1.mp h)))

private theorem raw_c (hu : U.card = 2*k+d) {H : Vertex U k}
    (hV : V = U \ H.val) {Y : Finset α}
    (hy : Y ∈ V.powersetCard d) (e : V \ Y = A) :
    raw R A H.val ↔ c R H Y = true := by
  obtain ⟨X,hx,_,cx⟩ := omission (R:=R) hu hV hy
  rw [← e,← hx,raw_iff X.property H.property]
  exact cx.symm

theorem first_hue (hu : U.card = 2*k+d) {H : Vertex U k}
    (hV : V = U \ H.val) (hd : d ≥ 1) (hp : P ∈ V.powersetCard (d-1))
    (hi : i ∈ V \ P) (hj : j ∈ V \ P)
    (ei : V \ insert i P = insert j S) (ej : V \ insert j P = insert i S)
    (mix : Mixed (c R H) P i j) :
    Hue (raw R) i j S H.val (c R H (insert j P) = true) := by
  obtain ⟨ps,pc⟩ := mem_powersetCard.mp hp
  obtain ⟨vi,ip⟩ := mem_sdiff.mp hi
  obtain ⟨vj,jp⟩ := mem_sdiff.mp hj
  have ti : insert i P ∈ V.powersetCard d :=
    mem_powersetCard.mpr ⟨insert_subset vi ps,by rw [card_insert_of_notMem ip,pc]; omega⟩
  have tj : insert j P ∈ V.powersetCard d :=
    mem_powersetCard.mpr ⟨insert_subset vj ps,by rw [card_insert_of_notMem jp,pc]; omega⟩
  unfold Hue
  rw [raw_c hu hV tj ej,raw_c hu hV ti ei]
  unfold Mixed at mix
  grind only

end Shortest.Boundary

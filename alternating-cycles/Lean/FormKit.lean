import OddBase

/-!
# Increasing the alphabet by two letters

Here we construct the substitution kit for the transition from
an alphabet of size 2m+1 to one of size 2m+3. No finite search is needed.
-/

namespace OddCycle
namespace Gate

variable {m d : Nat} {P Q : Rows} {u v : Word}

def front (f : Word → Nat) (R : Rows) : Rows := R.map fun w => f w :: w

theorem front_mem {f : Word → Nat} {w : Word} :
    w ∈ front f P ↔ ∃ y ∈ P, f y :: y = w :=
  List.mem_map

theorem valid_front {a : Nat} (ha : Good m a) (hv : Valid m d v) :
    Valid m (d+1) (a :: v) := by
  refine ⟨by simp [hv.1], ?_⟩
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hh
  · exact ha
  · exact hv.2 b hh

theorem front_code (hp : Code m d P) (f : Word → Nat)
    (hf : ∀ w ∈ P, Good m (f w)) : Code m (d+1) (front f P) := by
  constructor
  · intro w hw
    obtain ⟨y, hy, rfl⟩ := front_mem.mp hw
    exact valid_front (hf y hy) (hp.1 y hy)
  · apply List.pairwise_map.mpr
    apply hp.2.imp
    intro a b h
    rw [Hits]
    exact Or.inr h

theorem join (hp : Code m d P) (hq : Code m d Q)
    (h : ∀ a ∈ P, ∀ b ∈ Q, Hits m a b) : Code m d (P ++ Q) := by
  refine ⟨?_, List.pairwise_append.mpr ⟨hp.2, hq.2, h⟩⟩
  intro w hw
  rcases List.mem_append.mp hw with ha | hb
  · exact hp.1 w ha
  · exact hq.1 w hb

theorem mass_cons (w : Word) (P : Rows) (t : Nat) :
    mass t (w :: P) = wt t w + mass t P := by
  simp [mass]

theorem front_mass (f : Word → Nat) (t c : Nat)
    (hf : ∀ w ∈ P, (if f w % 2 = 0 then t else 1) = c) :
    mass t (front f P) = c * mass t P := by
  induction P with
  | nil => simp [front, mass]
  | cons w P ih =>
    change mass t ((f w :: w) :: front f P) = _
    rw [mass_cons, mass_cons, wt, hf w (by simp), ih (fun y hy => hf y (by simp [hy])),
      Nat.mul_add]

theorem grow_hits (h : Hits m u v) : Hits (m+1) u v ∨ (0 : Nat) ∈ u := by
  induction u generalizing v with
  | nil => simp [Hits] at h
  | cons a u ih =>
    cases v with
    | nil => simp [Hits] at h
    | cons b v =>
      rw [Hits, Arc] at h ⊢
      rcases h with (⟨rfl, _⟩ | hab) | hs
      · exact Or.inr (by simp)
      · exact Or.inl (Or.inl (Or.inr hab))
      · rcases ih hs with hx | hx
        · exact Or.inl (Or.inr hx)
        · exact Or.inr (by simp [hx])

theorem grow_code (hp : Code m d P) : Code (m+1) d P := by
  constructor
  · intro w hw
    obtain ⟨he, hh⟩ := hp.1 w hw
    refine ⟨he, fun a ha => ?_⟩
    have hg := hh a ha
    unfold Good at hg ⊢
    omega
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    exact (grow_hits (List.pairwise_iff_getElem.mp hp.2 i j hi hj hij)).resolve_right
      (fun hz => Nat.lt_irrefl 0 ((hp.1 _ (List.getElem_mem hi)).2 _ hz).1)

def top (m d : Nat) : Word := List.replicate d (2*m+1)

theorem top_valid : Valid (m+1) d (top m d) := by
  refine ⟨by simp [top], fun a h => ?_⟩
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
  unfold Good
  omega

theorem top_wt (t m d : Nat) : wt t (top m d) = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change wt t (List.replicate _ _) = _
    rw [List.replicate_succ, wt]
    rw [ite_eq_right (by omega : ¬ (2*m+1)%2 = 0), Nat.one_mul]
    exact ih

theorem top_hits (hv : v.length = d) {a : Nat} (ha : a ∈ v)
    (he : Arc (m+1) (2*m+1) a) : Hits (m+1) (top m d) v := by
  subst d
  induction v with
  | nil => simp at ha
  | cons b v ih =>
    simp only [top, List.length_cons, List.replicate_succ, Hits]
    rcases List.mem_cons.mp ha with rfl | h
    · exact Or.inl he
    · exact Or.inr (ih h)

/-- The binary box on the two new letters, in increasing order. -/
def box (m : Nat) : Nat → Rows
  | 0 => [[]]
  | n+1 => front (fun _ => 2*m+1) (box m n) ++ front (fun _ => 2*m+2) (box m n)

theorem box_code (m d : Nat) : Code (m+1) d (box m d) := by
  induction d with
  | zero => simp [Code, box, Valid]
  | succ d ih =>
    rw [box]
    refine join (front_code ih _ ?_) (front_code ih _ ?_) ?_
    · intro w _
      unfold Good
      omega
    · intro w _
      unfold Good
      omega
    · intro a ha b hb
      obtain ⟨u, _, rfl⟩ := front_mem.mp ha
      obtain ⟨v, _, rfl⟩ := front_mem.mp hb
      rw [Hits]
      left
      unfold Arc
      omega

theorem box_mass (m d t : Nat) : mass t (box m d) = (1+t)^d := by
  induction d with
  | zero => simp [box, mass, wt]
  | succ d ih =>
    rw [box, mass_append, front_mass _ t 1 (by intro w _; split <;> omega),
      front_mass _ t t (by intro w _; split <;> omega), ih, Nat.pow_succ]
    rw [Nat.mul_comm ((1+t)^d), Nat.add_mul]

theorem box_exists {m d : Nat} :
    ∃ R : Rows, box m d = top m d :: R ∧ ∀ w ∈ R, 2*m+2 ∈ w := by
  induction d with
  | zero => exact ⟨[], rfl, by simp⟩
  | succ d ih =>
    obtain ⟨R, hr, he⟩ := ih
    refine ⟨front (fun _ => 2*m+1) R ++ front (fun _ => 2*m+2) (box m d), ?_, ?_⟩
    · rw [box]
      rw [hr]
      simp [top, front, List.replicate_succ]
    · intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨y, hy, rfl⟩ := front_mem.mp hw
        exact List.mem_cons.mpr (Or.inr (he y hy))
      · obtain ⟨y, _, rfl⟩ := front_mem.mp hw
        exact List.mem_cons.mpr (Or.inl rfl)

/-- All noninitial members of the box have an incoming arc from
its first member and contain a new maximum letter. -/
structure Stock (m d : Nat) (R : Rows) : Prop where
  code : Code (m+1) d R
  hit : ∀ w ∈ R, Hits (m+1) (top m d) w
  mark : ∀ w ∈ R, 2*m+2 ∈ w
  weight : ∀ t, 1 + mass t R = (1+t)^d

theorem stock (m d : Nat) : ∃ R, Stock m d R := by
  obtain ⟨R, hr, he⟩ := box_exists (m:=m) (d:=d)
  have hc := box_code m d
  rw [hr] at hc
  refine ⟨R, ⟨fun w hw => hc.1 w (List.mem_cons.mpr (Or.inr hw)),
    (List.pairwise_cons.mp hc.2).2⟩, (List.pairwise_cons.mp hc.2).1, he, ?_⟩
  intro t
  have hh := box_mass m d t
  rwa [hr, mass_cons, top_wt] at hh

/- The extra coordinate is placed first. In each sink list, the
first sublist puts an odd letter in front of a box tail. The second
puts a sink letter in front of either the whole box or the old family.
For the endpoint we choose the new sink exactly when the remaining
word has the old endpoint and hence already receives an arc. -/
def first (m b : Nat) : Nat := if b = 2*m then 2*m+1 else b-1

def last (m b : Nat) (w : Word) : Nat :=
  if b = 2*m ∧ 2*m ∈ w then 2*m+2 else b

def old (m d : Nat) (P : Rows) (b : Nat) : Rows :=
  if b = 2*m then P else box m d

def side (m d : Nat) (P R : Rows) (b : Nat) : Rows :=
  front (fun _ => first m b) R ++ front (last m b) (old m d P b)

def sub (m d : Nat) (P R : Rows) (a : Nat) : Rows :=
  if a % 2 = 0 then side m d P R a else [a :: top m d]

theorem old_code (hp : Family m d P) (b : Nat) :
    Code (m+1) d (old m d P b) := by
  unfold old
  split
  · exact grow_code hp.code
  · exact box_code m d

theorem old_weight (hp : Family m d P) (b t : Nat) :
    mass t (old m d P b) = (1+t)^d := by
  unfold old
  split
  · exact hp.weight t
  · exact box_mass m d t

variable {R : Rows}

theorem sub_code (hp : Family m d P) (hr : Stock m d R)
    (a : Nat) (ha : Good m a) : Code (m+1) (d+1) (sub m d P R a) := by
  unfold sub
  unfold Good at ha
  split
  · unfold side
    refine join (front_code hr.code _ ?_) (front_code (old_code hp a) _ ?_) ?_
    · intro w _
      unfold first Good
      split <;> omega
    · intro w _
      unfold last Good
      split <;> omega
    · intro x hx y hy
      obtain ⟨v, _, rfl⟩ := front_mem.mp hx
      obtain ⟨w, _, rfl⟩ := front_mem.mp hy
      rw [Hits]
      left
      unfold Arc first last
      split <;> split <;> omega
  · refine ⟨?_, by simp⟩
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact valid_front (by unfold Good; omega) top_valid

/-- The old positive arcs lift to complete directed rectangles. -/
theorem sub_arcs (hp : Family m d P) (hr : Stock m d R)
    (a b : Nat) (ha : Good m a) (hb : Good m b) (hab : Arc m a b) :
    ∀ x ∈ sub m d P R a, ∀ y ∈ sub m d P R b, Hits (m+1) x y := by
  unfold Good at ha hb
  unfold Arc at hab
  have ha' : ¬ a % 2 = 0 := by omega
  have hb' : b % 2 = 0 := by omega
  rw [sub, ite_eq_right ha', sub, ite_eq_left hb', side]
  intro x hx y hy
  obtain rfl := List.mem_singleton.mp hx
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨w, hw, rfl⟩ := front_mem.mp hy
    rw [Hits]
    exact Or.inr (hr.hit w hw)
  · obtain ⟨w, hw, rfl⟩ := front_mem.mp hy
    rw [Hits]
    unfold last
    split
    · next h =>
      exact Or.inr (top_hits ((old_code hp b).1 w hw).1 h.2 (by unfold Arc; omega))
    · left
      unfold Arc
      omega

theorem sub_mark (hp : Family m d P) (hr : Stock m d R)
    (a : Nat) (ha : Good m a) (h : Mark m a) :
    ∀ w ∈ sub m d P R a, Marked (m+1) w := by
  rcases h with rfl | rfl
  · intro w hw
    rw [sub, ite_eq_right (by decide : ¬ 1 % 2 = 0)] at hw
    obtain rfl := List.mem_singleton.mp hw
    exact ⟨1, by simp, Or.inl rfl⟩
  · intro w hw
    rw [sub, ite_eq_left (by omega : 2*m%2 = 0), side] at hw
    rcases List.mem_append.mp hw with hh | hh
    · obtain ⟨v, hv, rfl⟩ := front_mem.mp hh
      exact ⟨2*m+2, List.mem_cons.mpr (Or.inr (hr.mark v hv)), Or.inr (by omega)⟩
    · obtain ⟨v, hv, rfl⟩ := front_mem.mp hh
      rw [old, ite_eq_left rfl] at hv
      by_cases he : 2*m ∈ v
      · exact ⟨2*m+2, List.mem_cons.mpr (Or.inl (by simp [last, he])), Or.inr (by omega)⟩
      · obtain ⟨a, h', h''⟩ := hp.marked v hv
        rcases h'' with h'' | rfl
        · exact ⟨a, List.mem_cons.mpr (Or.inr h'), Or.inl h''⟩
        · contradiction

theorem sub_weight (hp : Family m d P) (hr : Stock m d R)
    (a : Nat) (ha : Good m a) (t : Nat) :
    mass t (sub m d P R a) = if a % 2 = 0 then (1+t)^(d+1) - 1 else 1 := by
  unfold Good at ha
  unfold sub
  split
  · rw [side, mass_append, front_mass _ t 1 (by
        intro w _
        unfold first
        split <;> split <;> omega),
      front_mass _ t t (by
        intro w _
        unfold last
        split <;> first | rfl | (split <;> omega)),
      old_weight hp a t, Nat.one_mul, Nat.pow_succ, Nat.mul_comm _ (1+t),
      Nat.add_mul, Nat.one_mul]
    have := hr.weight t
    omega
  · rw [mass_cons, wt, top_wt]
    simp [mass, *]

end Gate

/-- A positive marked family on the previous cycle provides a kit
for the next cycle. -/
theorem makeKit {m d : Nat} {P : Rows} (_hm : 0 < m) (hP : Family m d P) :
    ∃ S, Kit m (d+1) S := by
  obtain ⟨R, hr⟩ := Gate.stock m d
  exact ⟨Gate.sub m d P R, Gate.sub_code hP hr, Gate.sub_arcs hP hr,
    Gate.sub_mark hP hr, Gate.sub_weight hP hr⟩

#print axioms makeKit

end OddCycle

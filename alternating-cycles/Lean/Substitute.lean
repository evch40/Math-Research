import FormKit

/-!
# Substitution, amplification, and the strict improvement in every odd length

An ordered substitution sends each letter to a list of words. A rectangle
condition preserves every directed transition, independently of the choices
in those lists. The mass identity records all choices without enumerating
the masks or the resulting words.
-/

namespace OddCycle
namespace Substitution

variable {m d e k : Nat} {u v x y : Word} {P Q : Rows} {S : Nat → Rows}

theorem left (h : Hits m u v) (x y : Word) : Hits m (u ++ x) (v ++ y) := by
  induction u generalizing v with
  | nil => cases v <;> simp [Hits] at h
  | cons a u ih =>
    cases v with
    | nil => simp [Hits] at h
    | cons b v =>
      rw [Hits] at h
      rw [List.cons_append, List.cons_append, Hits]
      exact h.imp_right (fun h' => ih h')

theorem right (h : Hits m x y) (hLen : u.length = v.length) :
    Hits m (u ++ x) (v ++ y) := by
  induction u generalizing v with
  | nil =>
    have hv : v = [] := List.eq_nil_of_length_eq_zero hLen.symm
    simpa [hv] using h
  | cons a u ih =>
    cases v with
    | nil => simp at hLen
    | cons b v =>
      rw [List.cons_append, List.cons_append, Hits]
      exact Or.inr (ih (by simpa using hLen))

def cart (P Q : Rows) : Rows :=
  P.flatMap fun u => Q.map fun v => u ++ v

theorem of_cart (h : x ∈ cart P Q) : ∃ u ∈ P, ∃ v ∈ Q, x = u ++ v := by
  obtain ⟨u, hu, h⟩ := List.mem_flatMap.mp h
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
  exact ⟨u, hu, v, hv, rfl⟩

theorem cart_order (hp : P.Pairwise (Hits m)) (hq : Q.Pairwise (Hits m)) :
    (cart P Q).Pairwise (Hits m) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro u _
    exact List.pairwise_map.mpr (hq.imp fun h => right h rfl)
  · refine hp.imp ?_
    intro u v h x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    exact left h a b

theorem cart_code (hp : Code m d P) (hq : Code m e Q) :
    Code m (d + e) (cart P Q) := by
  refine ⟨?_, cart_order hp.2 hq.2⟩
  intro w hw
  obtain ⟨a, ha, b, hb, rfl⟩ := of_cart hw
  exact ⟨by rw [List.length_append, (hp.1 _ ha).1, (hq.1 _ hb).1],
    List.forall_mem_append.mpr ⟨(hp.1 _ ha).2, (hq.1 _ hb).2⟩⟩

theorem mass_prefix (t : Nat) (u : Word) (Q : Rows) :
    mass t (Q.map (fun v => u ++ v)) = wt t u * mass t Q := by
  induction Q with
  | nil => simp [mass]
  | cons v vs ih =>
    simp only [mass, List.map_cons, List.sum_cons, wt_append, Nat.mul_add] at ih ⊢
    rw [ih]

theorem mass_cart (t : Nat) (P Q : Rows) :
    mass t (cart P Q) = mass t P * mass t Q := by
  induction P with
  | nil => simp [cart, mass]
  | cons u us ih =>
    change mass t (Q.map (fun v => u ++ v) ++ cart us Q) = _
    rw [mass_append, mass_prefix, ih]
    simp [mass, Nat.add_mul]

/-- The ordered list obtained by independently expanding all letters. -/
def expand (S : Nat → Rows) : Word → Rows
  | [] => [[]]
  | a :: u => cart (S a) (expand S u)

theorem expanded (hk : Kit m k S) (hu : ∀ a ∈ u, Good m a) :
    Code (m+1) (k * u.length) (expand S u) := by
  induction u with
  | nil => simp [expand, Code, Valid]
  | cons a u ih =>
    obtain ⟨ha, h'⟩ := List.forall_mem_cons.mp hu
    rw [expand, List.length_cons, Nat.mul_succ, Nat.add_comm (k * u.length) k]
    exact cart_code (hk.code a ha) (ih h')

theorem rectangle (hk : Kit m k S) (hu : ∀ a ∈ u, Good m a)
    (hv : ∀ b ∈ v, Good m b) (h : Hits m u v) :
    ∀ p ∈ expand S u, ∀ q ∈ expand S v, Hits (m+1) p q := by
  induction u generalizing v with
  | nil => cases v <;> simp [Hits] at h
  | cons a u ih =>
    cases v with
    | nil => simp [Hits] at h
    | cons b v =>
      obtain ⟨ha, hu⟩ := List.forall_mem_cons.mp hu
      obtain ⟨hb, hv⟩ := List.forall_mem_cons.mp hv
      intro p hp q hq
      obtain ⟨x, hx, r, hr, rfl⟩ := of_cart hp
      obtain ⟨y, hy, s, hs, rfl⟩ := of_cart hq
      rw [Hits] at h
      cases h with
      | inl hab => exact left (hk.arcs a b ha hb hab x hx y hy) r s
      | inr huv =>
        have ex := ((hk.code a ha).1 _ hx).1
        have ey := ((hk.code b hb).1 _ hy).1
        exact right (ih hu hv huv r hr s hs) (ex.trans ey.symm)

theorem exposed (hk : Kit m k S) (hu : ∀ a ∈ u, Good m a) (h : Marked m u) :
    ∀ p ∈ expand S u, Marked (m+1) p := by
  induction u with
  | nil => simp [Marked] at h
  | cons a u ih =>
    obtain ⟨ha, hu⟩ := List.forall_mem_cons.mp hu
    intro p hp
    obtain ⟨x, hx, r, hr, rfl⟩ := of_cart hp
    obtain ⟨b, hb, hm⟩ := h
    rcases List.mem_cons.mp hb with rfl | hb
    · obtain ⟨b, hb, hm⟩ := hk.marked b ha hm x hx
      exact ⟨b, List.mem_append.mpr (Or.inl hb), hm⟩
    · obtain ⟨c, hc, hm⟩ := ih hu ⟨b, hb, hm⟩ r hr
      exact ⟨c, List.mem_append.mpr (Or.inr hc), hm⟩

theorem mass_expand (hk : Kit m k S) (hu : ∀ a ∈ u, Good m a) (t : Nat) :
    mass t (expand S u) = wt ((1+t)^k - 1) u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨ha, hu⟩ := List.forall_mem_cons.mp hu
    rw [expand, mass_cart, hk.weight a ha t, ih hu, wt]

theorem substitution_mass (hk : Kit m k S) (hp : ∀ u ∈ P, Valid m d u) (t : Nat) :
    mass t (P.flatMap (expand S)) = mass ((1+t)^k - 1) P := by
  induction P with
  | nil => rfl
  | cons u P ih =>
    obtain ⟨hu, hp⟩ := List.forall_mem_cons.mp hp
    rw [List.flatMap_cons, mass_append, mass_expand hk hu.2, ih hp]
    simp [mass]

theorem substitute (hp : Family m d P) (hk : Kit m k S) :
    Family (m+1) (d * k) (P.flatMap (expand S)) := by
  have h (u : Word) (hu : u ∈ P) : Code (m+1) (d * k) (expand S u) := by
    have hh := expanded hk (hp.code.1 _ hu).2
    rwa [(hp.code.1 _ hu).1, Nat.mul_comm] at hh
  constructor
  · constructor
    · intro x hx
      obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hx
      exact (h u hu).1 x hx
    · exact List.pairwise_flatMap.mpr ⟨fun u hu => (h u hu).2,
        hp.code.2.imp_of_mem fun hu hv huv =>
          rectangle hk (hp.code.1 _ hu).2 (hp.code.1 _ hv).2 huv⟩
  · intro x hx
    obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hx
    exact exposed hk (hp.code.1 _ hu).2 (hp.marked _ hu) x hx
  · intro t
    have hi : 1 ≤ (1+t)^k := Nat.pow_pos (by omega)
    rw [substitution_mass hk hp.code.1, hp.weight, Nat.add_sub_of_le hi,
      Nat.mul_comm d k, Nat.pow_mul]

theorem start : Family 1 1 [[1], [2]] := by
  constructor
  · simp [Code, Valid, Hits, Good, Arc]
  · simp [Marked, Mark]
  · intro t
    simp [mass, wt]

theorem wt_one (w : Word) : wt 1 w = 1 := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [wt, ih]

theorem mass_one (P : Rows) : mass 1 P = P.length := by
  induction P with
  | nil => rfl
  | cons w P ih =>
    simp only [mass, List.map_cons, List.sum_cons, wt_one, List.length_cons] at ih ⊢
    rw [ih, Nat.add_comm]

theorem origin (u : Word) (h : Marked m u) :
    Hits m (List.replicate u.length 0) u := by
  induction u with
  | nil => simp [Marked] at h
  | cons a u ih =>
    rw [List.length_cons, List.replicate_succ, Hits]
    obtain ⟨b, hb, ht⟩ := h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Or.inl (Or.inl ⟨rfl, ht⟩)
    · exact Or.inr (ih ⟨b, hb, ht⟩)

end Substitution

/-- A transitive clique in the directed OR power. This definition includes
the zero vertex, which is not in the positive-letter induction hypothesis. -/
def Ordered (m d : Nat) (P : Rows) : Prop :=
  (∀ w ∈ P, w.length = d ∧ ∀ a ∈ w, a ≤ 2*m) ∧ P.Pairwise (Hits m)

/-- The value at 0 is unused. Positive indices give 1, 2, 6, 42, 1806, … -/
def dim : Nat → Nat
  | 0 => 1
  | 1 => 1
  | m+2 => dim (m+1) * (dim (m+1) + 1)

theorem dim_pos (m : Nat) : 0 < dim m := by
  induction m with
  | zero => decide
  | succ m ih =>
    cases m with
    | zero => decide
    | succ m => exact Nat.mul_pos ih (Nat.succ_pos _)

theorem exists_family (m : Nat) (hm : 0 < m) : ∃ P : Rows, Family m (dim m) P := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact ⟨_, Substitution.start⟩
    | succ m =>
      obtain ⟨P, hp⟩ := ih (by omega)
      obtain ⟨S, hs⟩ := makeKit (by omega) hp
      exact ⟨_, Substitution.substitute hp hs⟩

/-- Every alternating odd cycle beats the binary count at a finite length. -/
theorem all_odd (m : Nat) (hm : 0 < m) :
    ∃ P : Rows, Ordered m (dim m) P ∧ P.length = 2 ^ dim m + 1 := by
  obtain ⟨P, hp⟩ := exists_family m hm
  refine ⟨List.replicate (dim m) 0 :: P, ⟨?_, ?_⟩, ?_⟩
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · simp
    obtain ⟨hl, hg⟩ := hp.code.1 _ hw
    exact ⟨hl, fun a ha => (hg a ha).2⟩
  · apply List.pairwise_cons.mpr
    refine ⟨?_, hp.code.2⟩
    intro w hw
    have e := (hp.code.1 _ hw).1
    have h := Substitution.origin w (hp.marked w hw)
    rwa [e] at h
  · rw [List.length_cons, ← Substitution.mass_one P, hp.weight]

#print axioms Substitution.substitute
#print axioms exists_family
#print axioms all_odd

end OddCycle


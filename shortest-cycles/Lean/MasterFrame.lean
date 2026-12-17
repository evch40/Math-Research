import MasterColumns

/-! ## Frames for cyclic row words

The end data are only upper bounds on the two end columns.
Thus deleting entries of a column need not change its interface.
-/
namespace Shortest.Tel.Master.Legal

open scoped Classical

variable {h : ℕ} {W V : Word} {l r l' r' n n' : ℤ} {u u' : ℕ → ℤ}

def same (h : ℕ) (x y : ℤ) : Prop :=
  x=y ∨ x=y+G h ∨ x=y-G h ∨ x=y+2*G h ∨ x=y-2*G h

def Step (h : ℕ) (x y : ℤ) : Prop := same h x (y+1) ∨ same h y (x+1)

theorem same_hit {j : ℕ} {x y : ℤ} (s : same h x y) : hit h j x ↔ hit h j y := by
  have step := hit_period h j
  rcases s with e|e|e|e|e
  · rw [e]
  · rw [e,step]
  · rw [← step x,show x+G h=y by omega]
  · rw [show x=y+G h+G h by omega,step,step]
  · rw [← step x,← step (x+G h),show x+G h+G h=y by omega]

theorem no_hit {j : ℕ} (s : Step h r l) (a : hit h j r) (b : hit h j l) : False := by
  rcases s with e|e
  · exact conflict b ((same_hit e).mp a)
  · exact conflict a ((same_hit e).mp b)

def Apart (h a b : ℕ) : Prop :=
  ∀ j < gir h, a.testBit j = true → b.testBit j = false

structure Frame (h : ℕ) (W : Word) (l r n : ℤ) (u : ℕ → ℤ) : Prop where
  ne : W ≠ []
  len : (W.length : ℤ) = n
  mass : ∀ j < gir h, ((W.countP fun a => a.testBit j) : ℤ) = u j
  indep : ∀ a ∈ W, ∀ j < gir h, a.testBit j = true → a.testBit ((j+1)%gir h) = false
  chain : W.IsChain (Apart h)
  first : ∀ a ∈ W.head?, ∀ j < gir h, a.testBit j = true → hit h j l
  last : ∀ a ∈ W.getLast?, ∀ j < gir h, a.testBit j = true → hit h j r

theorem Frame.cat (A : Frame h W l r n u) (B : Frame h V l' r' n' u') (s : Step h r l') :
    Frame h (W ++ V) l r' (n+n') (fun j => u j + u' j) := by
  refine ⟨by simp [A.ne], ?_, ?_, ?_, A.chain.append B.chain ?_, ?_, ?_⟩
  · rw [List.length_append,Int.natCast_add,A.len,B.len]
  · intro j hj
    rw [List.countP_append,Int.natCast_add,A.mass j hj,B.mass j hj]
  · intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact A.indep a ha
    · exact B.indep a ha
  · intro a ha b hb j hj h1
    exact Bool.eq_false_iff.mpr fun h2 => no_hit s (A.last a ha j hj h1) (B.first b hb j hj h2)
  · rw [List.head?_append]
    have he : W.head? ≠ none := mt List.head?_eq_none_iff.mp A.ne
    have e : W.head?.or V.head? = W.head? := by
      cases hh : W.head?
      · contradiction
      · rfl
    rw [e]; exact A.first
  · rw [List.getLast?_append]
    have he : V.getLast? ≠ none := mt List.getLast?_eq_none_iff.mp B.ne
    have e : V.getLast?.or W.getLast? = V.getLast? := by
      cases hh : V.getLast?
      · contradiction
      · rfl
    rw [e]; exact B.last

theorem Frame.rev (A : Frame h W l r n u) : Frame h W.reverse r l n u := by
  refine ⟨by simpa using A.ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_reverse,A.len]
  · intro j hj; rw [List.countP_reverse,A.mass j hj]
  · intro a ha; exact A.indep a (List.mem_reverse.mp ha)
  · apply List.isChain_reverse.mpr
    refine List.IsChain.imp ?_ A.chain
    intro a b ab j hj hb
    apply Bool.eq_false_iff.mpr
    intro ha
    have := ab j hj ha
    simp_all only [Bool.false_eq_true]
  · rw [List.head?_reverse]; exact A.last
  · rw [List.getLast?_reverse]; exact A.first

theorem Frame.edit (A : Frame h W l r n u) (e : n = n') (f : ∀ j < gir h, u j = u' j) :
    Frame h W l r n' u' :=
  ⟨A.ne, A.len.trans e, fun j hj => (A.mass j hj).trans (f j hj), A.indep, A.chain, A.first, A.last⟩

theorem Frame.finish {a b : ℕ} (A : Frame h W l r n u) (s : Step h r l)
    (e : n = a) (f : ∀ j < gir h, u j = b) : Valid (gir h) a b W := by
  refine ⟨Int.ofNat_inj.mp (A.len.trans e), fun j hj => Int.ofNat_inj.mp ((A.mass j hj).trans (f j hj)), A.indep, ?_⟩
  intro j hj
  rw [List.take_one,List.head?_map]
  have hL : W.head? ≠ none := mt List.head?_eq_none_iff.mp A.ne
  have hR : W.getLast? ≠ none := mt List.getLast?_eq_none_iff.mp A.ne
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hL
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hR
  rw [hx]
  simp only [Option.map_some,Option.toList_some]
  refine List.IsChain.append ?_ (List.isChain_singleton _) ?_
  · rw [List.isChain_map]
    exact A.chain.imp fun ⦃_ _⦄ per => per j hj
  · rw [List.getLast?_map,hy]
    simp only [Option.map_some,List.head?_cons,Option.mem_def,Option.some.injEq]
    rintro _ rfl _ rfl h1
    exact Bool.eq_false_iff.mpr fun h2 => no_hit s (A.last y hy j hj h1) (A.first x hx j hj h2)

noncomputable def weight (h : ℕ) (q : ℤ) (ds : List ℤ) (j : ℕ) : ℤ :=
  if (mask h q ds).testBit j = true then 1 else 0

theorem Frame.point (q : ℤ) (ds : List ℤ) (p : ℤ)
    (H : ∀ j < gir h, (mask h q ds).testBit j = true → hit h j p) :
    Frame h [mask h q ds] q p 1 (weight h q ds) := by
  refine ⟨by simp,by simp,?_,?_,List.isChain_singleton _,?_,?_⟩
  · intro j _
    rw [List.countP_singleton]
    unfold weight; split <;> simp
  · simp only [List.mem_singleton,forall_eq]
    exact independent h q ds
  · simp only [List.head?_cons,Option.mem_def,Option.some.injEq,forall_eq']
    exact fun j hj hj' => ((bit_mask hj q ds).mp hj').1
  · simp only [List.getLast?_singleton,Option.mem_def,Option.some.injEq,forall_eq']
    exact H

theorem basic (h : ℕ) (q : ℤ) : Frame h [mask h q []] q q 1 (fun j => occ h j q) := by
  refine (Frame.point q [] q fun j hj => (bit_empty hj q).mp).edit rfl ?_
  intro j hj
  simp only [weight,bit_empty hj,occ]

theorem fwdNat (h : ℕ) (q : ℤ) (m : ℕ) :
    Frame h ((List.range (m+1)).map fun i : ℕ => mask h (q+(i : ℤ)) [])
      q (q+m) (m+1) (fun j => K h j (q+m+1)-K h j q) := by
  induction m with
  | zero =>
    simp only [Int.natCast_zero,add_zero,zero_add]
    rw [show (List.range 1) = [0] by rfl, List.map_singleton,Int.natCast_zero,add_zero]
    refine (basic h q).edit rfl ?_
    intro j _; rw [K_step]; omega
  | succ m ih =>
    rw [List.range_succ,List.map_append,List.map_singleton,
       show q+((m+1:ℕ):ℤ)=q+m+1 by omega]
    refine (ih.cat (basic h (q+m+1)) (Or.inr (Or.inl rfl))).edit (by omega) ?_
    intro j _
    rw [K_step h j (q+m+1)]
    omega

theorem fwd (h : ℕ) (q p : ℤ) (e : q ≤ p) :
    Frame h (runF h q p) q p (p-q+1) (fun j => K h j (p+1)-K h j q) := by
  have u := fwdNat h q (p-q).toNat
  rw [show q+((p-q).toNat:ℤ) = p by omega] at u
  unfold runF
  rw [show (p-q+1).toNat = (p-q).toNat+1 by omega]
  exact u.edit (by omega) (fun _ _ => rfl)

theorem bwd (h : ℕ) (p q : ℤ) (e : q ≤ p) :
    Frame h (runB h p q) p q (p-q+1) (fun j => K h j (p+1)-K h j q) :=
  (fwd h q p e).rev

theorem Frame.repeat (A : Frame h W l r n u) (s : Step h r l) (m : ℕ) :
    Frame h (rep W (m+1)) l r ((m+1)*n) (fun j => (m+1)*u j) := by
  induction m with
  | zero => simpa [rep] using A
  | succ m ih =>
    rw [rep]
    refine (A.cat ih s).edit ?_ ?_
    · simp only [Int.natCast_succ,add_mul,one_mul]
      omega
    · intro j _
      simp only [Int.natCast_succ,add_mul,one_mul]
      omega

theorem regular (h : ℕ) :
    Frame h (runF h 0 (G h-1)) 0 (G h-1) (G h) (fun _ => h) := by
  have hp := pos h
  refine (fwd h 0 (G h-1) (by omega)).edit (by omega) ?_
  intro j _
  rw [show G h-1+1=0+G h by omega,K_period]
  omega

theorem reversePeriod (h : ℕ) (q : ℤ) :
    Frame h (runB h q (q-G h+1)) q (q-G h+1) (G h) (fun _ => h) := by
  have hp := pos h
  refine (bwd h q (q-G h+1) (by omega)).edit (by omega) ?_
  intro j _
  rw [show q-G h+1=q+1-G h by omega,K_back]
  omega

end Shortest.Tel.Master.Legal

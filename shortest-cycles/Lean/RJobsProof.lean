import RJobs

/-! ## Matching the table of affine projection tasks to the packet requests -/

namespace Shortest.Tel.Master.Ribbon

private def requests (h : ℕ) := (packets h).flatMap fun p => p.rest.map (Prod.mk p)

private def Correspond (h : ℕ) (req : Packet × Ray) (w : Job) : Prop :=
  let p := req.1
  let x := req.2
  w.tag = p.tag ∧ w.src.r = x.r ∧ w.tgt.r = p.anchor.r ∧
  ∀ i < x.len,
    i < width w.c h ∧ (w.src.digit h i).toNat = x.idx i ∧
    (w.tgt.digit h i).toNat = p.anchor.idx (if p.pool then 0 else i) ∧
    w.src.sign = cut h x.r (x.idx i) ∧
    w.tgt.sign = cut h p.anchor.r (p.anchor.idx (if p.pool then 0 else i))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 42000000 in
private theorem correspond {h : ℕ} (hh : 5 ≤ h) :
    List.Forall₂ (Correspond h) (requests h) jobs := by
  iterate 187 (refine List.Forall₂.cons ?_ ?_; rotate_left)
  exact List.Forall₂.nil
  all_goals
    refine ⟨rfl,rfl,rfl,?_⟩
    intro i hi
    simp [Ray.idx,Side.digit,Aff.eval,cut,gir,width] at hi ⊢
    repeat' apply And.intro
    all_goals first | rfl | omega | (split_ifs <;> first | rfl | omega)

private theorem lookup {h : ℕ} {xs : List (Packet × Ray)} {ys : List Job}
    (H : List.Forall₂ (Correspond h) xs ys) {x : Packet × Ray} (hx : x ∈ xs) :
    ∃ w ∈ ys, Correspond h x w := by
  induction H with
  | nil => simp at hx
  | @cons p w ps ws hp _ ih =>
    rcases List.mem_cons.mp hx with rfl|hm
    · exact ⟨w,List.mem_cons_self,hp⟩
    · obtain ⟨y,hy,e⟩ := ih hm
      exact ⟨y,List.mem_cons_of_mem w hy,e⟩

theorem jobs_match {h N : ℕ} {D : Wedge → ZMod (gir h)} (hh : 5 ≤ h)
    (z : ∀ w ∈ jobs, ∀ n, w.Valid h D n) : Matches h D N := by
  intro p hp x hx i hi
  have H : (p,x) ∈ requests h :=
    List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨x,hx,rfl⟩⟩
  obtain ⟨w,hw,ht,hr,ha,hv⟩ := lookup (correspond hh) H
  obtain ⟨hi',hs,hu,hl,hb⟩ := hv i hi
  have v := z w hw (if p.tag = .L then N else N+1) i hi'
  unfold Side.tile at v
  rw [ht,hr,ha,hs,hu,hl,hb] at v
  exact v

#print axioms jobs_match
end Shortest.Tel.Master.Ribbon

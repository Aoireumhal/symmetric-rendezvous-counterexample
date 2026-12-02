module
public import GroupedTourPrefix

/-! Exact two star sizes. A completed mixed slot contributes a group once;
a partial mixed slot contributes its sampled prefix precisely when that group
has not previously been covered. -/
@[expose] public section
namespace RendezvousGroups
open Finset Rendezvous RendezvousCells RendezvousCampaign RendezvousHeavy RendezvousSparse
noncomputable section

private def pastGroups (a b : Code) (j : ℕ) : Finset (Fin 3) :=
  univ.filter fun g ↦ seen a b j (g.val+1)

private def allPoints {L : ℕ} : Fin 3 × Fin L ↪ Fin (3*L+1) :=
  ⟨fun x ↦ groupPoint x.1 x.2,fun _ _ h ↦ Prod.ext (groupPoint_inj.mp h).1 (groupPoint_inj.mp h).2⟩

private def pastPlaces (L : ℕ) (a b : Code) (j : ℕ) : Finset (Fin (3*L+1)) :=
  (pastGroups a b j ×ˢ (univ : Finset (Fin L))).map allPoints

private def currentPlaces {L : ℕ} (a : Code) (o : Orders L) (s : Slot) (k : ℕ) :=
  (univ.filter fun i : Fin L ↦ i.val<k).image (fun i ↦ groupPoint (groupOf a s) (o s i))

private theorem active_group {a : Code} {s : Slot} (h : mask a s≠0) :
    (groupOf a s).val+1=mask a s:=by change mask a s-1+1=mask a s;omega

private theorem seen_iff {a b : Code} {j g : ℕ} :
    seen a b j g=true ↔ ∃t<j,action a t=g ∧ action b t=0:=by simp [seen]

private theorem mem_past {L : ℕ} {a b : Code} {j : ℕ} {v : Fin (3*L+1)} :
    v∈pastPlaces L a b j ↔ ∃(g : Fin 3) (i : Fin L),
      seen a b j (g.val+1)=true ∧ groupPoint g i=v:=by
  constructor
  · intro h
    obtain ⟨⟨g,i⟩,hi,hv⟩:=mem_map.mp h
    exact ⟨g,i,(mem_filter.mp (mem_product.mp hi).1).2,hv⟩
  · rintro ⟨g,i,h,rfl⟩
    exact mem_map.mpr ⟨(g,i),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,mem_univ _⟩,rfl⟩

private theorem col_iff {L : ℕ} {a b : Code} {o p : Orders L} {j k : ℕ} {v : Fin (3*L+1)} :
    v∈colStars (prefixBoard a b o p j k) {0} 0 ↔
      ∃(s : Slot) (i : Fin L), (s,i)∈prefixCells L j k ∧ mask a s≠0 ∧ mask b s=0 ∧
          groupPoint (groupOf a s) (o s i)=v:=by
  constructor
  · intro hv
    obtain ⟨hb,hn⟩:=(mem_filter.mp hv).2
    obtain ⟨⟨s,i⟩,hp,he⟩:=mem_image.mp hb
    have ha : mask a s≠0:=by
      intro h
      have u := (congrArg Prod.fst he)
      change visitAt a o s i=v at u
      exact hn (by rw [←u,(visitAt_home ..).mpr h];simp)
    have h' := (congrArg Prod.snd he)
    exact ⟨s,i,hp,ha,(visitAt_home ..).mp h',by simpa [visitAt,ha] using congrArg Prod.fst he⟩
  · rintro ⟨s,i,hi,ha,hb,rfl⟩
    apply mem_filter.mpr
    exact ⟨mem_univ _,mem_image.mpr ⟨(s,i),hi,by simp [visitAt,ha,hb]⟩,
      by simpa using groupPoint_ne_home (groupOf a s) (o s i)⟩

private theorem past_imp_col {L : ℕ} {a b : Code} {o p : Orders L} {j k : ℕ} (hj : j≤9) :
    pastPlaces L a b j⊆colStars (prefixBoard a b o p j k) {0} 0:=by
  intro v hv
  obtain ⟨g,i,hg,rfl⟩:=mem_past.mp hv
  obtain ⟨t,ht,h₁,h₂⟩:=seen_iff.mp hg
  let s : Slot:=⟨t,by omega⟩
  have ha : mask a s≠0:=by change action a t≠0;omega
  have eq : groupOf a s=g:=by
    apply Fin.ext
    have he:=active_group ha
    change (groupOf a s).val+1=action a t at he
    omega
  apply col_iff.mpr
  refine ⟨s,(o s).symm i,?_,ha,h₂,by simp [eq]⟩
  exact mem_filter.mpr ⟨mem_univ _,Or.inl ht⟩

private theorem full_subset {L : ℕ} {a b : Code} {o : Orders L} {j : ℕ} {s : Slot} {i : Fin L}
    (hs : s.val<j) (ha : mask a s≠0) (hb : mask b s=0) :
    groupPoint (groupOf a s) (o s i)∈pastPlaces L a b j:=by
  exact mem_past.mpr ⟨groupOf a s,o s i,seen_iff.mpr ⟨s,hs,(active_group ha).symm,hb⟩,rfl⟩

private theorem colStars_base {L : ℕ} (a b : Code) (o p : Orders L) (j : ℕ) (hj : j≤9) :
    colStars (prefixBoard a b o p j 0) {0} 0 = pastPlaces L a b j:=by
  apply Subset.antisymm _ (past_imp_col hj)
  intro v hv
  obtain ⟨s,i,h,ha,hb,rfl⟩:=col_iff.mp hv
  have hs := (mem_filter.mp h).2
  exact full_subset (by simpa using hs) ha hb

private theorem colStars_split {L : ℕ} (a b : Code) (o p : Orders L) (s : Slot) (k : ℕ) :
    colStars (prefixBoard a b o p s.val k) {0} 0 = pastPlaces L a b s.val ∪
      (if mask a s≠0 ∧ mask b s=0 then currentPlaces a o s k else ∅):=by
  ext v
  constructor
  · intro hv
    obtain ⟨t,i,h,ha,hb,rfl⟩:=col_iff.mp hv
    rcases (mem_filter.mp h).2 with u|⟨u,hi⟩
    · exact mem_union_left _ (full_subset u ha hb)
    have he : t=s:=Fin.ext u
    subst t
    apply mem_union_right
    rw [if_pos ⟨ha,hb⟩]
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  · intro hv
    rcases mem_union.mp hv with h|h
    · exact past_imp_col (by omega) h
    by_cases h' : mask a s≠0 ∧ mask b s=0
    · rw [if_pos h'] at h
      obtain ⟨i,hi,rfl⟩:=mem_image.mp h
      apply col_iff.mpr
      exact ⟨s,i,mem_filter.mpr ⟨mem_univ _,Or.inr ⟨rfl,(mem_filter.mp hi).2⟩⟩,h'.1,h'.2,rfl⟩
    · simp [h'] at h

private theorem past_card (L : ℕ) (a b : Code) (j : ℕ) :
    (pastPlaces L a b j).card=(3-remaining a b j)*L:=by
  have e : (pastGroups a b j).card=3-remaining a b j:=by
    unfold pastGroups remaining
    rw [show (univ : Finset (Fin 3))={0,1,2} from by decide]
    by_cases h₁ : seen a b j 1 <;> by_cases h₂ : seen a b j 2 <;> by_cases h₃ : seen a b j 3 <;>
      simp [Finset.filter_insert,Finset.filter_singleton,h₁,h₂,h₃,show ((2:Fin 3):ℕ)+1=3 by decide]
  simp [pastPlaces,e]

private theorem current_card {L : ℕ} (a : Code) (o : Orders L) (s : Slot) (k : ℕ) (hk : k≤L) :
    (currentPlaces a o s k).card=k:=by
  have inj : Function.Injective (fun i ↦ groupPoint (groupOf a s) (o s i)) :=
    fun _ _ h ↦ (o s).injective (groupPoint_inj.mp h).2
  rw [currentPlaces,card_image_of_injective _ inj]
  have e : (univ.filter fun i : Fin L ↦ i.val<k) = (univ : Finset (Fin k)).map (Fin.castLEEmb hk):=by
    ext i
    constructor
    · intro h;exact mem_map.mpr ⟨⟨i.val,(mem_filter.mp h).2⟩,mem_univ _,Fin.ext rfl⟩
    · intro h;obtain ⟨u,_,rfl⟩:=mem_map.mp h;exact mem_filter.mpr ⟨mem_univ _,u.isLt⟩
  simp [e]

theorem colStars_card {L : ℕ} (a b : Code) (o p : Orders L) (s : Slot) (k : ℕ) (hk : k≤L) :
    (colStars (prefixBoard a b o p s.val k) {0} 0).card=
      (3-remaining a b s.val)*L + if fresh a b s.val then k else 0:=by
  have fresh_mask : fresh a b s.val = ((mask a s != 0) && (mask b s == 0) && !(seen a b s.val (mask a s))) := rfl
  rw [colStars_split,fresh_mask]
  by_cases hm : mask a s≠0 ∧ mask b s=0
  · rw [if_pos hm]
    have u:=active_group hm.1
    by_cases hg : seen a b s.val (mask a s)
    · have hsub : currentPlaces a o s k⊆pastPlaces L a b s.val:=by
        intro v hv;obtain ⟨i,_,rfl⟩:=mem_image.mp hv
        exact mem_past.mpr ⟨_,_,u.symm ▸ hg,rfl⟩
      rw [union_eq_left.mpr hsub,past_card]
      simp [hm.1,hm.2,hg]
    · have hd : Disjoint (pastPlaces L a b s.val) (currentPlaces a o s k):=by
        apply disjoint_left.mpr
        intro v hv hc
        obtain ⟨i,_,rfl⟩:=mem_image.mp hc
        obtain ⟨g,t,h,e⟩:=mem_past.mp hv
        have he: g=groupOf a s := (groupPoint_inj.mp e).1
        subst g
        exact hg (u ▸ h)
      rw [card_union_of_disjoint hd,past_card,current_card _ _ _ _ hk]
      simp [hm.1,hm.2,hg]
  · rw [if_neg hm,union_empty,past_card]
    by_cases ha : mask a s=0
    · simp [ha]
    · have hb : mask b s≠0:=fun e ↦ hm ⟨ha,e⟩
      simp [hb]

private theorem row_col_swap {L : ℕ} (a b : Code) (o p : Orders L) (j k : ℕ) :
    rowStars (prefixBoard a b o p j k) {0} 0=colStars (prefixBoard b a p o j k) {0} 0:=by
  ext x
  simp only [rowStars,colStars,mem_filter,mem_univ,true_and]
  apply and_congr_left
  intro _
  constructor <;> intro h <;> obtain ⟨s,hs,e⟩:=mem_image.mp h <;>
    exact mem_image.mpr ⟨s,hs,congrArg Prod.swap e⟩

theorem rowStars_card {L : ℕ} (a b : Code) (o p : Orders L) (s : Slot) (k : ℕ) (hk : k≤L) :
    (rowStars (prefixBoard a b o p s.val k) {0} 0).card=
      (3-remaining b a s.val)*L + if fresh b a s.val then k else 0:=by
  rw [row_col_swap,colStars_card _ _ _ _ _ _ hk]

theorem end_colStars_card {L : ℕ} (a b : Code) (o p : Orders L) :
    (colStars (prefixBoard a b o p 9 0) {0} 0).card=(3-remaining a b 9)*L:=by
  rw [colStars_base _ _ _ _ _ le_rfl,past_card]

theorem end_rowStars_card {L : ℕ} (a b : Code) (o p : Orders L) :
    (rowStars (prefixBoard a b o p 9 0) {0} 0).card=(3-remaining b a 9)*L:=by
  rw [row_col_swap,end_colStars_card]

private theorem end_board {L : ℕ} (a b : Code) (o p : Orders L) (k : ℕ) :
    prefixBoard a b o p 9 k=prefixBoard a b o p 9 0:=by
  have e : prefixCells L 9 k=prefixCells L 9 0:=by
    ext ⟨t,i⟩
    simp [prefixCells,t.isLt]
  simp only [prefixBoard,e]

private theorem end_fresh : ∀ a b, fresh a b 9=false:=by decide +kernel

theorem colStars_count {L : ℕ} (a b : Code) (o p : Orders L) (j : Fin 10) (k : ℕ) (hk : k≤L) :
    (colStars (prefixBoard a b o p j.val k) {0} 0).card=
      (3-remaining a b j.val)*L + if fresh a b j.val then k else 0:=by
  by_cases h : j.val<9
  · exact colStars_card a b o p ⟨j.val,h⟩ k hk
  · have e : j.val=9:=by omega
    rw [e,end_board,end_colStars_card,end_fresh];simp

theorem rowStars_count {L : ℕ} (a b : Code) (o p : Orders L) (j : Fin 10) (k : ℕ) (hk : k≤L) :
    (rowStars (prefixBoard a b o p j.val k) {0} 0).card=
      (3-remaining b a j.val)*L + if fresh b a j.val then k else 0:=by
  rw [row_col_swap,colStars_count _ _ _ _ _ _ hk]

private theorem dd_mark {a b : Code} (s : Slot) :
    isDouble a b s.val = true ↔ mask a s≠0 ∧ mask b s≠0 := by
  simp [isDouble,mask]

private theorem dd_count : ∀ (a b : Code) (j : Fin 10),
    (univ.filter (fun t : Slot => t.val<j.val ∧ isDouble a b t.val = true)).card =
      doubles a b j.val := by decide +kernel

private theorem too_late : ∀ (a b : Code), isDouble a b 9 = false := by decide +kernel

theorem doubleCells_card {L k : ℕ} (hk : k≤L) (a b : Code) (j : Fin 10) :
    (doubleCells L a b j.val k).card =
      L*doubles a b j.val+(if isDouble a b j.val then k else 0) := by
  classical
  let P (t : Slot) := t.val<j.val ∧ isDouble a b t.val = true
  let Q (t : Slot) := t.val=j.val ∧ isDouble a b j.val = true
  have shape : doubleCells L a b j.val k =
    univ.filter (fun z : Slot×Fin L => P z.1 ∨ Q z.1 ∧ z.2.val<k) := by
    ext ⟨s,i⟩
    simp only [doubleCells,prefixCells,mem_filter,mem_univ,true_and,← dd_mark,P,Q]
    by_cases hs : s.val=j.val
    · simp only [hs,lt_irrefl,false_or,true_and]
      tauto
    · simp [hs]
  rw [shape,card_filter,Fintype.sum_prod_type]
  have per (t : Slot) : (∑ i : Fin L, if P t ∨ Q t ∧ i.val<k then (1:ℕ) else 0) =
      (if P t then L else 0)+(if Q t then k else 0) := by
    by_cases p : P t
    · have q : ¬Q t := fun e => (Nat.ne_of_lt p.1) e.1
      simp [p,q]
    · by_cases q : Q t
      · simp only [p,q,false_or,true_and,ite_false,ite_true,zero_add]
        rw [← card_filter,Fin.card_filter_val_lt,min_eq_right hk]
      · simp [p,q]
  simp_rw [per]
  rw [sum_add_distrib]
  have cP : (∑ t : Slot, if P t then L else 0) = doubles a b j.val*L := by
    rw [← sum_filter]
    simp only [sum_const,nsmul_eq_mul]
    rw [dd_count a b j]
    rfl
  have cQ : (∑ t : Slot, if Q t then k else 0) = if isDouble a b j.val then k else 0 := by
    by_cases h : isDouble a b j.val = true
    · have j9 : j.val<9 := by
        have hj := j.isLt
        by_contra! bad
        have je : j.val=9 := by omega
        rw [je,too_late] at h
        contradiction
      let t0 : Slot := ⟨j.val,j9⟩
      have sel (t : Slot) : Q t ↔ t=t0 := ⟨fun ht => Fin.ext ht.1,fun e => ⟨congrArg Fin.val e,h⟩⟩
      simp only [sel,sum_ite_eq',mem_univ,ite_true,h]
    · simp [Q,h]
  rw [cP,cQ,Nat.mul_comm L]


end
end RendezvousGroups

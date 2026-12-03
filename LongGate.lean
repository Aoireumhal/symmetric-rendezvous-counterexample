module

public import LongMean

@[expose] public section
namespace RendezvousLong
open Finset Rendezvous RendezvousCampaign RendezvousSparse RendezvousHeavy RendezvousExposure

noncomputable section

def pastGroups {T : ℕ} (a b : Word T) (j : ℕ) : Finset (Fin 3) :=
  univ.filter fun g ↦ ∃ s : Fin T, s.val<j ∧ a s=some g ∧ b s=none

def points {L : ℕ} : Fin 3 × Fin L ↪ Fin (3*L+1) :=
  ⟨fun x ↦ groupPoint x.1 x.2,
    fun _ _ h ↦ Prod.ext (groupPoint_inj.mp h).1 (groupPoint_inj.mp h).2⟩

def pastPlaces {T : ℕ} (L : ℕ) (a b : Word T) (j : ℕ) : Finset (Fin (3*L+1)) :=
  (pastGroups a b j ×ˢ (univ : Finset (Fin L))).map points

def currentPlaces {T L : ℕ} (o : Orders T L) (s : Fin T) (g : Fin 3) (k : ℕ) :
    Finset (Fin (3*L+1)) :=
  (univ.filter fun i : Fin L ↦ i.val<k).image (fun i ↦ groupPoint g (o s i))

private theorem groupPoint_ne_home {L : ℕ} (g : Fin 3) (i : Fin L) : groupPoint g i ≠ 0 :=
  Fin.succ_ne_zero _

private theorem past_mem {T L : ℕ} {a b : Word T} {j : ℕ} {v : Fin (3*L+1)} :
    v∈pastPlaces L a b j ↔ ∃(g : Fin 3) (i : Fin L),
      g∈pastGroups a b j ∧ groupPoint g i=v := by
  constructor
  · intro h
    obtain ⟨⟨g,i⟩,hi,hv⟩ := mem_map.mp h
    exact ⟨g,i,(mem_product.mp hi).1,hv⟩
  · rintro ⟨g,i,h,rfl⟩
    exact mem_map.mpr ⟨(g,i),mem_product.mpr ⟨h,mem_univ _⟩,rfl⟩

private theorem col_iff {T L : ℕ} {a b : Token T L} {j k : ℕ} {v : Fin (3*L+1)} :
    v∈colStars (prefixBoard a b j k) {0} 0 ↔
      ∃(s : Fin T) (i : Fin L) (g : Fin 3), (s,i)∈prefixCells T L j k ∧
        a.1 s=some g ∧ b.1 s=none ∧ groupPoint g (a.2 s i)=v := by
  constructor
  · intro hv
    obtain ⟨hb,hn⟩ := (mem_filter.mp hv).2
    obtain ⟨⟨s,i⟩,hp,he⟩ := mem_image.mp hb
    have va : visit a.1 a.2 s i=v := congrArg Prod.fst he
    have vb : visit b.1 b.2 s i=0 := congrArg Prod.snd he
    cases hs : a.1 s with
    | none =>
      exact (hn (by rw [←va,(visit_home ..).mpr hs]; simp)).elim
    | some g =>
      exact ⟨s,i,g,hp,hs,(visit_home ..).mp vb,by simpa [visit,hs] using va⟩
  · rintro ⟨s,i,g,hi,ha,hb,rfl⟩
    apply mem_filter.mpr
    exact ⟨mem_univ _,mem_image.mpr ⟨(s,i),hi,by simp [visit,ha,hb]⟩,
      by simpa using groupPoint_ne_home g (a.2 s i)⟩

private theorem past_subset {T L : ℕ} {a b : Token T L} {j k : ℕ} :
    pastPlaces L a.1 b.1 j⊆colStars (prefixBoard a b j k) {0} 0 := by
  intro v hv
  obtain ⟨g,i,hg,rfl⟩ := past_mem.mp hv
  obtain ⟨s,hs,ha,hb⟩ := (mem_filter.mp hg).2
  apply col_iff.mpr
  exact ⟨s,(a.2 s).symm i,g,mem_filter.mpr ⟨mem_univ _,Or.inl hs⟩,ha,hb,by simp⟩

private theorem full_subset {T L : ℕ} {a b : Token T L} {j : ℕ} {s : Fin T}
    {i : Fin L} {g : Fin 3} (hs : s.val<j) (ha : a.1 s=some g) (hb : b.1 s=none) :
    groupPoint g (a.2 s i)∈pastPlaces L a.1 b.1 j :=
  past_mem.mpr ⟨g,a.2 s i,mem_filter.mpr ⟨mem_univ _,⟨s,hs,ha,hb⟩⟩,rfl⟩

def fresh {T : ℕ} (a b : Word T) (j : ℕ) : Prop :=
  ∃ (s : Fin T) (g : Fin 3), s.val=j ∧ a s=some g ∧ b s=none ∧ g∉pastGroups a b j

instance {T : ℕ} (a b : Word T) (j : ℕ) : Decidable (fresh a b j) := Classical.propDecidable _

def covered {T : ℕ} (L : ℕ) (a b : Word T) (j k : ℕ) : ℕ :=
  (pastGroups a b j).card*L + if fresh a b j then k else 0

private theorem current_card {T L : ℕ} (o : Orders T L) (s : Fin T) (g : Fin 3)
    (k : ℕ) (hk : k≤L) : (currentPlaces o s g k).card=k := by
  have inj : Function.Injective (fun i ↦ groupPoint g (o s i)) :=
    fun _ _ h ↦ (o s).injective (groupPoint_inj.mp h).2
  rw [currentPlaces,card_image_of_injective _ inj]
  have eq : (univ.filter fun i : Fin L ↦ i.val<k) =
      (univ : Finset (Fin k)).map (Fin.castLEEmb hk) := by
    ext i
    constructor
    · intro h
      exact mem_map.mpr ⟨⟨i.val,(mem_filter.mp h).2⟩,mem_univ _,Fin.ext rfl⟩
    · intro h
      obtain ⟨u,_,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨mem_univ _,u.isLt⟩
  simp [eq]

theorem colStars_count {T L : ℕ} (a b : Token T L) (j k : ℕ) (hk : k≤L) :
    (colStars (prefixBoard a b j k) {0} 0).card=covered L a.1 b.1 j k := by
  classical
  have base : (pastPlaces L a.1 b.1 j).card=(pastGroups a.1 b.1 j).card*L := by
    simp [pastPlaces]
  by_cases mixed : ∃ (s : Fin T) (g : Fin 3), s.val=j ∧ a.1 s=some g ∧ b.1 s=none
  · obtain ⟨s,g,hs,ha,hb⟩ := mixed
    have split : colStars (prefixBoard a b j k) {0} 0 =
        pastPlaces L a.1 b.1 j ∪ currentPlaces a.2 s g k := by
      ext v
      constructor
      · intro hv
        obtain ⟨t,i,h,ht,atour,bwait,rfl⟩ := col_iff.mp hv
        rcases (mem_filter.mp ht).2 with earlier | ⟨cur,step⟩
        · exact mem_union_left _ (full_subset earlier atour bwait)
        have eq : t=s := Fin.ext (cur.trans hs.symm)
        subst t
        have same : h=g := Option.some.inj (atour.symm.trans ha)
        subst h
        exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,step⟩,rfl⟩)
      · intro hv
        rcases mem_union.mp hv with previous | now
        · exact past_subset previous
        obtain ⟨i,hi,rfl⟩ := mem_image.mp now
        exact col_iff.mpr ⟨s,i,g,mem_filter.mpr ⟨mem_univ _,Or.inr ⟨hs,(mem_filter.mp hi).2⟩⟩,ha,hb,rfl⟩
    have fresh_iff : fresh a.1 b.1 j ↔ g∉pastGroups a.1 b.1 j := by
      refine ⟨?_, fun h ↦ ⟨s,g,hs,ha,hb,h⟩⟩
      rintro ⟨t,h,ht,atour,_,new⟩
      have eq : t=s := Fin.ext (ht.trans hs.symm)
      subst t
      have same : h=g := Option.some.inj (atour.symm.trans ha)
      simpa [same] using new
    by_cases already : g∈pastGroups a.1 b.1 j
    · have sub : currentPlaces a.2 s g k ⊆ pastPlaces L a.1 b.1 j := by
        intro v hv
        obtain ⟨i,_,rfl⟩ := mem_image.mp hv
        exact past_mem.mpr ⟨g,a.2 s i,already,rfl⟩
      rw [split,union_eq_left.mpr sub,base,covered]
      rw [if_neg (fun h ↦ (fresh_iff.mp h) already),add_zero]
    · have disj : Disjoint (pastPlaces L a.1 b.1 j) (currentPlaces a.2 s g k) := by
        apply disjoint_left.mpr
        intro v hv here
        obtain ⟨i,_,rfl⟩ := mem_image.mp here
        obtain ⟨g',i',old,e⟩ := past_mem.mp hv
        have same := (groupPoint_inj.mp e).1
        exact already (same ▸ old)
      rw [split,card_union_of_disjoint disj,base,current_card _ _ _ _ hk,covered]
      rw [if_pos (fresh_iff.mpr already)]
  · have flat : colStars (prefixBoard a b j k) {0} 0=pastPlaces L a.1 b.1 j := by
      apply Subset.antisymm _ past_subset
      intro v hv
      obtain ⟨s,i,g,hi,ha,hb,rfl⟩ := col_iff.mp hv
      rcases (mem_filter.mp hi).2 with earlier | ⟨cur,_⟩
      · exact full_subset earlier ha hb
      · exact (mixed ⟨s,g,cur,ha,hb⟩).elim
    rw [flat,base,covered]
    rw [if_neg (fun ⟨s,g,hs,ha,hb,_⟩ ↦ mixed ⟨s,g,hs,ha,hb⟩),add_zero]

theorem rowStars_count {T L : ℕ} (a b : Token T L) (j k : ℕ) (hk : k≤L) :
    (rowStars (prefixBoard a b j k) {0} 0).card=covered L b.1 a.1 j k := by
  have swap : rowStars (prefixBoard a b j k) {0} 0=
      colStars (prefixBoard b a j k) {0} 0 := by
    ext x
    simp only [rowStars,colStars,mem_filter,mem_univ,true_and]
    apply and_congr_left
    intro _
    constructor <;> intro h <;> obtain ⟨s,hs,e⟩ := mem_image.mp h <;>
      exact mem_image.mpr ⟨s,hs,congrArg Prod.swap e⟩
  rw [swap,colStars_count _ _ _ _ hk]

end
end RendezvousLong

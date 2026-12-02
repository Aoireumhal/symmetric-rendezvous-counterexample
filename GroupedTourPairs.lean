module

public import GroupedTourStars
public import GroupedTourMeanBound
public import GroupedTourClock

/-! The true two-player prefix kernel is bounded by the explicit nine-slot
profile, uniformly in the prefix and the two independently selected codes. -/
@[expose] public section
namespace RendezvousGroups
open Finset Rendezvous RendezvousCells RendezvousGrouped RendezvousSparse
noncomputable section

theorem prefix_light_pairs {L : ℕ} (a b : Code) (o p : RendezvousGroups.Orders L) (j k : ℕ) :
    lightPairs (prefixBoard a b o p j k) 0 0 =
      (doubleCells L a b j k).image (doubleEdge (cellEmbedding L a) (cellEmbedding L b) (o,p)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨mem,hx,hy⟩ := mem_filter.mp hz
    obtain ⟨⟨s,t⟩,inPrefix,rfl⟩ := mem_image.mp mem
    have ha : mask a s≠0 := fun h => hx ((visitAt_home a o s t).mpr h)
    have hb : mask b s≠0 := fun h => hy ((visitAt_home b p s t).mpr h)
    apply mem_image.mpr
    refine ⟨(s,t),mem_filter.mpr ⟨inPrefix,ha,hb⟩,?_⟩
    simp [doubleEdge,cellEmbedding,visitAt,ha,hb]
    exact ⟨rfl,rfl⟩
  · intro hz
    obtain ⟨⟨s,t⟩,mem,rfl⟩ := mem_image.mp hz
    obtain ⟨inPrefix,ha,hb⟩ := mem_filter.mp mem
    have e : doubleEdge (cellEmbedding L a) (cellEmbedding L b) (o,p) (s,t) =
        (visitAt a o s t,visitAt b p s t) := by
      simp [doubleEdge,cellEmbedding,visitAt,ha,hb]
      exact ⟨rfl,rfl⟩
    rw [e]
    exact mem_filter.mpr ⟨mem_image_of_mem _ inPrefix,
      fun h => ha ((visitAt_home a o s t).mp h),fun h => hb ((visitAt_home b p s t).mp h)⟩

/-- Prefix comparison once the two star counts are evaluated. -/
theorem truePair_profile_upper_from_stars {L k : ℕ} (hL : 2≤L) (hk : k≤L)
    (a b : Code) (j : Fin 10)
    (row : ∀ o p : RendezvousGroups.Orders L,
      (RendezvousHeavy.rowStars (prefixBoard a b o p j.val k) {0} 0).card =
        (3-remaining b a j.val)*L+(if fresh b a j.val then k else 0))
    (col : ∀ o p : RendezvousGroups.Orders L,
      (RendezvousHeavy.colStars (prefixBoard a b o p j.val k) {0} 0).card =
        (3-remaining a b j.val)*L+(if fresh a b j.val then k else 0)) :
    truePair (by omega : 0<L) a b (j.val*L+k) ≤
      profile a b j.val ((k:ℝ)/L)+173/(3*(L:ℝ)+1) := by
  let I := doubleCells L a b j.val k
  let R := (3-remaining a b j.val)*L+(if fresh a b j.val then k else 0)
  let C := (3-remaining b a j.val)*L+(if fresh b a j.val then k else 0)
  let G := exposedMass L R C
  let board (X : RendezvousGroups.Orders L × RendezvousGroups.Orders L) :=
    prefixBoard a b X.1 X.2 j.val k
  have hp : 0<L := by omega
  have gm (X : RendezvousGroups.Orders L × RendezvousGroups.Orders L) :
      prob (fun π : Equiv.Perm (Fin (3*L+1)) =>
        RendezvousHeavy.gate (board X) {0} {0} (RendezvousExposure.readout {0} {0} π))=G := by
    rw [two_home_gate_probability]
    dsimp only [board,G,exposedMass]
    rw [row,col]
    change (((3*L+1-1-C:ℕ):ℝ)*((3*L+1-1-R:ℕ):ℝ)*((3*L+1-2).factorial:ℝ)) /
      ((3*L+1).factorial:ℝ) =
      (((3*L-R:ℕ):ℝ)*((3*L-C:ℕ):ℝ)*((3*L-1).factorial:ℝ)) / ((3*L+1).factorial:ℝ)
    rw [Nat.add_sub_cancel,show 3*L+1-2=3*L-1 by omega,mul_comm ((3*L-C:ℕ):ℝ)]
  have base := mean_two_home_upper_of_size (by omega : 6≤3*L+1) hL (by omega)
    (cellEmbedding L a) (cellEmbedding L b) I 0 0 board
    (fun X => prefix_light_pairs a b X.1 X.2 j.val k) G (exposedMass_nonneg _ _ _)
    (exposedMass_le_one hp) gm
  have Icap : I.card≤9*L := by simpa [Fintype.card_prod] using card_le_univ I
  have compare := exposed_profile_upper hp hk a b j I.card Icap (doubleCells_card hk a b j)
  unfold truePair orderAverage
  simp_rw [campaignMiss_board hp a b _ _ j.val k hk]
  have cb := base
  simp only [Fintype.sum_prod_type,board,Fintype.card_prod,Nat.cast_mul,← sq,
    Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] at cb
  change G*Real.exp (-(I.card:ℝ)/(3*(L:ℝ)+1))≤_ at compare
  apply cb.trans
  linarith only [compare,
    show (173:ℝ)/(3*(L:ℝ)+1)=170/(3*(L:ℝ)+1)+3/(3*(L:ℝ)+1) by ring]

/-- The true average survival after any prefix of the grouped campaign. -/
theorem truePair_profile_upper {L k : ℕ} (hL : 2≤L) (hk : k≤L)
    (a b : Code) (j : Fin 10) :
    truePair (by omega : 0<L) a b (j.val*L+k) ≤
      profile a b j.val ((k:ℝ)/L)+173/(3*(L:ℝ)+1) := by
  apply truePair_profile_upper_from_stars hL hk a b j
  · intro o p
    exact rowStars_count a b o p j k hk
  · intro o p
    exact colStars_count a b o p j k hk

end
end RendezvousGroups

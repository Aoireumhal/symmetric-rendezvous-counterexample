module
public import CellWitness
public import CampaignRenewal
public import Mathlib.Logic.Equiv.Fin.Basic

/-! The actual private random token for the nine-slot, three-group campaign.
The home is 0. Every positive coordinate is the successor of a
(group, position) pair; each visit draws a fresh permutation in its slot. -/
@[expose] public section
namespace RendezvousGroups
open Finset Rendezvous RendezvousCells RendezvousCampaign
noncomputable section

abbrev Orders (L : ℕ) := Slot → Equiv.Perm (Fin L)
abbrev Token (L : ℕ) := Code × Orders L

def groupPoint {L : ℕ} (g : Fin 3) (i : Fin L) : Fin (3*L+1):=(finProdFinEquiv (g,i)).succ

theorem groupPoint_inj {L : ℕ} {g h : Fin 3} {i k : Fin L} :
    groupPoint g i=groupPoint h k ↔ g=h ∧ i=k:=by
  simp [groupPoint]

theorem groupPoint_ne_home {L : ℕ} (g : Fin 3) (i : Fin L) : groupPoint g i≠0:=Fin.succ_ne_zero _

def groupOf (a : Code) (j : Slot) : Fin 3:=⟨mask a j-1,by have:=action_valid a j; omega⟩

def visitAt {L : ℕ} (a : Code) (o : Orders L) (j : Slot) (i : Fin L) : Fin (3*L+1):=
  if mask a j=0 then 0 else groupPoint (groupOf a j) (o j i)

theorem visitAt_home {L : ℕ} (a : Code) (o : Orders L) (j : Slot) (i : Fin L) :
    visitAt a o j i=0 ↔ mask a j=0:=by
  by_cases h : mask a j=0 <;> simp [visitAt,h,groupPoint_ne_home]

theorem visited_group {L : ℕ} (a : Code) (o : Orders L) (j : Slot) (hj : mask a j≠0) :
    (univ:Finset (Fin L)).image (visitAt a o j)=univ.image (groupPoint (L:=L) (groupOf a j)):=by
  ext y;constructor
  · intro hy;obtain ⟨i,_,rfl⟩:=mem_image.1 hy;exact mem_image.2 ⟨o j i,mem_univ _,by simp [visitAt,hj]⟩
  · intro hy;obtain ⟨i,_,rfl⟩:=mem_image.1 hy;exact mem_image.2 ⟨(o j).symm i,mem_univ _,by simp [visitAt,hj]⟩

def stepPath {L : ℕ} (t : Token L) (k : Fin (9*L)) : Fin (3*L+1):=
  let ij : Slot×Fin L:=finProdFinEquiv.symm k
  visitAt t.1 t.2 ij.1 ij.2

theorem stepPath_slot {L : ℕ} (t : Token L) (j : Slot) (i : Fin L) :
    stepPath t (finProdFinEquiv (j,i))=visitAt t.1 t.2 j i:=by simp [stepPath]

def gameIndex (L : ℕ):=3*L-1
def durationIndex (L : ℕ):=9*L-2
theorem game_size {L : ℕ} (hL : 0<L) : gameIndex L+2=3*L+1:=by unfold gameIndex;omega
theorem duration_size {L : ℕ} (hL : 0<L) : durationIndex L+2=9*L:=by unfold durationIndex;omega

def campaignRoute {L : ℕ} (hL : 0<L) (t : Token L) : Prefix (gameIndex L) (durationIndex L+2) :=
  fun k ↦ Fin.cast (game_size hL).symm (stepPath t (Fin.cast (duration_size hL) k))

def tokenWeight (L : ℕ) (t : Token L) : ℝ:=mass t.1/(Fintype.card (Orders L):ℝ)
theorem mass_nonneg (a : Code) : 0≤mass a:=by unfold mass;positivity
theorem mass_total : ∑a,mass a=1:=by
  have h : (∑a,(weight a:ℝ))=10000:=by exact_mod_cast weight_total
  simp only [mass,div_eq_mul_inv,←sum_mul,h];norm_num

theorem tokenWeight_nonneg {L : ℕ} (t : Token L) : 0≤tokenWeight L t:=div_nonneg (mass_nonneg _) (Nat.cast_nonneg _)
theorem tokenWeight_total (L : ℕ) : ∑t,tokenWeight L t=1:=by
  rw [Fintype.sum_prod_type];simp only [tokenWeight,sum_const,card_univ,nsmul_eq_mul]
  have e (a : Code) : (Fintype.card (Orders L):ℝ)*(mass a/(Fintype.card (Orders L):ℝ))=mass a:=by field_simp
  simp_rw [e];exact mass_total

def orderAverage (L : ℕ) (F : Orders L→Orders L→ℝ) : ℝ :=
    (∑o,∑p,F o p)/(Fintype.card (Orders L):ℝ)^2

def truePair {L : ℕ} (hL : 0<L) (a b : Code) (h : ℕ) : ℝ :=
    orderAverage L (fun o p ↦ campaignMiss (campaignRoute hL (a,o)) (campaignRoute hL (b,p)) h)

theorem periodMiss_codes {L : ℕ} (hL : 0<L) (h : ℕ) :
    periodMiss (campaignRoute hL) (tokenWeight L) h=∑a,∑b,mass a*mass b*truePair hL a b h:=by
  unfold periodMiss RendezvousEpoch.double
  let D:ℝ:=Fintype.card (Orders L)
  let F (a b : Code) (o p : Orders L):=campaignMiss (campaignRoute hL (a,o)) (campaignRoute hL (b,p)) h
  rw [Fintype.sum_prod_type];simp_rw [Fintype.sum_prod_type]
  apply sum_congr rfl;intro a _
  rw [sum_comm (s:=(univ : Finset (Orders L))) (t:=(univ : Finset Code))]
  apply sum_congr rfl;intro b _
  change (∑o,∑p,(mass a/D)*(mass b/D)*F a b o p)=mass a*mass b*((∑o,∑p,F a b o p)/D^2)
  simp only [←mul_sum];ring

theorem candidate_renewal {L : ℕ} (hL : 0<L)
    (hs : periodMiss (campaignRoute hL) (tokenWeight L) (durationIndex L+2)<1) :
    value (gameIndex L)/(gameIndex L+2:ℕ)≤ENNReal.ofReal
      (periodArea (campaignRoute hL) (tokenWeight L)/(1-periodMiss (campaignRoute hL) (tokenWeight L) (durationIndex L+2))) :=
  periodic_value_upper _ _ tokenWeight_nonneg (tokenWeight_total L) hs

end
end RendezvousGroups

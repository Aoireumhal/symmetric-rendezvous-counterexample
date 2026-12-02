module
public import GroupedTourRoute
public import HeavyBoard

/-! A full or partial campaign prefixes one and the same physical matching board.
Its cell coordinates are the slot and its local step. -/
@[expose] public section
namespace RendezvousGroups
open Finset Rendezvous RendezvousCells RendezvousCampaign RendezvousHeavy RendezvousSparse
noncomputable section

def cellEmbedding (L : ℕ) (a : Code) (j : Slot) : Fin L ↪ Fin (3*L+1) :=
  ⟨groupPoint (groupOf a j),fun _ _ h ↦ (groupPoint_inj.mp h).2⟩

def prefixCells (L j k : ℕ) : Finset (Slot × Fin L) :=
  univ.filter fun x ↦ x.1.val<j ∨ (x.1.val=j ∧ x.2.val<k)

def doubleCells (L : ℕ) (a b : Code) (j k : ℕ) : Finset (Slot × Fin L) :=
  (prefixCells L j k).filter fun x ↦ mask a x.1≠0 ∧ mask b x.1≠0

def prefixBoard {L : ℕ} (a b : Code) (o p : Orders L) (j k : ℕ) : Finset (Edge (3*L+1)) :=
  (prefixCells L j k).image fun x ↦ (visitAt a o x.1 x.2,visitAt b p x.1 x.2)

theorem cell_before {L j k : ℕ} (s : Slot) (i : Fin L) (hk : k≤L) :
    (finProdFinEquiv (s,i)).val<j*L+k ↔ (s,i)∈prefixCells L j k:=by
  simp only [prefixCells,mem_filter,mem_univ,true_and]
  change i.val+L*s.val<j*L+k ↔ s.val<j ∨ s.val=j ∧ i.val<k
  rw [Nat.mul_comm L]
  have hi:=i.isLt
  by_cases h : s.val<j
  · have e:=Nat.mul_le_mul_right L (by omega : s.val+1≤j)
    rw [Nat.add_mul,one_mul] at e
    omega
  by_cases e : s.val=j
  · subst j;omega
  have u:=Nat.mul_le_mul_right L (by omega : j+1≤s.val)
  rw [Nat.add_mul,one_mul] at u
  omega

theorem campaignMiss_board {L : ℕ} (hL : 0<L) (a b : Code) (o p : Orders L)
    (j k : ℕ) (hk : k≤L) :
    campaignMiss (campaignRoute hL (a,o)) (campaignRoute hL (b,p)) (j*L+k) =
      prob (fun π : Equiv.Perm (Fin (3*L+1)) ↦ ∀e∈prefixBoard a b o p j k,e.1≠π e.2):=by
  let E:=finCongr (game_size hL)
  let T:=finCongr (duration_size hL)
  apply prob_congr E.permCongr
  intro π
  constructor
  · intro H e he
    obtain ⟨⟨s,i⟩,hi,rfl⟩:=mem_image.mp he
    let t:=T.symm (finProdFinEquiv (s,i))
    have ht : t.val<j*L+k:=(cell_before s i hk).mpr hi
    have h:=H t ht
    contrapose! h
    apply E.injective
    simpa [E,T,t,campaignRoute,stepPath,Equiv.permCongr_apply] using h
  · intro H t ht
    let si : Slot × Fin L:=finProdFinEquiv.symm (T t)
    have hsi : si∈prefixCells L j k:=by
      apply (cell_before si.1 si.2 hk).mp
      simpa [si,T,Nat.mod_add_div] using ht
    have u:=H _ (mem_image_of_mem (fun x : Slot×Fin L ↦
      (visitAt a o x.1 x.2,visitAt b p x.1 x.2)) hsi)
    contrapose! u
    simpa [E,T,si,campaignRoute,stepPath,Equiv.permCongr_apply] using congrArg E u

end
end RendezvousGroups

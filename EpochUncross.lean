module
public import ShortPhysical
public import PhysicalWord

/-! Simultaneous uncrossing of every deadline in a complete restart block.
The same law on entire masks works for the integrated cost and endpoint. -/
public section
namespace RendezvousEpoch
open Finset RendezvousReply RendezvousUncross RendezvousSubmod RendezvousChain RendezvousShort
noncomputable section

@[expose] def clip {N} (A : Finset (Fin N)) (j : ℕ) := A∩prefixSlots j
@[expose] def term {N} (j : ℕ) (A B : Finset (Fin N)) :=
  cost (N:ℝ) ((j:ℝ)/N) (clip A j) (clip B j)
@[expose] def epoch (N : ℕ) (c : ℝ) (A B : Finset (Fin N)) :=
  (∑ i : Fin N, (1/(N:ℝ))*term i.val A B)+c*term N A B
@[expose] def chainEpoch (N : ℕ) (c : ℝ) (A B : Finset (Fin N)) :=
  (∑ i : Fin N,(1/(N:ℝ))*chain ((i.val:ℝ)/N) (wordClock A i.val) (wordClock B i.val))+
     c*chain ((N:ℝ)/N) (wordClock A N) (wordClock B N)

private theorem term_sym {N} (j : ℕ) (A B : Finset (Fin N)) : term j A B=term j B A:=cost_symm .. 
private theorem term_submod {N} (j : ℕ) (A B Y : Finset (Fin N)) :
    term j (A∩B) Y+term j (A∪B) Y≤term j A Y+term j B Y :=by
  have mass1 : mass N (univ : Finset (Fin N))≤1:=by
    by_cases h : N=0
    · simp [h,mass]
    · simp [mass,h]
  have a : clip (A∩B) j=clip A j∩clip B j :=by ext i; simp [clip] <;> tauto
  have b : clip (A∪B) j=clip A j∪clip B j :=by ext i; simp [clip] <;> tauto
  unfold term; rw [a,b]
  exact cost_submod (Nat.cast_nonneg N) mass1 .. 

theorem epoch_sym {N c} (A B : Finset (Fin N)) : epoch N c A B=epoch N c B A:=by simp only [epoch,term_sym (A:=A) (B:=B)]
theorem epoch_submod {N c} (hc : 0≤c) (A B Y : Finset (Fin N)) :
    epoch N c (A∩B) Y+epoch N c (A∪B) Y≤epoch N c A Y+epoch N c B Y :=by
  have k:=mul_le_mul_of_nonneg_left (term_submod N A B Y) hc
  have s:=sum_le_sum (s:=univ) (fun i : Fin N ↦ fun _ ↦
    mul_le_mul_of_nonneg_left (term_submod i.val A B Y) (show 0≤(1:ℝ)/N by positivity))
  simp only [mul_add,sum_add_distrib] at s k
  unfold epoch; linarith only [k,s]

private theorem clock_clip {N} (A : Finset (Fin N)) (j) : mass N (clip A j)=wordClock A j :=by
  have e : clip A j=A.filter (fun i ↦ i.val<j) :=by ext i; simp [clip,prefixSlots]
  rw [e]; rfl

theorem comparable_epoch {N c} (A B : Finset (Fin N)) (comp : A⊆B ∨ B⊆A) :
    epoch N c A B=chainEpoch N c A B :=by
  have t (j : ℕ) : term j A B=chain ((j:ℝ)/N) (wordClock A j) (wordClock B j) :=by
    unfold term
    have cc : clip A j⊆clip B j ∨ clip B j⊆clip A j :=
      comp.imp (fun h ↦ inter_subset_inter_right h) (fun h ↦ inter_subset_inter_right h)
    rw [RendezvousShort.comparable (Nat.cast_nonneg N) _ _ _ cc,clock_clip,clock_clip]
  simp only [epoch,chainEpoch,t]

theorem one_chain {N c} (hc : 0≤c) (w : Law (Fin N)) (hw : w∈stdSimplex ℝ (Idx (Fin N))) :
    ∃ v∈stdSimplex ℝ (Idx (Fin N)),energy (chainEpoch N c) v v≤energy (epoch N c) w w ∧
      ∀ A B,0<v A → 0<v B → A⊆B ∨ B⊆A :=by
  obtain ⟨v,hv,low,chain⟩:=chain_reduction epoch_sym (epoch_submod hc) w hw
  refine ⟨v,hv,?_,chain⟩
  suffices eq : energy (epoch N c) v v=energy (chainEpoch N c) v v by rwa [←eq]
  unfold energy mean
  apply sum_congr rfl; intro A _
  by_cases hA : v A=0
  · simp [hA]
  · congr 1; apply sum_congr rfl; intro B _
    by_cases hB : v B=0
    · simp [hB]
    · rw [comparable_epoch A B (chain A B (lt_of_le_of_ne (hv.1 A) (Ne.symm hA)) (lt_of_le_of_ne (hv.1 B) (Ne.symm hB)))]

end
end RendezvousEpoch

module
public import EpochPhysical
import all EpochEnergy
import all StayUpper

/-! Actual finite uniform permutation scores for the explicit two-script
upper strategy. A single mixed epoch meets at a uniformly distributed rank. -/
public section
namespace RendezvousEpoch
open Finset RendezvousReply RendezvousUncross RendezvousSparse RendezvousStars RendezvousExchange RendezvousChain
noncomputable section

@[expose] def fixed (n : ℕ) : Script n:=fun _ ↦ 0
@[expose] def scan (n : ℕ) : Script n:=id
@[expose] def classicLaw (n : ℕ) (s : Parameters) : ScriptLaw n:=by
  classical
  refine ⟨fun x ↦ (if x=fixed n then s.p else 0)+(if x=scan n then s.q else 0),?_,?_⟩
  · intro x; apply add_nonneg <;> split <;> first | exact s.pos | exact s.qpos | rfl
  · simp [sum_add_distrib,s.pq]

private theorem score {n} (s : Parameters) (F : Script n→Script n→ℝ) :
    double (classicLaw n s).val F=
    s.p^2*F (fixed n) (fixed n)+s.p*s.q*F (fixed n) (scan n)+s.p*s.q*F (scan n) (fixed n)+s.q^2*F (scan n) (scan n) :=by
  classical
  have weighted (f : Script n→ℝ) : (∑ x,(classicLaw n s).val x*f x)=s.p*f (fixed n)+s.q*f (scan n):=by
    dsimp [classicLaw]
    simp only [add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  unfold double
  simp_rw [mul_assoc,←mul_sum,weighted]
  ring

private theorem one_crossing {n j} (x y : Script n) (hj : j≤n+2)
    (unique : ∀ (π : Rendezvous.Renaming n) a b,x a=π (y a) → x b=π (y b) → a=b) :
    within x y j=1-(j:ℝ)/(n+2:ℕ) :=by
  classical
  let I:=prefixSlots (m:=n+2) j
  let N:=n+2
  let den:ℝ:=Fintype.card (Rendezvous.Renaming n)
  have dpos : 0<den :=by dsimp [den]; exact_mod_cast Fintype.card_pos
  let good (π : Rendezvous.Renaming n):ℝ:=if ∀i∈I,x i≠π (y i) then 1 else 0
  let occ (i : Fin N) (π : Rendezvous.Renaming n):ℝ:=if x i=π (y i) then 1 else 0
  have per (π : Rendezvous.Renaming n) : good π+∑ i∈I,occ i π=1:=by
    by_cases ok : ∀i∈I,x i≠π (y i)
    · have no (i) (hi : i∈I) : occ i π=0:=by simp [occ,ok i hi]
      rw [sum_eq_zero no]; dsimp only [good]; rw [if_pos ok]; ring
    · obtain ⟨i,hi,hit⟩:=show ∃i∈I,x i=π (y i) by simpa using ok
      have z : (∑ j∈I,occ j π)=occ i π :=by
        apply sum_eq_single i
        · intro z _ hzi; exact if_neg (fun h ↦ hzi (unique π z i h hit))
        · exact fun nh ↦ False.elim (nh hi)
      simp [good,ok,z,occ,hit]
  have sums:=sum_congr (s₁:=univ) rfl (fun π _ ↦ per π)
  rw [sum_add_distrib,sum_comm (s:=univ) (t:=I),sum_const,card_univ,nsmul_eq_mul,mul_one] at sums
  have sc (i : Fin N) : (∑ π,occ i π)/den=1/(N:ℝ):=by
    change _=(1:ℝ)/(n+2:ℕ); rw [←Rendezvous.chance_hit n (x i) (y i),prob_as_sum]
  have val (i : Fin N) : (∑ π,occ i π)=(1/(N:ℝ))*den :=(div_eq_iff dpos.ne').1 (sc i)
  simp_rw [val] at sums
  rw [sum_const,nsmul_eq_mul,RendezvousReply.prefix_size hj] at sums
  unfold within; rw [prob_as_sum]
  change (∑ π,good π)/den=1-(j:ℝ)/N
  rw [div_eq_iff dpos.ne']; simp only [div_eq_mul_inv] at sums ⊢
  change (∑ π,good π)+_ =den at sums
  nlinarith only [sums]

theorem mixed_exact {n j} (hj : j≤n+2) :
    within (fixed n) (scan n) j=1-(j:ℝ)/(n+2:ℕ) ∧
    within (scan n) (fixed n) j=1-(j:ℝ)/(n+2:ℕ) :=
  ⟨one_crossing _ _ hj (fun π a b h g ↦ π.injective (h.symm.trans g)),
   one_crossing _ _ hj (fun π a b h g ↦ h.trans g.symm)⟩

theorem double_tour_upper {n j} (hj : j≤n+2) :
    within (scan n) (scan n) j≤Real.exp (-(j:ℝ)/(n+2:ℕ))+5/(n+2:ℕ) :=by
  classical
  let I:=prefixSlots (m:=n+2) j
  let S : Finset (Edge (n+2)):= I.image (fun i ↦ (i,i))
  have reg : bounded S 1:=by
    constructor <;> intro r <;> apply card_le_one.mpr <;> intro a ha b hb
    all_goals
      obtain ⟨i,_,rfl⟩:=mem_image.1 (mem_filter.1 ha).1
      obtain ⟨k,_,rfl⟩:=mem_image.1 (mem_filter.1 hb).1
      have e : i=k:= (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm
      rw [e]
  have cardS : S.card=j:=by unfold S; rw [card_image_of_injective _ (fun i k h ↦ congrArg Prod.fst h),RendezvousReply.prefix_size hj]
  have eq (π : Rendezvous.Renaming n) : hits S π=0 ↔ ∀i∈I,i≠π i :=by simp [hits,S]
  have est:=sparse_poisson (by omega : 2≤n+2) S reg
  simp_rw [eq] at est
  rw [cardS,show n+2-1=n+1 by omega] at est
  have h:= (le_abs_self _).trans est
  unfold within; rw [prob_as_sum]
  simp only [Fintype.card_perm,Fintype.card_fin]
  change (∑ π : Rendezvous.Renaming n,if ∀i∈I,i≠π i then (1:ℝ) else 0)/((n+2).factorial:ℝ)≤_
  have hn : (0:ℝ)<(n+2:ℕ) :=by positivity
  have hp : (0:ℝ)<(n+1:ℕ) :=by positivity
  have half : (n+2:ℕ)≤2*((n+1:ℕ):ℝ):=by push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have jj : (j:ℝ)≤(n+2:ℕ):=by exact_mod_cast hj
  have pair : (j:ℝ)/((n+2:ℕ)*(n+1:ℕ):ℝ)≤2/(n+2:ℕ):=by
    rw [div_mul_eq_div_div_swap]; apply div_le_div_of_nonneg_right _ hn.le; apply (div_le_iff₀ hp).2; linarith only [jj,half]
  norm_num only [Nat.cast_one,one_mul,mul_one,show (1:ℝ)+2=3 by norm_num] at h
  simp only [div_eq_mul_inv] at h pair ⊢; linarith only [h,pair]

theorem classic_prefix {n j} (s : Parameters) (hj : j≤n+2) :
    double (classicLaw n s).val (within · · j) ≤
      energy (fun A B : Finset (Fin (n+2)) ↦ chain ((j:ℝ)/(n+2:ℕ)) (wordClock A j) (wordClock B j)) (anchor (n+2) s) (anchor (n+2) s)+5/(n+2:ℕ) :=by
  rw [score,double_anchor s hj,(mixed_exact hj).1,(mixed_exact hj).2]
  have h:=mul_le_mul_of_nonneg_left (double_tour_upper hj) (sq_nonneg s.q)
  have w:=mul_le_mul_of_nonneg_left (within_bounds (fixed n) (fixed n) j).2 (sq_nonneg s.p)
  have q1 : s.q≤1:=by linarith only [s.pq,s.pos]
  have qq :=mul_le_mul q1 q1 s.qpos (by norm_num)
  have eps :=mul_le_mul_of_nonneg_right qq (show (0:ℝ)≤5/(n+2:ℕ) by positivity)
  nlinarith only [h,w,eps]

theorem classic_success {n} (s : Parameters) :
    blockSurv (classicLaw n s)≤1-2*s.p*s.q :=by
  unfold blockSurv; rw [score,(mixed_exact (le_refl (n+2))).1,(mixed_exact (le_refl (n+2))).2]
  have wx:=mul_le_mul_of_nonneg_left (within_bounds (fixed n) (fixed n) (n+2)).2 (sq_nonneg s.p)
  have tx:=mul_le_mul_of_nonneg_left (within_bounds (scan n) (scan n) (n+2)).2 (sq_nonneg s.q)
  have e:=congrArg (fun a : ℝ ↦ a^2) s.pq
  rw [div_self (by positivity : ((n+2:ℕ):ℝ)≠0),sub_self,mul_zero,add_zero,add_zero]
  nlinarith only [wx,tx,e]

end
end RendezvousEpoch

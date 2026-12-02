module
public import EpochAnchor
public import ChainPSD
import all EpochAnchor
import all Uncross

/-! The lower certificate for every symmetric common law of complete
within-epoch scripts; its strict content uses the PSD of nested masks. -/
public section
namespace RendezvousEpoch
open Finset RendezvousReply RendezvousUncross RendezvousChain
noncomputable section

private theorem double_anchor {N} (s : Parameters) {j} (hj : j≤N) :
    energy (fun A B : Finset (Fin N) ↦ chain ((j:ℝ)/N) (wordClock A j) (wordClock B j)) (anchor N s) (anchor N s)=
      s.p^2+2*s.p*s.q*(1-(j:ℝ)/N)+s.q^2*Real.exp (-(j:ℝ)/N) :=by
  let t:ℝ:=(j:ℝ)/N
  have ht : 0≤t:=div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  unfold energy; simp_rw [anchor_mean,clock_all hj,clock_empty]
  simp only [chain,sub_self,abs_zero,sub_zero,max_self,Real.exp_zero,mul_one,zero_sub,abs_neg,
    abs_of_nonneg ht,max_eq_left ht,max_eq_right ht,one_mul]
  dsimp [t] at ht
  simp [chain,abs_of_nonneg ht,max_eq_left ht,max_eq_right ht,neg_div];ring

private theorem energy_epoch {N c} (v w : Law (Fin N)) :
    energy (chainEpoch N c) v w=
    (∑ i : Fin N,(1/(N:ℝ))*energy (fun A B ↦ chain ((i.val:ℝ)/N) (wordClock A i.val) (wordClock B i.val)) v w)+
    c*energy (fun A B ↦ chain ((N:ℝ)/N) (wordClock A N) (wordClock B N)) v w :=by
  have ma (w : Law (Fin N)) (f g : Finset (Fin N)→ℝ) : mean w (fun x ↦ f x+g x)=mean w f+mean w g :=by
    simp [mean,mul_add,sum_add_distrib]
  have ms (w : Law (Fin N)) (a : ℝ) (f : Finset (Fin N)→ℝ) : mean w (fun x ↦ a*f x)=a*mean w f :=by
    unfold mean; rw [mul_sum]; apply sum_congr rfl; intro x _; ring
  have mi (w : Law (Fin N)) (f : Fin N→Finset (Fin N)→ℝ) : mean w (fun x ↦ ∑ i,f i x)=∑ i,mean w (f i) :=by
    unfold mean; simp_rw [mul_sum]; rw [sum_comm]
  unfold energy chainEpoch
  simp only [ma,ms,mi]

private theorem anchor_upper {N} (s : Parameters) (hN : 0<N) :
    energy (chainEpoch N s.c) (anchor N s) (anchor N s)≤s.c+1/(N:ℝ) :=by
  let δ:ℝ:=1/N
  have nn : (N:ℝ)≠0:=by exact_mod_cast hN.ne'
  rw [energy_epoch]
  have di (i : Fin N) :=double_anchor s i.isLt.le
  simp_rw [di,double_anchor s (le_refl N)]
  let F (i : Fin N):=1-(i.val:ℝ)/N
  let E (i : Fin N):=Real.exp (-((i.val:ℝ)/N))
  have part (i : Fin N) : δ*(s.p^2+2*s.p*s.q*F i+s.q^2*E i)=
      δ*s.p^2+2*s.p*s.q*(δ*F i)+s.q^2*(δ*E i):=by ring
  have fin : (∑ i : Fin N,δ)=1:=by simp [δ,nn]
  have mix:=mixed_area hN
  have exp:=exp_area hN
  simp only [neg_div] at exp
  change (∑ i : Fin N,δ*F i)=1/2+δ/2 at mix
  change (∑ i : Fin N,δ*E i)≤1-Real.exp (-1)+δ at exp
  have ex:=mul_le_mul_of_nonneg_left exp (sq_nonneg s.q)
  have rate:=mul_le_mul_of_nonneg_right (show 0≤1-s.q by linarith only [s.pq,s.pos]) (show 0≤δ by dsimp [δ]; positivity)
  have endW:=congrArg (s.p*·) s.wait
  have endT:=congrArg (s.q*·) s.tour
  have cq:=congrArg (s.c*·) s.pq
  have qδ:=congrArg (fun r : ℝ ↦ s.q*r*δ) s.pq
  simp only [div_self nn,neg_div,sub_self,mul_zero,add_zero,neg_one_mul] at *
  change (∑ i : Fin N, δ*(s.p^2+2*s.p*s.q*F i+s.q^2*E i))+s.c*(s.p^2+s.q^2*Real.exp (-1))≤s.c+δ
  simp_rw [part]; rw [sum_add_distrib,sum_add_distrib,←sum_mul,fin,one_mul,←mul_sum univ _ (2*s.p*s.q),←mul_sum univ _ (s.q^2),mix]
  nlinarith only [endW,endT,cq,qδ,rate,ex]

private theorem epoch_psd {N c} (hN : 0<N) (hc : 0≤c) (w : Law (Fin N)) :
    0≤energy (chainEpoch N c) w w :=by
  rw [energy_epoch]
  have h (j : ℕ) : 0≤energy (fun A B : Finset (Fin N) ↦ chain ((j:ℝ)/N) (wordClock A j) (wordClock B j)) w w :=by
    have p:=chain_psd w (wordClock · j) (fun A ↦ wordClock_unit hN A j) ((j:ℝ)/N)
    unfold energy mean; simp only [mul_sum]
    simpa only [chain,mul_assoc] using p
  exact add_nonneg (sum_nonneg (fun i _ ↦ mul_nonneg (by positivity) (h i.val))) (mul_nonneg hc (h N))

private theorem polar {N c} (v a : Law (Fin N)) :
    energy (chainEpoch N c) (fun A ↦ v A-a A) (fun A ↦ v A-a A)=
    energy (chainEpoch N c) v v-2*energy (chainEpoch N c) v a+energy (chainEpoch N c) a a :=by
  let F:=chainEpoch N c
  have sym (A B : Finset (Fin N)) : F A B=F B A:=by simp only [F,chainEpoch,chain_symm _ (wordClock A _) (wordClock B _)]
  have swap:=RendezvousUncross.energy_swap sym a v
  change energy F _ _=energy F v v-2*energy F v a+energy F a a
  unfold energy mean at swap ⊢
  simp only [sub_mul,mul_sub,sum_sub_distrib]
  linarith only [swap]

/-- Arbitrary, possibly interleaved, intraround wait/tour masks satisfy
the optimal integrated epoch inequality. -/
theorem all_masks {N} (s : Parameters) (hN : 0<N) (w : Law (Fin N)) (hw : w∈stdSimplex ℝ (Idx (Fin N))) :
    s.c-1/(N:ℝ)≤energy (epoch N s.c) w w :=by
  have hc : 0≤s.c:=by linarith only [s.low]
  obtain ⟨v,hv,cheap,_⟩:=one_chain hc w hw
  let a:=anchor N s
  have pos:=epoch_psd hN hc (fun A ↦ v A-a A)
  rw [polar] at pos
  have cross : s.c≤energy (chainEpoch N s.c) v a :=by
    have hh:=sum_le_sum (s:=univ) (fun A _ ↦ mul_le_mul_of_nonneg_left (chain_cross s hN A) (hv.1 A))
    rw [←sum_mul,hv.2,one_mul] at hh; exact hh
  have up:=anchor_upper s hN
  change energy (chainEpoch N s.c) a a≤_ at up
  linarith only [pos,cross,up,cheap]

end
end RendezvousEpoch

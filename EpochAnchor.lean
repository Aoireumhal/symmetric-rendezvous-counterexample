module
public import EpochUncross
public import ResponseTarget

/-! Exact cross and self energies of the classical pure-role reference law
for an entire fresh epoch. Includes the finite left-endpoint error. -/
public section
namespace RendezvousEpoch
open Finset RendezvousReply RendezvousUncross RendezvousSubmod RendezvousChain
noncomputable section

@[expose] def anchor (N : ℕ) (s : Parameters) (A : Finset (Fin N)) :=
  (if A=univ then s.p else 0)+(if A=∅ then s.q else 0)

theorem anchor_mean {N} (s : Parameters) (f : Finset (Fin N)→ℝ) :
    mean (anchor N s) f=s.p*f univ+s.q*f ∅ :=by
  simp [mean,anchor,add_mul,sum_add_distrib,ite_mul]
private theorem clock_empty {N} (j : ℕ) : wordClock (∅ : Finset (Fin N)) j=0:=by simp [wordClock,before]
private theorem clock_all {N j} (hj : j≤N) : wordClock (univ : Finset (Fin N)) j=(j:ℝ)/N:=by
  simpa only [compl_empty,clock_empty,zero_add] using wordClock_split hj (∅ : Finset (Fin N))

private theorem vs_anchor {N j} (hN : 0<N) (A : Finset (Fin N)) (s : Parameters) (hj : j≤N) :
    s.p*chain ((j:ℝ)/N) (wordClock A j) (wordClock (univ : Finset (Fin N)) j)+
      s.q*chain ((j:ℝ)/N) (wordClock A j) (wordClock (∅ : Finset (Fin N)) j)=
      clockSurvival s 1 (wordClock Aᶜ j) (wordClock A j) :=by
  let w:=wordClock A j
  let u:=wordClock Aᶜ j
  let t:ℝ:=(j:ℝ)/N
  have wp : 0≤w:=(wordClock_unit hN _ _).1
  have uu : u∈Set.Icc (0:ℝ) 1 :=wordClock_unit hN Aᶜ j
  have spl : w+u=t:=wordClock_split hj A
  have wt : w≤t:=by change 0≤u ∧ u≤1 at uu; linarith only [spl,uu.1]
  rw [clock_all hj,clock_empty]
  change s.p*chain t w t+s.q*chain t w 0=clockSurvival s 1 u w
  simp [chain,clockSurvival,max_eq_right wt,max_eq_left wp,abs_of_nonpos (sub_nonpos.mpr wt),abs_of_nonneg wp,
    max_eq_right (sub_nonneg.mpr uu.2),abs_of_nonneg uu.1,show w-t= -u by linarith only [spl]]
  ring

private theorem chain_cross {N} (s : Parameters) (hN : 0<N) (A : Finset (Fin N)) :
    s.c≤mean (anchor N s) (chainEpoch N s.c A) :=by
  let U:=wordClock Aᶜ N
  let W:=wordClock A N
  let δ:ℝ:=1/N
  let mix (j : ℕ):=clockSurvival s 1 (wordClock Aᶜ j) (wordClock A j)
  have hp : (0:ℝ)<N :=by exact_mod_cast hN
  have equal : mean (anchor N s) (chainEpoch N s.c A)=(∑ i : Fin N,δ*mix i.val)+s.c*mix N :=by
    rw [anchor_mean]; unfold chainEpoch
    rw [mul_add,mul_add,mul_sum,mul_sum]
    have eq (i : Fin N) :=vs_anchor hN A s i.isLt.le
    have endp:=vs_anchor hN A s (le_refl N)
    calc _ = (∑ i : Fin N,δ*(s.p*chain ((i.val:ℝ)/N) (wordClock A i.val) (wordClock (univ : Finset (Fin N)) i.val)+
             s.q*chain ((i.val:ℝ)/N) (wordClock A i.val) (wordClock (∅ : Finset (Fin N)) i.val)))+
             s.c*(s.p*chain ((N:ℝ)/N) W (wordClock (univ : Finset (Fin N)) N)+
             s.q*chain ((N:ℝ)/N) W (wordClock (∅ : Finset (Fin N)) N)) :=by
               simp only [mul_add,sum_add_distrib]; dsimp only [δ,W]; ring_nf
         _ = _ :=by simp_rw [eq]; rw [endp]
  have hu : U∈Set.Icc (0:ℝ) 1:=wordClock_unit hN _ _
  have spl : W+U=1:=by simpa [hp.ne'] using wordClock_split (le_refl N) A
  have s0 : 0≤s.c:=by linarith only [s.low]
  have cont : potentialAfter s 1 U≤s.c*mix N :=by
    unfold mix clockSurvival; change potentialAfter s 1 U≤s.c*(s.p*max 0 (1-U/1)+s.q*(1-W)*Real.exp (-U))
    simp only [potentialAfter,mul_one,one_mul,div_one,max_eq_right (sub_nonneg.mpr hu.2)]
    rw [show 1-W=U by linarith only [spl]]
    nlinarith only [mul_nonneg (mul_nonneg s0 s.pos) (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))]
  rw [equal]
  have h:=any_word_bellman hN A s (a:=1) ⟨by norm_num,le_rfl⟩
  change s.c*1≤(∑ i : Fin N,δ*mix i.val)+potentialAfter s 1 U at h
  linarith only [h,cont]

private theorem telesc (F : ℕ→ℝ) (N) :
    ∑ i : Fin N,(F i.val-F (i.val+1))=F 0-F N :=by
  induction N with
  | zero => simp
  | succ N ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc,Fin.val_last,ih]; ring

private theorem exp_area {N : ℕ} (hN : 0<N) :
    (∑ i : Fin N,(1/(N:ℝ))*Real.exp (-(i.val:ℝ)/N))≤1-Real.exp (-1)+1/N :=by
  let δ:ℝ:=1/N
  let F (j : ℕ):=Real.exp (-(j:ℝ)/N)
  have hp : (0:ℝ)<N:=by exact_mod_cast hN
  have hδ : 0≤δ:=by dsimp [δ]; positivity
  have next (j : ℕ) : F j=Real.exp δ*F (j+1) :=by
    unfold F; rw [←Real.exp_add]; congr 1; dsimp [δ]; push_cast; ring
  have one (j : ℕ) : δ*F (j+1)≤F j-F (j+1) :=by
    have h:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp δ) (Real.exp_pos (-((j+1:ℕ):ℝ)/N)).le
    change (δ+1)*F (j+1)≤Real.exp δ*F (j+1) at h
    rw [←next] at h; linarith only [h]
  have b:=sum_le_sum (s:=univ) (fun i : Fin N ↦ fun _ ↦ one i.val)
  rw [telesc] at b
  have sh:=telesc F N
  rw [sum_sub_distrib] at sh
  have f0 : F 0=1:=by simp [F]
  have fn : F N=Real.exp (-1):=by simp [F,hp.ne']
  rw [f0,fn] at b sh
  change (∑ i : Fin N,δ*F i.val)≤1-Real.exp (-1)+δ
  rw [←mul_sum] at b ⊢
  have z:=congrArg (δ*·) sh
  nlinarith only [b,z,mul_nonneg hδ (Real.exp_pos (-1)).le]

private theorem mixed_area {N : ℕ} (hN : 0<N) :
    ∑ i : Fin N,(1/(N:ℝ))*(1-(i.val:ℝ)/N)=1/2+(1/(N:ℝ))/2 :=by
  let F (i : ℕ) := (i:ℝ)*((i:ℝ)-1)/2
  have eq (i : ℕ) : F i-F (i+1)= -(i:ℝ):=by unfold F; push_cast; ring
  have t:=telesc F N
  simp_rw [eq,sum_neg_distrib] at t
  simp only [F,Nat.cast_zero,zero_mul,zero_div,zero_sub,neg_inj] at t
  have hp : (N:ℝ)≠0:=by exact_mod_cast hN.ne'
  simp only [div_eq_mul_inv,mul_sub,mul_one,one_mul,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←mul_sum,←sum_mul,t]
  field_simp; ring

end
end RendezvousEpoch

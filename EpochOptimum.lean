module
public import EpochReference
public import EpochRenewal
import all EpochEnergy

/-! The full asymptotic value of the common independent fresh-epoch class.
The explicit upper strategy uses independently drawn roles/labels each block. -/
public section
namespace RendezvousEpoch
open Finset Filter RendezvousReply RendezvousUncross RendezvousChain
open scoped ENNReal
noncomputable section

private theorem split_area {n} (w : ScriptLaw n) :
    blockArea w=∑ i : Fin (n+2),(1/(n+2:ℕ):ℝ)*double w.val (within · · i.val) :=by
  let δ:ℝ:=1/(n+2:ℕ)
  let g (x y : Script n) (i : Fin (n+2)):=w.val x*w.val y*(δ*within x y i.val)
  have e : blockArea w=∑ x,∑ y,∑ i,g x y i:=by unfold blockArea double area g; simp only [mul_sum]; rfl
  rw [e]
  have inner (x : Script n) : (∑ y,∑ i,g x y i)=∑ i,∑ y,g x y i:=sum_comm
  simp_rw [inner]; rw [sum_comm]; apply sum_congr rfl; intro i _
  unfold double; simp only [mul_sum]
  apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _; unfold g δ; ring

private theorem upper_step {n} (s : Parameters) :
    blockArea (classicLaw n s)+s.c*blockSurv (classicLaw n s)≤s.c+(1+(1+s.c)*5)/(n+2:ℕ) :=by
  let N:=n+2
  let δ:ℝ:=1/(N:ℝ)
  let F (j : ℕ):=energy (fun A B : Finset (Fin N) ↦ chain ((j:ℝ)/N) (wordClock A j) (wordClock B j)) (anchor N s) (anchor N s)
  let Q (j : ℕ):=double (classicLaw n s).val (within · · j)
  have h0 : 0≤δ:=by dsimp [δ]; positivity
  have hc : 0≤s.c:=by linarith only [s.low]
  have point (j) (hj : j≤N) : Q j≤F j+5/(N:ℝ):=classic_prefix s hj
  have left (i : Fin N) : δ*Q i.val≤δ*F i.val+δ*(5/(N:ℝ)):=by simpa [mul_add] using mul_le_mul_of_nonneg_left (point i.val i.isLt.le) h0
  have sum:=sum_le_sum (s:=univ) (fun i _ ↦ left i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,show (N:ℝ)*δ=1 by dsimp [δ,N]; field_simp,one_mul] at sum
  have fin:=mul_le_mul_of_nonneg_left (point N (le_refl N)) hc
  have ref:=RendezvousEpoch.anchor_upper s (by omega : 0<N)
  rw [RendezvousEpoch.energy_epoch] at ref
  change (∑ i : Fin N,δ*F i.val)+s.c*F N≤s.c+δ at ref
  rw [split_area]; change (∑ i : Fin N,δ*Q i.val)+s.c*Q N≤_
  change _≤s.c+(1+(1+s.c)*5)/(N:ℝ)
  dsimp only [δ] at sum ref ⊢
  simp only [div_eq_mul_inv] at sum fin ref ⊢
  linarith only [sum,fin,ref]

@[expose] def upperError (s : Parameters) (n : ℕ) := (1+(1+s.c)*5)/(2*s.p*s.q*(n+2:ℕ))

theorem explicit_upper {n} (s : Parameters) :
    epochCost (fun _ ↦ classicLaw n s)≤ENNReal.ofReal (s.c+upperError s n) :=by
  let w:=classicLaw n s
  let P : EpochPlan n:= fun _ ↦ w
  have pp : 0<s.p:=by
    by_contra! b; have z:=le_antisymm b s.pos
    have h:=s.wait; rw [z] at h; linarith only [h,s.low,s.pq,z]
  have qq : 0<s.q:=by linarith only [s.pq,s.small]
  have hc : 0<s.c:=by linarith only [s.low]
  have pos : 0≤upperError s n:=by unfold upperError; positivity
  have q:=classic_success (n:=n) s
  have u:=upper_step (n:=n) s
  let E:=s.c+upperError s n
  have en : 0≤E:=add_nonneg hc.le pos
  have loss : (upperError s n)*(2*s.p*s.q)=(1+(1+s.c)*5)/(n+2:ℕ):=by
    unfold upperError; field_simp [pp.ne',qq.ne']
  have bound : blockArea w+E*blockSurv w≤E :=by
    have m:=mul_le_mul_of_nonneg_left q pos
    dsimp [E,w]; nlinarith only [m,loss,u]
  have ind (k : ℕ) : elapsed P k+E*remaining P k≤E:=by
    induction k with
    | zero => simp [elapsed,remaining]
    | succ k ih =>
      have ep : 0≤remaining P k:=by unfold remaining; exact prod_nonneg (fun i _ ↦ (surv_bounds _).1)
      have h:=mul_le_mul_of_nonneg_left bound ep
      have az : elapsed P (k+1)=elapsed P k+remaining P k*blockArea w:=sum_range_succ ..
      have rz : remaining P (k+1)=remaining P k*blockSurv w:=prod_range_succ ..
      rw [az,rz]; nlinarith only [ih,h]
  apply iSup_le; intro k; apply ENNReal.ofReal_le_ofReal
  have ep : 0≤remaining P k:=by unfold remaining; exact prod_nonneg (fun i _ ↦ (surv_bounds _).1)
  change elapsed P k≤E; linarith only [ind k,mul_nonneg en ep]

/-- Optimal common symmetric strategy among all independent fresh epochs,
with an arbitrary and possibly nonstationary within-block schedule law. -/
theorem fresh_value_tendsto :
    Tendsto epochValue atTop (nhds (ENNReal.ofReal Rendezvous.awConstant)) :=by
  let s:=classicalParameters
  rw [parameters_optimal s]
  have ub (n) : epochValue n≤ENNReal.ofReal (s.c+upperError s n):=
    (iInf_le _ (fun _ ↦ classicLaw n s)).trans (explicit_upper s)
  have finite (n) : epochValue n≠⊤:=(lt_of_le_of_lt (ub n) ENNReal.ofReal_lt_top).ne
  have hc : 0≤s.c:=by linarith only [s.low]
  have pp : 0<s.p:=by
    by_contra! b; have z:=le_antisymm b s.pos
    have h:=s.wait; rw [z] at h; linarith only [h,s.low,s.pq,z]
  have qq : 0<s.q:=by linarith only [s.pq,s.small]
  have realLimit : Tendsto (fun n ↦ (epochValue n).toReal) atTop (nhds s.c) :=by
    rw [Metric.tendsto_nhds]; intro ε he
    have ep : 0<ε/2:=by positivity
    obtain ⟨R,hR⟩:=exists_nat_ge ((1+(1+s.c)*5)/(2*s.p*s.q*(ε/2)))
    filter_upwards [all_independent_epochs_lower s (ε/2) ep,eventually_ge_atTop R] with n lower big
    have up : upperError s n≤ε/2:=by
      have v : (0:ℝ)<(n+2:ℕ):=by positivity
      have zz:= (div_le_iff₀ (show 0<2*s.p*s.q*(ε/2) by positivity)).1 (hR.trans (by exact_mod_cast (show R≤n+2 by omega) : (R:ℝ)≤(n+2:ℕ)))
      apply (div_le_iff₀ (show 0<2*s.p*s.q*(n+2:ℕ) by positivity)).2; nlinarith only [zz]
    have lo : s.c-ε/2≤(epochValue n).toReal := (ENNReal.ofReal_le_iff_le_toReal (finite n)).1 (le_iInf (lower ·))
    have hi:=(ENNReal.toReal_mono ENNReal.ofReal_ne_top (ub n))
    have pos : 0≤upperError s n:=by unfold upperError; positivity
    rw [ENNReal.toReal_ofReal (add_nonneg hc pos)] at hi
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith only [lo,hi,up,he]
  have h:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp realLimit
  simpa only [Function.comp_def,ENNReal.ofReal_toReal (finite _)] using h

end
end RendezvousEpoch

module
public import EpochPhysical

/-! Real expected duration of a sequence of independent, fresh-relabelled
epochs. Each epoch may choose its own common distribution of full routes. -/
public section
namespace RendezvousEpoch
open Finset Filter RendezvousReply
open scoped ENNReal
noncomputable section

abbrev EpochPlan (n : ℕ) := ℕ→ScriptLaw n
@[expose] def remaining {n} (P : EpochPlan n) (k : ℕ) := ∏ i∈range k,blockSurv (P i)
@[expose] def elapsed {n} (P : EpochPlan n) (k : ℕ) := ∑ i∈range k,remaining P i*blockArea (P i)
@[expose] def epochCost {n} (P : EpochPlan n) : ℝ≥0∞ :=⨆ k : ℕ,ENNReal.ofReal (elapsed P k)
@[expose] def epochValue (n : ℕ) : ℝ≥0∞ := ⨅ P : EpochPlan n,epochCost P

private theorem rem_unit {n} (P : EpochPlan n) (k : ℕ) : remaining P k∈Set.Icc (0:ℝ) 1 :=by
  induction k with
  | zero => simp [remaining]
  | succ k ih =>
    unfold remaining; rw [prod_range_succ]
    exact ⟨mul_nonneg ih.1 (surv_bounds _).1,(mul_le_mul ih.2 (surv_bounds _).2 (surv_bounds _).1 (by norm_num)).trans_eq (one_mul _)⟩
private theorem rem_antitone {n} (P : EpochPlan n) : Antitone (remaining P) :=by
  apply antitone_nat_of_succ_le
  intro j; change (∏ i∈range (j+1),blockSurv (P i))≤remaining P j
  rw [prod_range_succ]; change remaining P j*blockSurv (P j)≤remaining P j
  exact mul_le_of_le_one_right (rem_unit P j).1 (surv_bounds _).2

theorem horizon_bounds {n L} (s : Parameters) (P : EpochPlan n) (hL : 16≤L) (hlo : L^3≤n+2) (hhi : n+2<(L+1)^3) (k : ℕ) :
    let d:=(1/(n+2:ℕ):ℝ)+(1+s.c)*(5000/(L:ℝ))
    s.c*(1-remaining P k)-(k:ℝ)*d≤elapsed P k ∧ (k:ℝ)*remaining P k/2≤elapsed P k :=by
  let d:=(1/(n+2:ℕ):ℝ)+(1+s.c)*(5000/(L:ℝ))
  have hc : 0≤s.c:=by linarith only [s.low]
  have dp : 0≤d:=by dsimp [d]; positivity
  induction k with
  | zero => simp [remaining,elapsed]
  | succ k ih =>
    have un:=rem_unit P k
    have h:=physical_renewal s (P k) hL hlo hhi
    have h' : s.c-d≤blockArea (P k)+s.c*blockSurv (P k):=by dsimp [d]; linarith only [h]
    have step:=mul_le_mul_of_nonneg_left h' un.1
    have small:=mul_le_mul_of_nonneg_right un.2 dp
    have a:=mul_le_mul_of_nonneg_left (area_floor (P k)) un.1
    have decay:=rem_antitone P (show k≤k+1 by omega)
    have con:=mul_le_mul_of_nonneg_left decay (Nat.cast_nonneg (α:=ℝ) k)
    have r : remaining P (k+1)=remaining P k*blockSurv (P k):=by simp [remaining,prod_range_succ]
    have e : elapsed P (k+1)=elapsed P k+remaining P k*blockArea (P k):=by simp [elapsed,sum_range_succ]
    change s.c*(1-remaining P k)-(k:ℝ)*d≤_ ∧ _ at ih
    change s.c*(1-remaining P (k+1))-((k+1:ℕ):ℝ)*d≤_ ∧ _ 
    rw [e]; push_cast; constructor
    · rw [r]; nlinarith only [ih.1,step,small]
    · nlinarith only [ih.2,a,con,decay]

private theorem uniform_error (s : Parameters) (k : ℕ) {ε : ℝ} (hp : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∃ L : ℕ,16≤L ∧ L^3≤n+2 ∧ n+2<(L+1)^3 ∧
    (k:ℝ)*((1/(n+2:ℕ):ℝ)+(1+s.c)*(5000/(L:ℝ)))≤ε :=by
  let C:ℝ:=(k:ℝ)*(1+(1+s.c)*5000)
  obtain ⟨R,hR⟩:=exists_nat_ge (C/ε)
  let j:=max 16 R
  filter_upwards [eventually_ge_atTop (j^3)] with n hn
  obtain ⟨L,hlo,hhi⟩:=RendezvousPaths.cube_shell (n+2)
  have jl : j≤L :=by by_contra! hh; have p:=Nat.pow_le_pow_left (show L+1≤j by omega) 3; omega
  have hL : 16≤L:=(le_max_left ..).trans jl
  have lp : (0:ℝ)<L:=by exact_mod_cast (show 0<L by omega)
  have nL : L≤n+2:=by have h : L≤L^3 :=Nat.le_pow (by decide); omega
  have rL : (R:ℝ)≤L:=by exact_mod_cast (show R≤L from (le_max_right ..).trans jl)
  have err : C/(L:ℝ)≤ε:= (div_le_iff₀ lp).2 (by have z:=(div_le_iff₀ hp).1 (hR.trans rL); linarith only [z])
  have one:=one_div_le_one_div_of_le lp (by exact_mod_cast nL : (L:ℝ)≤(n+2:ℕ))
  have h:=mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (α:=ℝ) k)
  refine ⟨L,hL,hlo,hhi,?_⟩
  dsimp [C] at err; simp only [div_eq_mul_inv] at err h ⊢
  nlinarith only [h,err]

theorem all_independent_epochs_lower (s : Parameters) :
    ∀ ε : ℝ,0<ε → ∀ᶠ n : ℕ in atTop,∀ P : EpochPlan n,
      ENNReal.ofReal (s.c-ε)≤epochCost P :=by
  intro ε hp
  have hc : 0≤s.c:=by linarith only [s.low]
  obtain ⟨k,hk⟩:=exists_nat_gt (4*s.c*s.c/ε)
  have kp : (0:ℝ)<k:=lt_of_le_of_lt (by positivity) hk
  have rate : 2*s.c*s.c/(k:ℝ)≤ε/2:=by rw [div_le_iff₀ kp]; have he:=(div_lt_iff₀ hp).1 hk; nlinarith only [he]
  filter_upwards [uniform_error s k (show 0<ε/2 by positivity)] with n h
  intro P; obtain ⟨L,hL,hlo,hhi,eq⟩:=h
  obtain ⟨a,b⟩:=horizon_bounds s P hL hlo hhi k
  apply le_trans _ (le_iSup _ k)
  apply ENNReal.ofReal_le_ofReal
  by_cases low : elapsed P k≤s.c
  · have r : remaining P k≤2*s.c/k:=by rw [le_div_iff₀ kp]; nlinarith only [b,low]
    have m:=mul_le_mul_of_nonneg_left r hc
    have loss : s.c*remaining P k≤ε/2:=by convert m.trans _ using 1; ring_nf at rate ⊢; exact rate
    linarith only [a,eq,loss]
  · linarith

theorem fresh_value_lower (s : Parameters) :
    ENNReal.ofReal s.c≤liminf epochValue atTop :=by
  apply le_of_forall_lt
  intro b hb
  obtain ⟨r,hr,hrr⟩:=exists_between hb
  have top : r≠⊤ :=(hrr.trans ENNReal.ofReal_lt_top).ne
  have rr : r.toReal<s.c:=(ENNReal.ofReal_lt_ofReal_iff (by linarith only [s.low])).1 (by simpa [ENNReal.ofReal_toReal top] using hrr)
  have h:=all_independent_epochs_lower s (s.c-r.toReal) (sub_pos.mpr rr)
  apply hr.trans_le
  apply le_liminf_of_le (by isBoundedDefault)
  filter_upwards [h] with n all
  unfold epochValue; apply le_iInf; intro P
  simpa [sub_sub_cancel,ENNReal.ofReal_toReal top] using all P

end
end RendezvousEpoch

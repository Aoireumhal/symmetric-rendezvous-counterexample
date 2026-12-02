module
public import EpochReference
public import ClassicalPair
public import Mathlib.Algebra.BigOperators.Field
import all EpochReference
import all ExchangeError
@[expose] public section
namespace RendezvousClassicalFinite

open Finset Filter Rendezvous RendezvousEpoch RendezvousReply RendezvousSparse RendezvousStars RendezvousExchange
open scoped Topology
noncomputable section

/-- A real two-tour prefix after the initially distinct home visits.
The uniform permutations include the home visit as their first entry.
Conditioning on the home mismatch makes the remaining lists non-home tours. -/
def doubleJoint (n k : ℕ) : ℝ := within (scan n) (scan n) (k + 1)

/-- Independent uniform physical relabelings of two canonical schedules give
the same prefix avoidance probability as one uniform relative permutation. -/
theorem prefix_physical {n : ℕ} (x y : Script n) (j : ℕ) :
    within x y j =
      prob (fun P : Renaming n × Renaming n =>
        ∀ i ∈ prefixSlots j, P.1 (x i) ≠ P.2 (y i)) := by
  let e : (Renaming n × Renaming n) ≃ (Renaming n × Renaming n) :=
    { toFun := fun t => (t.1, t.2.trans t.1.symm)
      invFun := fun t => (t.1, t.2.trans t.1)
      left_inv := by intro t; apply congrArg (Prod.mk t.1); ext i; simp
      right_inv := by intro t; apply congrArg (Prod.mk t.1); ext i; simp }
  let E := fun π : Renaming n => ∀ i ∈ prefixSlots j, x i ≠ π (y i)
  have h (t : Renaming n × Renaming n) :
      (∀ i ∈ prefixSlots j, t.1 (x i) ≠ t.2 (y i)) ↔ True ∧ E (e t).2 := by
    simp [E, e, Equiv.eq_symm_apply]
  rw [prob_congr e (q := fun u => True ∧ E u.2) h, prob_prod (fun _ : Renaming n => True) E]
  have one : prob (fun _ : Renaming n => True) = 1 := by
    simp [prob, Nat.card_eq_fintype_card]
  rw [one,one_mul]
  rfl

private theorem double_bound {n j : ℕ} (hj : j ≤ n+2) :
    |within (scan n) (scan n) j - Real.exp (-(j:ℝ)/(n+2:ℕ))| ≤ 5/(n+2:ℕ) := by
  classical
  let I := prefixSlots (m:=n+2) j
  let S : Finset (Edge (n+2)) := I.image (fun i => (i,i))
  have reg : bounded S 1 := by
    constructor <;> intro r <;> apply card_le_one.mpr <;> intro a ha b hb
    all_goals
      obtain ⟨i,_,rfl⟩ := mem_image.1 (mem_filter.1 ha).1
      obtain ⟨k,_,rfl⟩ := mem_image.1 (mem_filter.1 hb).1
      have e : i=k := (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm
      rw [e]
  have cardS : S.card=j := by
    unfold S
    rw [card_image_of_injective _ (fun i k h => congrArg Prod.fst h),prefix_size hj]
  have eq (π : Renaming n) : hits S π=0 ↔ ∀ i ∈ I, i≠π i := by simp [hits,S]
  have est := sparse_poisson (by omega : 2≤n+2) S reg
  simp_rw [eq] at est
  rw [cardS,show n+2-1=n+1 by omega] at est
  unfold within
  rw [prob_as_sum]
  simp only [Fintype.card_perm,Fintype.card_fin]
  change |(∑ π : Renaming n, if ∀i∈I,i≠π i then (1:ℝ) else 0) /
    ((n+2).factorial:ℝ) - _| ≤ _
  have hn : (0:ℝ)<(n+2:ℕ) := by positivity
  have hp : (0:ℝ)<(n+1:ℕ) := by positivity
  have half : (n+2:ℕ)≤2*((n+1:ℕ):ℝ) := by
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have jj : (j:ℝ)≤(n+2:ℕ) := by exact_mod_cast hj
  have pair : (j:ℝ)/((n+2:ℕ)*(n+1:ℕ):ℝ)≤2/(n+2:ℕ) := by
    rw [div_mul_eq_div_div_swap]
    apply div_le_div_of_nonneg_right _ hn.le
    apply (div_le_iff₀ hp).2
    linarith only [jj,half]
  apply est.trans
  norm_num only [Nat.cast_one,one_mul,mul_one,show (1:ℝ)+2=3 by norm_num]
  simp only [div_eq_mul_inv] at pair ⊢
  linarith only [pair]

private theorem exp_grid_close {N : ℕ} (hp : 0<N) :
    |(∑ k ∈ range N, Real.exp (-(k:ℝ)/N))/(N:ℝ) - (1-Real.exp (-1))|
        ≤ 1/(N:ℝ) := by
  let h : ℝ := 1/(N:ℝ)
  let f (k : ℕ) : ℝ := Real.exp (-(k:ℝ)/N)
  have p : 0<(N:ℝ) := by exact_mod_cast hp
  have one : f 0 = 1 := by simp [f]
  have last : f N = Real.exp (-1) := by
    simp only [f, neg_div]
    rw [div_self p.ne']
  have mono (k : ℕ) : f (k+1) = f k * Real.exp (-h) := by
    dsimp [f,h]
    push_cast
    rw [← Real.exp_add]
    congr 1
    ring
  have lo (k : ℕ) : h*f (k+1) ≤ f k - f (k+1) := by
    have b := Real.add_one_le_exp h
    have q := mul_le_mul_of_nonneg_right b (show 0≤f (k+1) by dsimp [f]; positivity)
    have w : Real.exp h * f (k+1) = f k := by
      rw [mono,mul_comm (Real.exp h),mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
    rw [w] at q
    nlinarith only [q]
  have hi (k : ℕ) : f k - f (k+1) ≤ h*f k := by
    have b := Real.add_one_le_exp (-h)
    have q := mul_le_mul_of_nonneg_right b (show 0≤f k by dsimp [f]; positivity)
    rw [mono]
    nlinarith only [q]
  have delta (j : ℕ) : (∑ k∈range j, (f k - f (k+1))) = f 0 - f j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ,ih]
      ring
  have a := sum_le_sum (s:=range N) (fun k _ => lo k)
  have b := sum_le_sum (s:=range N) (fun k _ => hi k)
  rw [delta,one,last,←mul_sum] at a
  rw [delta,one,last,←mul_sum] at b
  have d : (∑ k∈range N, f k) - (∑ k∈range N, f (k+1)) =
      1-Real.exp (-1) := by
    rw [←sum_sub_distrib,delta,one,last]
  have c : h*(1-Real.exp (-1))≤h := by
    have hh : 0≤h := by dsimp [h]; positivity
    nlinarith only [mul_nonneg hh (Real.exp_pos (-1)).le]
  have scaled := congrArg (fun a : ℝ => h*a) d
  change |(∑ k∈range N,f k)/(N:ℝ) - (1-Real.exp (-1))|≤h
  rw [div_eq_mul_inv,←one_div,mul_comm]
  change |h*(∑ k∈range N,f k) - (1-Real.exp (-1))|≤h
  exact abs_le.mpr ⟨by linarith [show 0≤h by dsimp [h]; positivity], by nlinarith only [a,scaled,c]⟩

/-- Joint survival of the initial home visit and k later visits. The two
role choices are independent. Via prefix_physical the tours are two full
uniform permutations with their first visits serving as the homes. -/
def jointMiss (p : ℝ) (n k : ℕ) : ℝ :=
  p^2 * within (fixed n) (fixed n) (k+1) +
    p*(1-p)*within (fixed n) (scan n) (k+1) +
    p*(1-p)*within (scan n) (fixed n) (k+1) +
    (1-p)^2 * doubleJoint n k

def gate (n : ℕ) : ℝ := 1-1/(n+2:ℕ)

private theorem first_prefix (n : ℕ) : prefixSlots (m:=n+2) 1 = {0} := by
  ext i
  simp only [prefixSlots, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro lt
    apply Fin.ext
    simp only [Fin.val_zero]
    omega
  · rintro rfl
    simp

private theorem positive_prefix_has_zero (n k : ℕ) : (0 : Fin (n+2)) ∈ prefixSlots (k+1) := by
  simp [prefixSlots]

theorem both_wait_joint (n k : ℕ) : within (fixed n) (fixed n) (k+1) = gate n := by
  let x := fixed n
  have h (π : Renaming n) : (∀ i ∈ prefixSlots (k+1), x i ≠ π (x i)) ↔
      ∀ i ∈ prefixSlots 1, x i ≠ π (scan n i) := by
    rw [first_prefix n]
    simp only [mem_singleton, forall_eq]
    constructor
    · exact fun hh => hh 0 (positive_prefix_has_zero n k)
    · exact fun hh i _ => hh
  change prob (fun π : Renaming n => ∀ i ∈ prefixSlots (k+1), x i ≠ π (x i)) = _
  rw [prob_congr (Equiv.refl _) (q := fun π => ∀ i ∈ prefixSlots 1, x i ≠ π (scan n i)) h]
  change within (fixed n) (scan n) 1 = _
  rw [(mixed_exact (show 1≤n+2 by omega)).1]
  simp [gate]

theorem doubleFirst (n : ℕ) : doubleJoint n 0 = gate n := by
  rw [←both_wait_joint n 0]
  unfold doubleJoint within
  rw [Nat.zero_add, first_prefix n]
  simp only [mem_singleton, forall_eq]
  rfl

theorem joint_formula {p : ℝ} {n k : ℕ} (hk : k≤n+1) :
    jointMiss p n k =
      p^2 * gate n + 2*p*(1-p)*(1-((k+1:ℕ):ℝ)/(n+2:ℕ)) +
      (1-p)^2*doubleJoint n k := by
  unfold jointMiss
  obtain ⟨h1,h2⟩ := mixed_exact (n:=n) (j:=k+1) (by omega)
  rw [both_wait_joint,h1,h2]
  ring

/-- The first-visit gate is the same for all role draws. Every positive
prefix in jointMiss includes this gate. -/
theorem first_gate (p : ℝ) (n : ℕ) : jointMiss p n 0 = gate n := by
  rw [joint_formula (by omega), doubleFirst]
  simp only [Nat.zero_add, Nat.cast_one, gate]
  ring

def dArea (n : ℕ) : ℝ :=
  (∑ k ∈ range (n+1), doubleJoint n k)/(n+2:ℕ)

private theorem dArea_close (n : ℕ) :
    |dArea n - (1-Real.exp (-1))|≤7/(n+2:ℕ) := by
  let N := n+2
  let a (k : ℕ) := within (scan n) (scan n) k
  let b (k : ℕ) := Real.exp (-(k:ℝ)/N)
  have err (k : ℕ) (hk : k ∈ range N) :
      |a k-b k|≤5/(N:ℝ) := double_bound (mem_range.mp hk).le
  have E := abs_sum_le_sum_abs (fun k => a k - b k) (range N)
  rw [sum_sub_distrib] at E
  have s := E.trans (sum_le_sum fun k hk => err k hk)
  simp only [sum_const,card_range,nsmul_eq_mul] at s
  have hp : 0<(N:ℝ) := by dsimp [N]; positivity
  have h := div_le_div_of_nonneg_right s hp.le
  rw [mul_div_cancel_left₀ _ hp.ne'] at h
  have ha (x : ℝ) : |x|/(N:ℝ)=|x/(N:ℝ)| := by rw [abs_div, abs_of_pos hp]
  rw [ha, sub_div] at h
  have h0 : a 0 = 1 := by simp [a, within, prefixSlots, prob, Nat.card_eq_fintype_card]
  have z : (∑ k∈range N,a k)/(N:ℝ) = 1/(N:ℝ)+dArea n := by
    rw [show N=n+1+1 by omega, sum_range_succ',h0,add_div]
    unfold dArea doubleJoint
    simp only [a]
    ring
  rw [z] at h
  have g := exp_grid_close (N:=N) (by omega)
  change |(∑ k∈range N,b k)/(N:ℝ) - (1-Real.exp (-1))| ≤ 1/(N:ℝ) at g
  have hw := abs_le.mp h
  have gv := abs_le.mp g
  apply abs_le.mpr
  change -(7/(N:ℝ))≤_ ∧ _≤7/(N:ℝ)
  simp only [div_eq_mul_inv] at hw gv ⊢
  constructor <;> linarith only [hw.1,hw.2,gv.1,gv.2,show 0≤(N:ℝ)⁻¹ by positivity]

def area (p : ℝ) (n : ℕ) : ℝ := (∑ k ∈ range (n+1), jointMiss p n k)/(n+2:ℕ)

def cost (p : ℝ) (n : ℕ) : ℝ := area p n / (gate n - jointMiss p n (n+1))

theorem cost_conditional_ratio (p : ℝ) (n : ℕ) :
    cost p n =
      ((∑ k ∈ range (n+1), jointMiss p n k / gate n)/(n+2:ℕ)) /
        (1 - jointMiss p n (n+1)/gate n) := by
  have pos : 0 < gate n := by
    unfold gate
    have hn : (1:ℝ)<(n+2:ℕ) := by exact_mod_cast (show 1<n+2 by omega)
    exact sub_pos.mpr (div_lt_one (by positivity) |>.2 hn)
  unfold cost area
  rw [←sum_div,div_right_comm _ (gate n)]
  have h : 1 - jointMiss p n (n+1)/gate n =
      (gate n-jointMiss p n (n+1))/gate n := by
    rw [sub_div,div_self pos.ne']
  rw [h,div_div_div_cancel_right₀ pos.ne']


/-- Sum the geometric costs of consecutive rounds under the conditional
renewal law. The one-round law is the physical finite prefix law above. -/
theorem cost_eq_geometric_sum (p : ℝ) (n : ℕ)
    (h0 : 0 ≤ jointMiss p n (n+1) / gate n) (h1 : jointMiss p n (n+1) / gate n < 1) :
    cost p n =
      ∑' m : ℕ, (jointMiss p n (n+1) / gate n)^m *
        ((∑ k ∈ range (n+1), jointMiss p n k / gate n)/(n+2:ℕ)) := by
  rw [cost_conditional_ratio, tsum_mul_right, tsum_geometric_of_lt_one h0 h1]
  ring

private theorem frequency (n : ℕ) :
    (((n+1:ℕ):ℝ)/(n+2:ℕ)) = gate n := by
  unfold gate
  have hp : ((n+2:ℕ):ℝ)≠0 := by positivity
  field_simp
  push_cast
  ring

private theorem mixed_area (n : ℕ) :
    (∑ k ∈ range (n+1), (1-((k+1:ℕ):ℝ)/(n+2:ℕ)))/(n+2:ℕ) = gate n / 2 := by
  rw [sum_sub_distrib, ←sum_div, sum_const, card_range, nsmul_eq_mul, mul_one]
  have identity := sum_range_id_mul_two (n+1)
  have id : (∑ k ∈ range (n+1), (k:ℝ))*2 = ((n+1:ℕ):ℝ)*n := by
    have h := congrArg (fun m : ℕ => (m:ℝ)) identity
    push_cast at h
    simpa using h
  have cast_sum : (∑ k ∈ range (n+1), ((k+1:ℕ):ℝ)) = ((n+1:ℕ):ℝ) * (n+2:ℕ) / 2 := by
    push_cast
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul,mul_one]
    push_cast at id
    push_cast
    linarith only [id]
  rw [cast_sum, ←frequency]
  have hp : ((n+2:ℕ):ℝ)≠0 := by positivity
  field_simp
  ring

theorem area_formula (p : ℝ) (n : ℕ) :
    area p n = p^2*(gate n)^2 + p*(1-p)*gate n + (1-p)^2*dArea n := by
  have eq := sum_congr (s₁:=range (n+1)) (s₂:=range (n+1)) rfl
    (fun k hk => joint_formula (p:=p) (n:=n) (mem_range.mp hk).le)
  unfold area
  rw [eq, sum_add_distrib, sum_add_distrib, ←mul_sum, ←mul_sum, sum_const, card_range,nsmul_eq_mul]
  rw [add_div, add_div]
  simp only [mul_div_assoc]
  rw [mixed_area, ←mul_sum]
  simp only [mul_div_assoc]
  change p^2 * (((n+1:ℕ):ℝ) * (gate n / (n+2:ℕ))) + _ + (1-p)^2*dArea n = _
  have hh := congrArg (gate n * ·) (frequency n)
  rw [show ((↑(n+1:ℕ):ℝ) * (gate n / (n+2:ℕ))) = gate n * (((n+1:ℕ):ℝ)/(n+2:ℕ)) by ring, hh]
  ring

theorem end_formula (p : ℝ) (n : ℕ) :
    jointMiss p n (n+1) = p^2*gate n+(1-p)^2*doubleJoint n (n+1) := by
  rw [joint_formula (by rfl), show n+1+1=n+2 by omega, div_self (by positivity)]
  ring

private theorem inv_tendsto (C : ℝ) :
    Tendsto (fun n : ℕ => C/(n+2:ℕ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n+2:ℕ):ℝ)) atTop atTop := by
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  exact tendsto_const_nhds.div_atTop h

private theorem gate_tendsto : Tendsto gate atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))).sub (inv_tendsto 1)
  change Tendsto (fun n : ℕ => 1 - (1:ℝ)/(n+2:ℕ)) atTop (𝓝 1)
  simpa only [Pi.sub_apply, sub_zero] using h

private theorem dArea_tendsto : Tendsto dArea atTop (𝓝 (1-Real.exp (-1))) := by
  have lim : Tendsto (fun n => dArea n - (1-Real.exp (-1))) atTop (𝓝 0) :=
    squeeze_zero_norm' (Eventually.of_forall (fun n => by simpa only [Real.norm_eq_abs] using dArea_close n))
      (inv_tendsto 7)
  simpa only [sub_add_cancel, zero_add] using lim.add_const (1-Real.exp (-1))

private theorem dEnd_tendsto :
    Tendsto (fun n => doubleJoint n (n+1)) atTop (𝓝 (Real.exp (-1))) := by
  have close (n : ℕ) : |doubleJoint n (n+1) - Real.exp (-1)|≤5/(n+2:ℕ) := by
    unfold doubleJoint
    rw [show n+1+1=n+2 by omega]
    have eq : -(↑(n+2:ℕ):ℝ)/(n+2:ℕ) = -1 := by
      rw [neg_div,div_self (by positivity : ((n+2:ℕ):ℝ)≠0)]
    rw [←eq]
    exact double_bound (by rfl)
  have lim : Tendsto (fun n => doubleJoint n (n+1) - Real.exp (-1)) atTop (𝓝 0) :=
    squeeze_zero_norm' (Eventually.of_forall (fun n => by simpa only [Real.norm_eq_abs] using close n))
      (inv_tendsto 5)
  simpa only [sub_add_cancel, zero_add] using lim.add_const (Real.exp (-1))

/-- The normalized cost of the finite classical round renewal at every fixed
waiting probability p in [0,1) converges to the exact AW ratio. -/
theorem finite_cost_tendsto {p : ℝ} (hp : 0≤p) (hq : p<1) :
    Tendsto (cost p) atTop (𝓝 (awRatio p)) := by
  have hl := gate_tendsto
  have A : Tendsto (area p) atTop
      (𝓝 (p^2 + p*(1-p) + (1-p)^2*(1-Real.exp (-1)))) := by
    have eq : area p = fun n => p^2*(gate n)^2 + p*(1-p)*gate n + (1-p)^2*dArea n :=
      funext (area_formula p)
    rw [eq]
    simpa only [one_pow,mul_one] using
      ((tendsto_const_nhds.mul (hl.pow 2)).add (tendsto_const_nhds.mul hl)).add
        (tendsto_const_nhds.mul dArea_tendsto)
  have B : Tendsto (fun n => jointMiss p n (n+1)) atTop
      (𝓝 (p^2 + (1-p)^2*Real.exp (-1))) := by
    simp_rw [end_formula]
    simpa only [mul_one] using (tendsto_const_nhds.mul hl).add
      (tendsto_const_nhds.mul dEnd_tendsto)
  have exp_lt : Real.exp (-1)<1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have strict := mul_lt_mul_of_pos_left exp_lt (sq_pos_of_pos (sub_pos.mpr hq))
  have nonneg := mul_nonneg hp (sub_pos.mpr hq).le
  have hne : 1-(p^2+(1-p)^2*Real.exp (-1))≠0 := by
    exact (show 0<1-(p^2+(1-p)^2*Real.exp (-1)) by nlinarith only [strict,nonneg]).ne'
  convert A.div (hl.sub B) hne using 1
  · rfl
  · unfold awRatio
    rw [sub_add_eq_sub_sub]

/-- Include the first independent uniform home visit, whose miss probability
is gate n. The subsequent normalized cost is conditional on that miss. -/
def initialVisitCost (p : ℝ) (n : ℕ) : ℝ :=
  1/(n+2:ℕ) + gate n * cost p n

theorem initialVisitCost_tendsto {p : ℝ} (hp : 0≤p) (hq : p<1) :
    Tendsto (initialVisitCost p) atTop (𝓝 (awRatio p)) := by
  have h := (inv_tendsto 1).add (gate_tendsto.mul (finite_cost_tendsto hp hq))
  change Tendsto (fun n : ℕ => 1/(n+2:ℕ) + gate n * cost p n) atTop (𝓝 (awRatio p))
  simpa only [zero_add, one_mul] using h

private theorem ratio_at_classical (s : Parameters) : awRatio s.p = awConstant := by
  rw [parameters_optimal s]
  let d := Real.exp (-1)
  have hp : s.p < 1 := by linarith only [s.small]
  have second : s.q = 1-s.p := by linarith only [s.pq]
  have exp_lt : d < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have qpos : 0 < s.q := by rw [second]; linarith
  have strict := mul_lt_mul_of_pos_left exp_lt (sq_pos_of_pos qpos)
  have nonneg := mul_nonneg s.pos qpos.le
  have den : 1-s.p^2-s.q^2*d≠0 := by
    exact (show 0<1-s.p^2-s.q^2*d by nlinarith only [strict,nonneg,s.pq,congrArg (fun x : ℝ => x^2) s.pq]).ne'
  unfold awRatio
  rw [←second]
  change ((s.p^2+s.p*s.q+s.q^2*(1-d))/(1-s.p^2-s.q^2*d))=s.c
  apply (div_eq_iff den).mpr
  have w := congrArg (s.p * ·) s.wait
  have t := congrArg (s.q * ·) s.tour
  have total := congrArg (s.c * ·) s.pq
  change s.q * (s.p/2+s.q*(1-d)+s.c*s.q*d) = s.q*s.c at t
  nlinarith only [w,t,total]

/-- The finite physical policy, at the minimizing limiting probability,
achieves the coefficient that the published refutation calls awConstant. -/
theorem classical_probability_limit :
    Tendsto (initialVisitCost classicalParameters.p) atTop (𝓝 awConstant) := by
  rw [←ratio_at_classical classicalParameters]
  exact initialVisitCost_tendsto classicalParameters.pos (by linarith only [classicalParameters.small])

end
end RendezvousClassicalFinite

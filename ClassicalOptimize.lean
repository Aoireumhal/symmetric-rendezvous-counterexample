module
public import ClassicalFiniteBridge
import all ClassicalFiniteBridge
@[expose] public section
namespace RendezvousClassicalOptimize
open Finset Filter Rendezvous RendezvousReply RendezvousClassicalFinite
open scoped Topology
noncomputable section

/-- Infimum of the normalized classical renewal costs over waiting choices.
All initial-visit costs in this infimum are finite for at least 50 locations,
as shown by `conditional_end_valid`. -/
def optimizedCost (n : ℕ) : ℝ :=
  sInf ((fun p : ℝ => initialVisitCost p n) '' Set.Ico 0 1)

private def x (n : ℕ) : ℝ := 1 / (n+2:ℕ)
private def D (n : ℕ) : ℝ := doubleJoint n (n+1)
private def d : ℝ := Real.exp (-1)
private def den (p : ℝ) (n : ℕ) := gate n - jointMiss p n (n+1)
private def limDen (p : ℝ) := 1 - p^2 - (1-p)^2*d
private def limA (p : ℝ) := p^2 + p*(1-p) + (1-p)^2*(1-d)

private theorem x_bounds {n : ℕ} (hn : 48≤n) : 0≤x n ∧ x n≤1/50 := by
  constructor
  · unfold x; positivity
  · exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast (show 50≤n+2 by omega))

private theorem dEnd_close (n : ℕ) : |D n-d| ≤ 5*x n := by
  unfold D d doubleJoint x
  rw [show n+1+1=n+2 by omega]
  have e : -(↑(n+2:ℕ):ℝ)/(n+2:ℕ) = -1 := by
    rw [neg_div, div_self (by positivity : ((n+2:ℕ):ℝ)≠0)]
  rw [←e]
  simpa [div_eq_mul_inv] using (double_bound (n:=n) (j:=n+2) le_rfl)

private theorem exp_upper : d < 3/8 := by
  unfold d
  rw [Real.exp_neg, ← one_div]
  apply (div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)).2
  linarith only [Real.exp_one_gt_d9]

private theorem D_nonneg (n : ℕ) : 0≤D n := by
  unfold D doubleJoint RendezvousEpoch.within Rendezvous.prob
  positivity

private theorem dArea_nonneg (n : ℕ) : 0≤dArea n := by
  unfold dArea doubleJoint RendezvousEpoch.within Rendezvous.prob
  positivity

private theorem gate_eq (n : ℕ) : gate n=1-x n := rfl

private theorem gate_bounds {n : ℕ} (hn : 48≤n) : (49/50:ℝ)≤gate n ∧ gate n≤1 := by
  rw [gate_eq]
  obtain ⟨a,b⟩:=x_bounds hn
  constructor <;> linarith

private theorem dGap {n : ℕ} (hn : 48≤n) : (1/2:ℝ) ≤ gate n-D n := by
  have h := (abs_le.mp (dEnd_close n)).2
  linarith only [h, (x_bounds hn).2, exp_upper, (gate_bounds hn).1]

private theorem den_eq (p : ℝ) (n : ℕ) :
    den p n = (1-p)*(gate n*(1+p)-(1-p)*D n) := by
  unfold den
  rw [end_formula]
  unfold D
  ring

private theorem den_lower {p : ℝ} {n : ℕ} (hp : 0≤p) (hq : p≤1) (hn:48≤n) :
    (1-p)/2 ≤ den p n := by
  rw [den_eq]
  have aux : (1/2:ℝ)≤gate n*(1+p)-(1-p)*D n := by
    nlinarith only [dGap hn, mul_nonneg hp (D_nonneg n),
      mul_nonneg hp (show 0≤gate n by linarith only [(gate_bounds hn).1])]
  simpa only [mul_one_div, mul_one] using mul_le_mul_of_nonneg_left aux (sub_nonneg.mpr hq)

private theorem abs_weighted {a b E : ℝ} (ha : 0≤a) (ha1 : a≤1) (hE : 0≤E) (hb : |b|≤E) :
    |a*b|≤E := by
  rw [abs_mul,abs_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left hb ha).trans (by simpa using mul_le_mul_of_nonneg_right ha1 hE)

private theorem area_error {p : ℝ} {n : ℕ} (hp : 0≤p) (hq : p≤1) (hn:48≤n) :
    |area p n-limA p|≤10*x n := by
  rw [area_formula]
  unfold limA
  obtain ⟨e,en⟩:=x_bounds hn
  have hq0 := sub_nonneg.mpr hq
  have hq1 : 1-p≤1 := by linarith
  obtain ⟨g0,g1⟩ := gate_bounds hn
  have g2 : |gate n^2-1| ≤ 2*x n := by
    rw [gate_eq]
    have a := mul_nonneg e (show 0≤2-x n by linarith)
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x n)], by nlinarith [a]⟩
  have g : |gate n-1| ≤ x n := by rw [gate_eq,show 1-x n-1 = -x n by ring,abs_neg,abs_of_nonneg e]
  have w := abs_weighted (sq_nonneg p) (by nlinarith [mul_nonneg hp hq0]) (show 0≤2*x n by positivity) g2
  have m := abs_weighted (mul_nonneg hp hq0) (by nlinarith [sq_nonneg p]) e g
  have a := abs_weighted (sq_nonneg (1-p)) (by nlinarith [mul_nonneg hp hq0])
    (show 0≤7*x n by positivity)
    (show |dArea n-(1-d)|≤7*x n by simpa [d,x,div_eq_mul_inv] using dArea_close n)
  have eq : p^2*gate n^2 + p*(1-p)*gate n + (1-p)^2*dArea n -
      (p^2+p*(1-p)+(1-p)^2*(1-d)) =
    p^2*(gate n^2-1) + p*(1-p)*(gate n-1) + (1-p)^2*(dArea n-(1-d)) := by ring
  rw [eq]
  calc
    _ ≤ (|p^2*(gate n^2-1)| + |p*(1-p)*(gate n-1)|) + |(1-p)^2*(dArea n-(1-d))| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by linarith only [w,m,a]

private theorem den_error {p : ℝ} {n : ℕ} (hp : 0≤p) (hq : p≤1) (hn:48≤n) :
    |den p n-limDen p| ≤ 6*x n := by
  unfold den limDen
  rw [end_formula,gate_eq]
  obtain ⟨e,en⟩:=x_bounds hn
  have q0:=sub_nonneg.mpr hq
  have w := abs_weighted (show 0≤1-p^2 by nlinarith [mul_nonneg hp q0])
    (show 1-p^2≤1 by nlinarith [sq_nonneg p]) e (show |x n|≤x n by rw [abs_of_nonneg e])
  have t := abs_weighted (sq_nonneg (1-p)) (by nlinarith [mul_nonneg hp q0])
    (show 0≤5*x n by positivity) (dEnd_close n)
  change |1-x n - (p^2*(1-x n)+(1-p)^2*D n) - (1-p^2-(1-p)^2*d)|≤_
  rw [show 1-x n - (p^2*(1-x n)+(1-p)^2*D n) - (1-p^2-(1-p)^2*d) =
    -((1-p^2)*x n) + -((1-p)^2*(D n-d)) by ring]
  exact (abs_add_le _ _).trans (by rw [abs_neg,abs_neg]; linarith only [w,t])


private theorem limDen_pos {p : ℝ} (hp : 0≤p) (hq : p<1) : 0<limDen p := by
  unfold limDen
  nlinarith only [mul_lt_mul_of_pos_left (show d<1 by linarith only [exp_upper])
    (sq_pos_of_pos (sub_pos.mpr hq)), mul_nonneg hp (sub_pos.mpr hq).le]

private theorem ideal_lower {p : ℝ} (hp : 0≤p) (hq : p<1) :
    awConstant*limDen p≤limA p := by
  have B : BddBelow (awRatio '' Set.Ico 0 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact div_nonneg
      (show 0≤limA y by
        unfold limA
        have z : 0≤1-d := by linarith only [exp_upper]
        exact add_nonneg (add_nonneg (sq_nonneg y) (mul_nonneg hy.1 (sub_pos.mpr hy.2).le))
          (mul_nonneg (sq_nonneg _) z))
      (limDen_pos hy.1 hy.2).le
  exact (le_div_iff₀ (limDen_pos hp hq)).1 (csInf_le B ⟨p,⟨hp,hq⟩,rfl⟩)

private theorem c_bounds : (4/5:ℝ)≤awConstant ∧ awConstant≤17/20 := by
  rw [parameters_optimal classicalParameters]
  exact ⟨classicalParameters.low,classicalParameters.high⟩

private theorem residual {p : ℝ} {n : ℕ} (hp : 0≤p) (hq : p≤1) (hn:48≤n) :
    |(area p n-awConstant*den p n)-(limA p-awConstant*limDen p)|≤16*x n := by
  have h := abs_weighted (show 0≤awConstant by linarith only [c_bounds.1])
    (show awConstant≤1 by linarith only [c_bounds.2]) (show 0≤6*x n by have := (x_bounds hn).1; positivity)
    (den_error hp hq hn)
  rw [show area p n-awConstant*den p n-(limA p-awConstant*limDen p) =
    (area p n-limA p)-(awConstant*(den p n-limDen p)) by ring]
  exact (abs_sub _ _).trans (by linarith only [area_error hp hq hn,h])

private theorem positive_den {p : ℝ} {n : ℕ} (hp : 0≤p) (hq : p<1) (hn:48≤n) : 0<den p n :=
  (half_pos (sub_pos.mpr hq)).trans_le (den_lower hp hq.le hn)

/-- On the entire optimization domain, the true finite round ends with
conditional survival in [0,1) as soon as there are at least 50 locations.
Thus the original finite-prefix law has a convergent geometric renewal sum. -/
theorem conditional_end_valid {p : ℝ} {n : ℕ} (hp : 0≤p) (hq : p<1) (hn:48≤n) :
    jointMiss p n (n+1)/gate n ∈ Set.Ico (0:ℝ) 1 := by
  have g : 0<gate n := by linarith only [(gate_bounds hn).1]
  refine ⟨?_, (div_lt_one g).2 ?_⟩
  · apply div_nonneg _ g.le
    rw [end_formula]
    exact add_nonneg (mul_nonneg (sq_nonneg _) g.le) (mul_nonneg (sq_nonneg _) (D_nonneg n))
  · have h := positive_den hp hq hn
    unfold den at h
    linarith only [h]

theorem initial_cost_geometric {p : ℝ} {n : ℕ} (hp : 0≤p) (hq : p<1) (hn:48≤n) :
    initialVisitCost p n = 1/(n+2:ℕ) + gate n *
      (∑' m : ℕ, (jointMiss p n (n+1)/gate n)^m *
        ((∑ k ∈ range (n+1),jointMiss p n k/gate n)/(n+2:ℕ))) := by
  obtain ⟨lo,hi⟩:=conditional_end_valid hp hq hn
  unfold initialVisitCost
  rw [cost_eq_geometric_sum p n lo hi]

private theorem cost_nonneg {p : ℝ} {n : ℕ} (hp : 0≤p) (hq : p<1) (hn:48≤n) : 0≤cost p n := by
  apply div_nonneg _ (positive_den hp hq hn).le
  rw [area_formula]
  have gg : 0≤gate n := by linarith only [(gate_bounds hn).1]
  exact add_nonneg
    (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (mul_nonneg hp (sub_pos.mpr hq).le) gg))
    (mul_nonneg (sq_nonneg _) (dArea_nonneg n))

private theorem left_lower {p : ℝ} {n : ℕ} (hp : 0≤p) (hq : p≤3/4) (hn:48≤n) :
    awConstant-128*x n≤cost p n := by
  have q : p<1 := by linarith only [hq]
  have hd : 1/8≤den p n := by linarith only [den_lower hp q.le hn,hq]
  have hi := (abs_le.mp (residual hp q.le hn)).1
  have sc := mul_le_mul_of_nonneg_left hd (show 0≤128*x n by have := (x_bounds hn).1; positivity)
  exact (le_div_iff₀ (positive_den hp q hn)).2 (by nlinarith only [hi,sc,ideal_lower hp q])

private theorem right_lower {p : ℝ} {n : ℕ} (hp : (3/4:ℝ)≤p) (hq : p<1) (hn:48≤n) :
    awConstant≤gate n*cost p n := by
  have p0 : 0≤p := by linarith only [hp]
  have q0 := sub_pos.mpr hq
  have g : 0≤gate n := by linarith only [(gate_bounds hn).1]
  have gp : (49/50:ℝ)^2≤gate n^2 :=
    pow_le_pow_left₀ (by norm_num) (gate_bounds hn).1 2
  have pp : (3/4:ℝ)^2≤p^2 := pow_le_pow_left₀ (by norm_num) hp 2
  have A : p^2*gate n^2≤area p n := by
    rw [area_formula]
    have m := mul_nonneg (mul_nonneg p0 q0.le) g
    have a := mul_nonneg (sq_nonneg (1-p)) (dArea_nonneg n)
    linarith
  have B : den p n≤gate n*(1-p^2) := by
    unfold den
    rw [end_formula]
    change gate n-(p^2*gate n+(1-p)^2*D n)≤_
    nlinarith only [mul_nonneg (sq_nonneg (1-p)) (D_nonneg n)]
  have pd : 0≤1-p^2 := by nlinarith [mul_nonneg p0 q0.le]
  have lhs := mul_le_mul_of_nonneg_left B (show 0≤awConstant by linarith only [c_bounds.1])
  have cap : awConstant*(1-p^2) ≤ (17/20:ℝ)*(7/16) := by
    apply mul_le_mul c_bounds.2 _ pd (by norm_num)
    linarith only [pp]
  have lb : (3/4:ℝ)^2*(49/50:ℝ)^2≤p^2*gate n^2 :=
    mul_le_mul pp gp (sq_nonneg _) (sq_nonneg _)
  have sol : awConstant*den p n≤gate n*area p n := by
    have w := (mul_le_mul_of_nonneg_left cap g)
    have u := (mul_le_mul_of_nonneg_left lb g).trans (mul_le_mul_of_nonneg_left A g)
    calc
      _ ≤ awConstant*(gate n*(1-p^2)) := lhs
      _ = gate n*(awConstant*(1-p^2)) := by ring
      _ ≤ gate n*((17/20:ℝ)*(7/16)) := w
      _ ≤ gate n*((3/4:ℝ)^2*(49/50:ℝ)^2) := mul_le_mul_of_nonneg_left (by norm_num) g
      _ ≤ _ := u
  change awConstant≤gate n*(area p n/den p n)
  rw [←mul_div_assoc]
  exact (le_div_iff₀ (positive_den p0 hq hn)).2 sol

private theorem initial_lower {p : ℝ} {n : ℕ} (hp : 0≤p) (hq : p<1) (hn:48≤n) :
    awConstant-129*x n ≤ initialVisitCost p n := by
  have e := (x_bounds hn).1
  have g : 0≤gate n := by linarith only [(gate_bounds hn).1]
  change _ ≤ x n+gate n*cost p n
  by_cases le : p≤3/4
  · have h := mul_le_mul_of_nonneg_left (left_lower hp le hn) g
    rw [gate_eq] at h ⊢
    nlinarith only [h, e, sq_nonneg (x n), mul_nonneg e (show 0≤1-awConstant by linarith only [c_bounds.2])]
  · have h := right_lower (le_of_not_ge le) hq hn
    linarith only [e,h]

private theorem chosen_upper {n : ℕ} (hn : 48≤n) :
    initialVisitCost classicalParameters.p n ≤ awConstant+129*x n := by
  let p := classicalParameters.p
  have hp : 0≤p := classicalParameters.pos
  have hq : p<1 := by linarith only [classicalParameters.small]
  have qs : p≤3/4 := by linarith only [classicalParameters.small]
  have hd : 1/8≤den p n := by linarith only [den_lower hp hq.le hn,qs]
  have eq : limA p = awConstant*limDen p :=
    (div_eq_iff (limDen_pos hp hq).ne').1 (ratio_at_classical classicalParameters)
  have hi := (abs_le.mp (residual hp hq.le hn)).2
  have sc := mul_le_mul_of_nonneg_left hd (show 0≤128*x n by have := (x_bounds hn).1; positivity)
  have cc : cost p n≤awConstant+128*x n :=
    (div_le_iff₀ (positive_den hp hq hn)).2 (by nlinarith only [hi,sc,eq])
  have u := mul_le_mul_of_nonneg_right (gate_bounds hn).2 (cost_nonneg hp hq hn)
  change x n+gate n*cost p n≤_
  linarith only [u,cc]

theorem optimized_error {n : ℕ} (hn : 48≤n) :
    |optimizedCost n-awConstant|≤129/(n+2:ℕ) := by
  let W := (fun p : ℝ => initialVisitCost p n) '' Set.Ico 0 1
  let p := classicalParameters.p
  have m : initialVisitCost p n ∈ W :=
    ⟨p, ⟨classicalParameters.pos, by linarith only [classicalParameters.small]⟩, rfl⟩
  have lower (y : ℝ) (hy : y ∈ W) : awConstant-129*x n≤y := by
    obtain ⟨k,hk,rfl⟩ := hy
    exact initial_lower hk.1 hk.2 hn
  have u := (csInf_le (show BddBelow W from ⟨_, lower⟩) m).trans (chosen_upper hn)
  have l := le_csInf ⟨_,m⟩ lower
  change |sInf W-awConstant|≤_
  rw [show (129:ℝ)/(n+2:ℕ) = 129*x n by unfold x; ring]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem optimized_cost_tendsto : Tendsto optimizedCost atTop (𝓝 awConstant) := by
  have lim : Tendsto (fun n => optimizedCost n-awConstant) atTop (𝓝 0) :=
    squeeze_zero_norm'
      ((eventually_ge_atTop 48).mono fun _ h => by simpa only [Real.norm_eq_abs] using optimized_error h)
      (inv_tendsto 129)
  simpa only [zero_add,sub_add_cancel] using lim.add_const awConstant

end
end RendezvousClassicalOptimize

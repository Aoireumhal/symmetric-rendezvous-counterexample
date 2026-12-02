module

public import TailBound

/-! Conditional, independent draws of two wait/wander schedules. A finite
bin consists of schedules with nearly equal numbers of waiting steps. -/
public section
namespace RendezvousBins
open Finset RendezvousTail

noncomputable section

@[expose] def mean {α : Type*} [Fintype α] (w f : α → ℝ) := ∑ x, w x * f x

@[expose] def pairMean {α : Type*} [Fintype α] (w : α → ℝ) (f : α → α → ℝ) :=
  ∑ x, ∑ y, w x * w y * f x y

private theorem factor {α : Type*} [Fintype α] (w f g : α → ℝ) :
    pairMean w (fun x y ↦ f x * g y) = mean w f * mean w g := by
  unfold pairMean mean
  rw [sum_mul]
  apply sum_congr rfl; intro x _
  rw [mul_sum]; apply sum_congr rfl; intro y _; ring

private theorem pair_const {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∑ x, w x = 1) (a : ℝ) : pairMean w (fun _ _ ↦ a) = a := by
  simp [pairMean,mul_assoc,← sum_mul,← mul_sum,hw]

theorem linearity {α : Type*} [Fintype α] (w : α → ℝ) (a b : ℝ)
    (f : α → α → ℝ) (hw : ∑ x, w x = 1) :
    pairMean w (fun x y ↦ a + b*f x y) = a + b*pairMean w f := by
  calc
    _ = pairMean w (fun _ _ ↦ a) + b*pairMean w f := by
      unfold pairMean
      simp_rw [mul_add,sum_add_distrib,mul_left_comm (b := b),← mul_sum]
    _ = _ := by rw [pair_const w hw]

theorem pair_le {α : Type*} [Fintype α] (w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    {f g : α → α → ℝ} (h : ∀ x y, f x y ≤ g x y) : pairMean w f ≤ pairMean w g := by
  exact sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦
    mul_le_mul_of_nonneg_left (h x y) (mul_nonneg (hw x) (hw y))

/-- Expected mismatches in one actual step, under independent draws from
one conditional schedule distribution. A binary wait indicator is encoded by 0/1. -/
theorem mixed_step {α : Type*} [Fintype α] (w v : α → ℝ) (hw : ∑ x, w x = 1) :
    pairMean w (fun x y ↦ v x*(1-v y)+(1-v x)*v y) ≤ 1/2 := by
  have hsum : mean w (fun x ↦ 1-v x) = 1-mean w v := by
    simp [mean,mul_sub,sum_sub_distrib,hw]
  unfold pairMean
  simp_rw [mul_add,sum_add_distrib]
  change pairMean w (fun x y ↦ v x*(1-v y)) + pairMean w (fun x y ↦ (1-v x)*v y) ≤ _
  rw [factor, factor, hsum]
  nlinarith [sq_nonneg (mean w v-1/2)]

/-- Fraction of N spent waiting by the first player while the second tours. -/
@[expose] def mixed {α : Type*} {T : ℕ} (N : ℝ) (v : Fin T → α → ℝ) (x y : α) : ℝ :=
  (∑ i, v i x*(1-v i y))/N

theorem mixed_total {α : Type*} [Fintype α] {T : ℕ} (N : ℝ) (hN : 0 < N)
    (v : Fin T → α → ℝ) (w : α → ℝ) (hw : ∑ x, w x = 1) :
    pairMean w (fun x y ↦ mixed N v x y + mixed N v y x) ≤ (T:ℝ)/N/2 := by
  have h : ∀ x y, mixed N v x y + mixed N v y x =
      (∑ i, (v i x*(1-v i y)+(1-v i x)*v i y))/N := by
    intro x y; simp [mixed,← add_div,sum_add_distrib,mul_comm]
  let g := fun i x y ↦ v i x*(1-v i y)+(1-v i x)*v i y
  have exchange (x : α) : (∑ y, ∑ i : Fin T, w x*w y*g i x y) =
      ∑ i : Fin T, ∑ y, w x*w y*g i x y := sum_comm
  have hsum : pairMean w (fun x y ↦ ∑ i : Fin T, g i x y) =
      ∑ i : Fin T, pairMean w (g i) := by
    unfold pairMean; simp_rw [mul_sum,exchange]; rw [sum_comm]
  have hdiv (f : α → α → ℝ) : pairMean w (fun x y ↦ f x y/N) = pairMean w f/N := by
    unfold pairMean; simp_rw [div_eq_mul_inv,← mul_assoc,← sum_mul]
  simp_rw [h]; change pairMean w (fun x y ↦ (∑ i : Fin T, g i x y)/N) ≤ _
  rw [hdiv,hsum]
  calc _ ≤ (∑ _i : Fin T, (1/2:ℝ))/N := by
          apply div_le_div_of_nonneg_right _ hN.le
          exact sum_le_sum fun i _ ↦ mixed_step w (v i) hw
       _ = _ := by simp; ring

/-- The directed imbalance is exactly the difference of the waiting totals. -/
theorem mixed_difference {α : Type*} {T : ℕ} (N : ℝ) (v : Fin T → α → ℝ) (x y : α) :
    mixed N v x y-mixed N v y x = ((∑ i, v i x)-(∑ i, v i y))/N := by
  simp only [mixed,← sub_div,← sum_sub_distrib]
  congr 1; apply sum_congr rfl; intro i _; ring

/-- Independently sampled schedules land in the same bin with probability at least 1/L. -/
theorem same_bin {L : ℕ} (hL : 0 < L) (p : Fin L → ℝ) (h : ∑ i, p i = 1) :
    1/(L:ℝ) ≤ ∑ i, p i^2 := by
  apply (div_le_iff₀ (by exact_mod_cast hL : (0:ℝ)<L)).2
  simpa [h,mul_comm] using sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin L)) p (fun _ ↦ (1:ℝ))

/-- A tangent of the positive-part square, with the exact price for an
imbalance between the two directed kinds of mismatched steps. -/
theorem bin_pointwise {b c A u : ℝ} (hA : 0≤A) (hu : |b-c| ≤ u) :
    2*A*(1-(b+c)/2)-A^2-u^2/4 ≤ max 0 (1-b)*max 0 (1-c) := by
  have hs : (b-c)^2 ≤ u^2 := by
    rw [← sq_abs (b-c)]
    exact pow_le_pow_left₀ (abs_nonneg _) hu _
  rcases le_total b 1 with hb | hb <;> rcases le_total c 1 with hc | hc
  · rw [max_eq_right (by linarith),max_eq_right (by linarith)]
    nlinarith [sq_nonneg ((1-(b+c)/2)-A)]
  · rw [max_eq_right (by linarith),max_eq_left (by linarith)]
    nlinarith [sq_nonneg ((1-(b+c)/2)-A),mul_nonpos_of_nonneg_of_nonpos
      (show 0≤1-b by linarith) (show 1-c≤0 by linarith)]
  · rw [max_eq_left (by linarith),max_eq_right (by linarith)]
    nlinarith [sq_nonneg ((1-(b+c)/2)-A),mul_nonpos_of_nonpos_of_nonneg
      (show 1-b≤0 by linarith) (show 0≤1-c by linarith)]
  · have hm : 2*A*(1-(b+c)/2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith [sq_nonneg A,sq_nonneg u,mul_nonneg (le_max_left 0 (1-b)) (le_max_left 0 (1-c))]

theorem within_bin {α : Type*} [Fintype α] {T : ℕ} {N u : ℝ} (hN : 0 < N)
    (ht : (T:ℝ)/N ≤ 4) (v : Fin T → α → ℝ) (w : α → ℝ)
    (hw : ∑ x, w x = 1) (hwp : ∀ x, 0 ≤ w x)
    (hbin : ∀ x y, |mixed N v x y-mixed N v y x| ≤ u) :
    (1-(T:ℝ)/N/4)^2-u^2/4 ≤ pairMean w (fun x y ↦
      max 0 (1-mixed N v x y)*max 0 (1-mixed N v y x)) := by
  let A := 1-(T:ℝ)/N/4
  have hp : 0≤A := by dsimp [A]; linarith
  have top := mixed_total N hN v w hw
  have hb := pair_le w hwp (fun x y ↦ bin_pointwise hp (hbin x y))
  have hre : ∀ x y, 2*A*(1-(mixed N v x y+mixed N v y x)/2)-A^2-u^2/4 =
      (2*A-A^2-u^2/4)+(-A)*(mixed N v x y+mixed N v y x) := by intro x y; ring
  simp_rw [hre] at hb
  rw [linearity w _ _ _ hw] at hb
  have hm := mul_le_mul_of_nonneg_left top hp
  dsimp [A] at hm hb
  nlinarith only [hm,hb]

end

@[expose] def trialBins : List ℚ := [3,4,5,6,8,10,12,16,24,32]
@[expose] def extraHeight (j : Nat) : Int :=
  let t : ℚ := (j:ℚ)/32
  let score := fun L : ℚ ↦ rExp t / L *((1-t/4)^2-t^2/(4*L^2))
  (100000*(trialBins.map score).foldl max 0).floor

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem extra_area : ∑ j ∈ Finset.range 64, extraHeight (65+j) = 5930 := by decide +kernel

end RendezvousBins

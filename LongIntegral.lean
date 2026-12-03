module

public import LongClock
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
namespace RendezvousLong
open Finset Set MeasureTheory Rendezvous Filter
open scoped Topology

noncomputable section

theorem profile_continuous {T : ℕ} (a b : Word T) (j : ℕ) :
    Continuous (continuousProfile a b j) := by
  unfold continuousProfile
  split_ifs <;> fun_prop

theorem profile_antitone {T : ℕ} (a b : Word T) (j : ℕ) :
    AntitoneOn (continuousProfile a b j) (Icc 0 1) := by
  have factor (u v : Word T) (x y : ℝ) (hy : y ≤ 1) (hxy : x ≤ y) :
      let f := fun z : ℝ => 3-(pastGroups u v j).card-(if fresh u v j then z else 0)
      0 ≤ f y ∧ f y ≤ f x := by
    dsimp
    have c : (pastGroups u v j).card ≤ 3 := by simpa using card_le_univ (pastGroups u v j)
    split_ifs with h
    · obtain ⟨_,g,_,_,_,no⟩ := h
      have le : (pastGroups u v j).card+1 ≤ 3 := by
        simpa [card_insert_of_notMem no] using card_le_univ (insert g (pastGroups u v j))
      have le' : ((pastGroups u v j).card:ℝ)+1 ≤ 3 := by exact_mod_cast le
      constructor <;> linarith
    · have c' : ((pastGroups u v j).card:ℝ) ≤ 3 := by exact_mod_cast c
      constructor <;> linarith
  intro x hx y hy hxy
  obtain ⟨a0,ale⟩ := factor a b x y hy.2 hxy
  obtain ⟨b0,ble⟩ := factor b a x y hy.2 hxy
  unfold continuousProfile
  apply mul_le_mul
  · exact div_le_div_of_nonneg_right (mul_le_mul ale ble b0 (a0.trans ale)) (by norm_num)
  · apply Real.exp_le_exp.mpr
    split_ifs <;> linarith
  · positivity
  · exact div_nonneg (mul_nonneg (a0.trans ale) (b0.trans ble)) (by norm_num)

/-- An explicit left-rectangle error for a decreasing continuous curve. -/
theorem left_grid_le_integral {f : ℝ → ℝ} (hc : Continuous f)
    (hm : AntitoneOn f (Icc 0 1)) {L : ℕ} (hL : 0 < L) :
    (∑ i ∈ range L, f ((i:ℝ)/L) / L) ≤
      (∫ x in (0:ℝ)..1, f x) + (f 0 - f 1) / L := by
  have lp : (0:ℝ) < L := by exact_mod_cast hL
  have step (i : ℕ) (hi : i < L) :
      f ((i+1:ℝ)/L) / L ≤ ∫ x in (i:ℝ)/L..(i+1:ℝ)/L, f x := by
    have ord : (i:ℝ)/L ≤ (i+1:ℝ)/L := by gcongr; linarith
    have top : (i+1:ℝ)/L ≤ 1 := (div_le_one lp).mpr (by exact_mod_cast hi)
    have lower : 0 ≤ (i:ℝ)/L := by positivity
    have mono (x : ℝ) (hx : x ∈ Icc ((i:ℝ)/L) ((i+1:ℝ)/L)) :
        f ((i+1:ℝ)/L) ≤ f x :=
      hm ⟨lower.trans hx.1,hx.2.trans top⟩ ⟨lower.trans ord,top⟩ hx.2
    have cmp := intervalIntegral.integral_mono_on (μ := volume) ord
      (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _) mono
    rw [intervalIntegral.integral_const, smul_eq_mul] at cmp
    convert cmp using 1
    field_simp
    ring
  have gridPrefix : ∀ m ≤ L, (∑ i ∈ range m, f ((i:ℝ)/L) / L) ≤
      (∫ x in (0:ℝ)..(m:ℝ)/L, f x) + (f 0 - f ((m:ℝ)/L)) / L := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hmL
      have ml : m < L := by omega
      have old := ih (Nat.le_of_lt ml)
      have add := step m ml
      rw [sum_range_succ, Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 ((m:ℝ)/L))
        (hc.intervalIntegrable ((m:ℝ)/L) ((m+1:ℝ)/L))]
      rw [sub_div] at old ⊢
      linarith
  simpa [ne_of_gt lp] using gridPrefix L le_rfl

def continuousArea {T : ℕ} (w : Word T → ℝ) : ℝ :=
  ∑ s : Fin T, ∑ a, ∑ b, (w a * w b) *
    (∫ x in (0:ℝ)..1, continuousProfile a b s.val x)

def rectangleLoss {T : ℕ} (w : Word T → ℝ) : ℝ :=
  ∑ s : Fin T, ∑ a, ∑ b, (w a * w b) *
    (continuousProfile a b s.val 0 - continuousProfile a b s.val 1)

def continuousEnd {T : ℕ} (w : Word T → ℝ) : ℝ :=
  ∑ a, ∑ b, (w a * w b) * continuousProfile a b T 0

theorem upperEnd_integral_form {T L : ℕ} (hL : 0 < L)
    (r : ℕ) (w : Word T → ℝ) :
    upperEnd L r w = continuousEnd w + prefixError T L r := by
  unfold upperEnd mixture continuousEnd
  simp_rw [profile_lattice hL (Nat.zero_le L), Nat.cast_zero, zero_div]

theorem upperArea_integral_bound {T L : ℕ} (hL : 0 < L) (r : ℕ)
    (w : Word T → ℝ) (hw : ∀ a, 0 ≤ w a) :
    upperArea L r w ≤
      ((L:ℝ) * continuousArea w + rectangleLoss w + (T:ℝ)*L*prefixError T L r) /
        ((gameIndex L+r+2:ℕ):ℝ) := by
  have lp : (0:ℝ) < L := by exact_mod_cast hL
  have pair (s : Fin T) (a b : Word T) :
      (∑ i : Fin L, profile L a b s.val i.val) ≤
        (L:ℝ) * (∫ x in (0:ℝ)..1, continuousProfile a b s.val x) +
          (continuousProfile a b s.val 0 - continuousProfile a b s.val 1) := by
    have h := left_grid_le_integral (profile_continuous a b s.val)
      (profile_antitone a b s.val) hL
    rw [← sum_div, ← Fin.sum_univ_eq_sum_range] at h
    simp_rw [profile_lattice hL (Nat.le_of_lt (Fin.isLt _))]
    have multiplied := (div_le_iff₀ lp).mp h
    convert multiplied using 1
    field_simp
  unfold upperArea
  apply div_le_div_of_nonneg_right _ (by positivity)
  have size : Fintype.card (Moment T L) = T * L := by simp [Moment]
  simp only [Fintype.sum_prod_type, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, size, Nat.cast_mul]
  apply add_le_add_left
  unfold mixture continuousArea rectangleLoss
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro s _
  rw [mul_sum, ← sum_add_distrib]
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  rw [mul_sum, ← sum_add_distrib]
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  rw [← mul_sum]
  calc
    _ ≤ (w a * w b) *
        ((L:ℝ) * (∫ x in (0:ℝ)..1, continuousProfile a b s.val x) +
          (continuousProfile a b s.val 0 - continuousProfile a b s.val 1)) :=
      mul_le_mul_of_nonneg_left (pair s a b) (mul_nonneg (hw a) (hw b))
    _ = _ := by ring

/-- Finite physical values are bounded by the continuous integral expression
with explicit corrections for both rectangle sampling and renewal. -/
theorem padded_value_of_continuous_area {T L : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T*L)
    (w : Word T → ℝ) (hw : ∀ a, 0 ≤ w a) (total : ∑ a,w a=1) (r : ℕ)
    (ready : continuousEnd w + prefixError T L r < 1) :
    value (gameIndex L+r)/(gameIndex L+r+2:ℕ) ≤
      ENNReal.ofReal
        ((((L:ℝ) * continuousArea w + rectangleLoss w + (T:ℝ)*L*prefixError T L r) /
          ((gameIndex L+r+2:ℕ):ℝ)) /
          (1 - (continuousEnd w + prefixError T L r))) := by
  have pos : 0 < L := by omega
  have he := upperEnd_integral_form pos r w
  apply (padded_value_of_mixture hL hT w hw total r (he.symm ▸ ready)).trans
  rw [he]
  exact ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (upperArea_integral_bound pos r w hw) (by linarith))

def integralBound {T : ℕ} (w : Word T → ℝ) (r L : ℕ) : ℝ :=
  ((continuousArea w + rectangleLoss w / L + (T:ℝ)*prefixError T L r) /
    (3 + ((1:ℝ)+r)/L)) / (1 - (continuousEnd w + prefixError T L r))

theorem prefixError_limit (T r : ℕ) :
    Tendsto (fun L => prefixError T L r) atTop (𝓝 0) := by
  have castTop : Tendsto (fun L : ℕ => (L:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have denominatorTop : Tendsto (fun L : ℕ => 3 * (L:ℝ) + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro x
    filter_upwards [tendsto_atTop.1 castTop x, tendsto_atTop.1 castTop 0] with L hl hn
    linarith
  unfold prefixError
  simp only [div_eq_mul_inv]
  simpa using (tendsto_inv_atTop_zero.comp denominatorTop).const_mul
    ((T:ℝ)^2+13*T+3+r)

theorem integralBound_limit {T : ℕ} (w : Word T → ℝ) (r : ℕ)
    (ready : continuousEnd w < 1) :
    Tendsto (integralBound w r) atTop
      (𝓝 ((continuousArea w / 3) / (1 - continuousEnd w))) := by
  have castTop : Tendsto (fun L : ℕ => (L:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have inv0 : Tendsto (fun L : ℕ => (L:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp castTop
  have err0 := prefixError_limit T r
  have numerator : Tendsto
      (fun L : ℕ => continuousArea w + rectangleLoss w / L + (T:ℝ)*prefixError T L r)
      atTop (𝓝 (continuousArea w)) := by
    simpa [div_eq_mul_inv] using
      ((inv0.const_mul (rectangleLoss w)).const_add (continuousArea w)).add
        (err0.const_mul (T:ℝ))
  have normDenom : Tendsto (fun L : ℕ => 3 + ((1:ℝ)+r)/L) atTop (𝓝 3) := by
    simpa [div_eq_mul_inv] using (inv0.const_mul ((1:ℝ)+r)).const_add 3
  have renewalDenom : Tendsto (fun L => 1 - (continuousEnd w + prefixError T L r))
      atTop (𝓝 (1 - continuousEnd w)) := by
    simpa using (err0.const_add (continuousEnd w)).const_sub 1
  exact (numerator.div normDenom (by norm_num)).div renewalDenom (by linarith)

/-- Every upper target strictly above the continuous renewal ratio bounds
all sufficiently large physical boards in each fixed padding class. -/
theorem eventually_value_le_integral_target {T : ℕ} (hT : 1 ≤ T)
    (w : Word T → ℝ) (hw : ∀ a, 0 ≤ w a) (total : ∑ a,w a=1)
    (r : ℕ) (ready : continuousEnd w < 1)
    {c : ℝ} (target : (continuousArea w / 3) / (1 - continuousEnd w) < c) :
    ∀ᶠ L : ℕ in atTop, value (gameIndex L+r)/(gameIndex L+r+2:ℕ) ≤ ENNReal.ofReal c := by
  have err0 := prefixError_limit T r
  have readyEventually : ∀ᶠ L : ℕ in atTop, continuousEnd w + prefixError T L r < 1 :=
    ((show Tendsto (fun L => continuousEnd w + prefixError T L r) atTop (𝓝 (continuousEnd w)) by
      simpa using err0.const_add (continuousEnd w))).eventually_lt_const ready
  filter_upwards [eventually_ge_atTop (2:ℕ), readyEventually,
    (integralBound_limit w r ready).eventually_lt_const target] with L hL hready htarget
  have hprod : 2 ≤ T*L := by simpa using Nat.mul_le_mul hT hL
  have lp : 0 < L := by omega
  have lr : (L:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt lp)
  have size : gameIndex L+r+2 = 3*L+1+r := by unfold gameIndex; omega
  have scale :
      (((L:ℝ) * continuousArea w + rectangleLoss w + (T:ℝ)*L*prefixError T L r) /
          ((gameIndex L+r+2:ℕ):ℝ)) =
      (continuousArea w + rectangleLoss w / L + (T:ℝ)*prefixError T L r) /
        (3 + ((1:ℝ)+r)/L) := by
    rw [size]
    push_cast
    field_simp
    ring
  have bound := padded_value_of_continuous_area hL hprod w hw total r hready
  rw [scale] at bound
  exact bound.trans (ENNReal.ofReal_le_ofReal htarget.le)

/-- The continuous renewal upper bound transfers to all board sizes. -/
theorem eventually_value_le_integral_target_all_sizes {T : ℕ} (hT : 1 ≤ T)
    (w : Word T → ℝ) (hw : ∀ a, 0 ≤ w a) (total : ∑ a,w a=1)
    (ready : continuousEnd w < 1)
    {c : ℝ} (target : (continuousArea w / 3) / (1 - continuousEnd w) < c) :
    ∀ᶠ n : ℕ in atTop, value n/(n+2:ℕ) ≤ ENNReal.ofReal c := by
  have classBound (r : ℕ) := eventually_value_le_integral_target hT w hw total r ready target
  have classes : ∀ᶠ L : ℕ in atTop, ∀ r < 3,
      value (gameIndex L+r)/(gameIndex L+r+2:ℕ) ≤ ENNReal.ofReal c := by
    filter_upwards [classBound 0, classBound 1, classBound 2] with L a b d
    intro r hr
    interval_cases r
    · exact a
    · exact b
    · exact d
  obtain ⟨m,hm⟩ := eventually_atTop.1 classes
  apply eventually_atTop.2
  refine ⟨3*m+2, ?_⟩
  intro n hn
  let L := (n+1)/3
  let r := (n+1)%3
  have large : m ≤ L := by dsimp [L]; omega
  have small : r < 3 := by dsimp [r]; omega
  have size : gameIndex L+r = n := by dsimp [gameIndex,L,r]; omega
  simpa only [size] using hm L large r small

end
end RendezvousLong

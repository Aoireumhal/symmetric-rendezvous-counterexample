module

public import EpochEmbed
public import EpochOptimum

/-! A fresh private renaming in each epoch can be performed by both players
in the actual game with a single unknown global permutation. -/

public section
namespace RendezvousEpoch

open Finset Filter Rendezvous RendezvousReply
open scoped ENNReal
noncomputable section

private def renamedRoute {n : ℕ} (t : Script n × Renaming n) : Script n :=
  fun i ↦ t.2 (t.1 i)

private def renamedWeight {n : ℕ} (P : EpochPlan n) (j : ℕ)
    (t : Script n × Renaming n) : ℝ :=
  (P j).val t.1 / (Fintype.card (Renaming n) : ℝ)

private theorem renamedWeight_nonneg {n : ℕ} (P : EpochPlan n) (j : ℕ)
    (t : Script n × Renaming n) : 0 ≤ renamedWeight P j t :=
  div_nonneg ((P j).property.1 _) (Nat.cast_nonneg _)

private theorem renamedWeight_total {n : ℕ} (P : EpochPlan n) (j : ℕ) :
    ∑ t, renamedWeight P j t = 1 := by
  unfold renamedWeight
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have hp : (Fintype.card (Renaming n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have e (x : Script n) : (Fintype.card (Renaming n) : ℝ) *
      ((P j).val x / (Fintype.card (Renaming n) : ℝ)) = (P j).val x := by field_simp
  simp_rw [e]
  exact (P j).property.2

/-- Implementation in the actual game of a specified independent fresh-epoch
plan. The new numbering is private to each player, so no shared randomness is used. -/
def targetEpochPlan {n : ℕ} (P : EpochPlan n) : Strategy n :=
  independentEpochs renamedRoute (renamedWeight P)
    (renamedWeight_nonneg P) (renamedWeight_total P)

private def relativeLabels {n : ℕ} (π : Renaming n) :
    (Renaming n × Renaming n) ≃ (Renaming n × Renaming n) where
  toFun t := (t.1, (t.2.trans π).trans t.1.symm)
  invFun t := (t.1, (t.2.trans t.1).trans π.symm)
  left_inv t := by
    apply congrArg (Prod.mk t.1)
    ext i
    simp
  right_inv t := by
    apply congrArg (Prod.mk t.1)
    ext i
    simp

private def renamedMiss {n : ℕ} (x y : Script n) (π : Renaming n) (h : ℕ)
    (t : Renaming n × Renaming n) : Prop :=
  ∀ i : Fin (n + 2), i.val < h → t.1 (x i) ≠ π (t.2 (y i))

private theorem renamedMiss_prob {n : ℕ} (x y : Script n) (π : Renaming n) (h : ℕ) :
    Rendezvous.prob (renamedMiss x y π h) = within x y h := by
  let e := relativeLabels π
  let E := fun θ : Renaming n ↦ ∀ i ∈ prefixSlots h, x i ≠ θ (y i)
  have hE (t : Renaming n × Renaming n) : renamedMiss x y π h t ↔ True ∧ E (e t).2 := by
    change (∀ i : Fin (n + 2), i.val < h → t.1 (x i) ≠ π (t.2 (y i))) ↔
      True ∧ ∀ i ∈ prefixSlots h, x i ≠ t.1.symm (π (t.2 (y i)))
    simp [prefixSlots, Equiv.eq_symm_apply]
  rw [Rendezvous.prob_congr e (q := fun u ↦ True ∧ E u.2) hE, prob_prod (fun _ : Renaming n ↦ True) E]
  have hu : Rendezvous.prob (fun _ : Renaming n ↦ True) = 1 := by
    simp [Rendezvous.prob, Nat.card_eq_fintype_card]
  rw [hu, one_mul]
  rfl

private theorem renamed_score {n : ℕ} (P : EpochPlan n) (j : ℕ) (π : Renaming n) (h : ℕ) :
    conditionalMiss renamedRoute (renamedWeight P j) π h =
      double (P j).val (within · · h) := by
  classical
  let D : ℝ := Fintype.card (Renaming n)
  let w := (P j).val
  let F (x y : Script n) (σ τ : Renaming n) :=
    (w x / D) * (w y / D) * (if renamedMiss x y π h (σ, τ) then (1 : ℝ) else 0)
  have expand : conditionalMiss renamedRoute (renamedWeight P j) π h =
      ∑ x : Script n, ∑ σ : Renaming n, ∑ y : Script n, ∑ τ : Renaming n, F x y σ τ := by
    unfold conditionalMiss
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro σ _
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro τ _
    dsimp only [F, renamedWeight, D, w]
    have he : (∀ i : Fin (n + 2), i.val < h →
        renamedRoute (x, σ) i ≠ π (renamedRoute (y, τ) i)) ↔
        renamedMiss x y π h (σ, τ) := Iff.rfl
    by_cases H : renamedMiss x y π h (σ, τ)
    · rw [ite_eq_left (he.mpr H), ite_eq_left H]
    · rw [ite_eq_right (fun hr ↦ H (he.mp hr)), ite_eq_right H]
  rw [expand]
  have swap (x : Script n) : (∑ σ : Renaming n, ∑ y : Script n, ∑ τ, F x y σ τ) =
      ∑ y : Script n, ∑ σ : Renaming n, ∑ τ, F x y σ τ := sum_comm
  simp_rw [swap]
  unfold double
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  have hprob := renamedMiss_prob x y π h
  rw [RendezvousStars.prob_as_sum, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type] at hprob
  change (∑ σ, ∑ τ, F x y σ τ) = w x * w y * within x y h
  rw [← hprob]
  change (∑ σ, ∑ τ, F x y σ τ) =
    w x * w y * ((∑ σ : Renaming n, ∑ τ : Renaming n,
      if renamedMiss x y π h (σ, τ) then (1 : ℝ) else 0) / (D * D))
  simp only [F, ← mul_sum]
  ring

/-- The fresh-epoch survival recurrence holds in the single-labeling model. -/
theorem targetEpochPlan_survival {n m h : ℕ} (P : EpochPlan n) (hh : h < n + 2) :
    survival (targetEpochPlan P) (m * (n + 2) + h) =
      remaining P m * double (P m).val (within · · h) := by
  unfold targetEpochPlan
  rw [independentEpochs_survival renamedRoute (renamedWeight P) _ _ hh]
  simp_rw [renamed_score]
  unfold remaining blockSurv
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ double (P i).val (within · · (n + 2))) m]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have hp : (Fintype.card (Renaming n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_div_cancel_left₀ _ hp


private theorem blockAverage {n : ℕ} (w : ScriptLaw n) :
    (∑ h : Fin (n + 2), double w.val (within · · h.val) / (n + 2 : ℕ)) = blockArea w := by
  let N := n + 2
  let F (x y : Script n) (h : Fin N) :=
    w.val x * w.val y * ((1 / (N : ℝ)) * within x y h.val)
  have right : blockArea w = ∑ x, ∑ y, ∑ h, F x y h := by
    unfold blockArea double area F
    simp only [mul_sum, N]
  have switch (x : Script n) : (∑ y, ∑ h, F x y h) = ∑ h, ∑ y, F x y h :=
    sum_comm
  rw [right]
  simp_rw [switch]
  rw [sum_comm (s := (univ : Finset (Script n))) (t := (univ : Finset (Fin N)))]
  apply sum_congr rfl
  intro h _
  unfold double
  simp only [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  unfold F
  ring

private theorem survival_nonneg {n k : ℕ} (S : Strategy n) : 0 ≤ survival S k := by
  unfold survival Rendezvous.prob
  exact sum_nonneg (fun x _ ↦ sum_nonneg (fun y _ ↦ mul_nonneg
    (mul_nonneg (S.nonneg k x) (S.nonneg k y)) (by positivity)))

/-- Real expected time in the target game, divided by the number of locations,
equals the normalized renewal cost of the fresh-epoch plan. -/
theorem targetEpochPlan_cost {n : ℕ} (P : EpochPlan n) :
    expected (targetEpochPlan P) / ↑(n + 2 : ℕ) = epochCost P := by
  let N := n + 2
  let : NeZero N := ⟨by omega⟩
  have hp : (0 : ℝ) < (N : ℕ) := by dsimp [N]; positivity
  let S := targetEpochPlan P
  change expected S / ↑N = _
  have left : expected S / ↑N = ∑' k, ENNReal.ofReal (survival S k / (N : ℝ)) := by
    unfold expected
    have eq (k : ℕ) : ENNReal.ofReal (survival S k / (N : ℝ)) =
        ENNReal.ofReal (survival S k) / ↑N := by
      rw [ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_natCast]
    simp_rw [eq]
    simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
  rw [left, ← (Nat.divModEquiv N).symm.tsum_eq, tsum_prod']
  simp only [Nat.divModEquiv_symm_apply, tsum_fintype]
  have atEpoch (m : ℕ) :
      (∑ h : Fin N, ENNReal.ofReal (survival S (m * N + h.val) / (N : ℝ))) =
        ENNReal.ofReal (remaining P m * blockArea (P m)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ div_nonneg (survival_nonneg S) hp.le)]
    congr 1
    have each (i : Fin N) :
        survival S (m * N + i.val) / (N : ℝ) =
          remaining P m * (double (P m).val (within · · i.val) / (N : ℝ)) := by
      rw [show survival S (m * N + i.val) = _ from targetEpochPlan_survival P i.isLt,
        mul_div_assoc]
    simp_rw [each]
    rw [← mul_sum]
    exact congrArg (remaining P m * ·) (blockAverage (P m))
  simp_rw [atEpoch]
  rw [ENNReal.tsum_eq_iSup_nat]
  unfold epochCost elapsed
  congr 1
  funext k
  symm
  apply ENNReal.ofReal_sum_of_nonneg
  intro i _
  have hr : 0 ≤ remaining P i := by
    unfold remaining
    exact prod_nonneg (fun j _ ↦ (surv_bounds _).1)
  exact mul_nonneg hr ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (area_floor _))

/-- The unrestricted target value is bounded by the attainable optimal
fresh-epoch value on every finite graph. -/
theorem target_value_le_fresh_value (n : ℕ) :
    Rendezvous.value n / ↑(n + 2 : ℕ) ≤ epochValue n := by
  apply le_iInf
  intro P
  rw [← targetEpochPlan_cost P, div_eq_mul_inv, div_eq_mul_inv]
  gcongr
  exact iInf_le _ (targetEpochPlan P)

/-- The classical upper bound for the unrestricted strategy space in Target. -/
theorem target_limsup_upper :
    Filter.limsup (fun n : ℕ ↦ Rendezvous.value n / ↑(n + 2 : ℕ)) atTop ≤
      ENNReal.ofReal Rendezvous.awConstant :=
  (limsup_le_limsup (Eventually.of_forall target_value_le_fresh_value)).trans_eq
    fresh_value_tendsto.limsup_eq

end
end RendezvousEpoch

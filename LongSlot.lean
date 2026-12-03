module

public import LongEighteenNumeric
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace RendezvousLong
open Finset Set MeasureTheory

noncomputable section

private theorem exp_part (D : ℕ) :
    Real.exp (-(D:ℝ)/3) = eighteenExp^D := by
  rw [eighteenExp, ← Real.exp_nat_mul]
  congr 1
  ring

private theorem integral_exp_third :
    (∫ x in (0:ℝ)..1, Real.exp (-x/3)) = 3*(1-eighteenExp) := by
  have hc : Continuous (fun x : ℝ => Real.exp (-x/3)) := by fun_prop
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => -3*Real.exp (-y/3)) (Real.exp (-x/3)) x := by
    convert ((Real.hasDerivAt_exp _).comp x (((hasDerivAt_id x).neg).div_const 3)).const_mul (-3) using 1 <;> dsimp <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _)]
  norm_num [eighteenExp]
  ring

private theorem integral_affine (A B : ℝ) :
    (∫ x in (0:ℝ)..1, A-B*x) = A-B/2 := by
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => B*x) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, integral_id]
  ring

/-- Exact single-slot contribution to the asymptotic, normalized numerator. -/
theorem continuousProfile_slot_formula {T : ℕ} (a b : Word T) (j : ℕ) :
    let u : ℝ := 3-(pastGroups a b j).card
    let v : ℝ := 3-(pastGroups b a j).card
    let D := completedDoubles a b j
    (∫ x in (0:ℝ)..1, continuousProfile a b j x) / 3 =
      if doubleNow a b j then
        6*u*v*(eighteenExp^D-eighteenExp^(D+1))/54
      else
        (2*u*v-(if fresh a b j then v else 0)-(if fresh b a j then u else 0))*
          eighteenExp^D/54 := by
  let u : ℝ := 3-(pastGroups a b j).card
  let v : ℝ := 3-(pastGroups b a j).card
  let D := completedDoubles a b j
  change (∫ x in (0:ℝ)..1, continuousProfile a b j x) / 3 = _
  have excl : ¬ (fresh a b j ∧ fresh b a j) := by
    rintro ⟨⟨s,g,hs,_,hb,_⟩,⟨t,h,ht,htb,_,_⟩⟩
    have eq : t=s := Fin.ext (ht.trans hs.symm)
    subst t
    simp [hb] at htb
  by_cases db : doubleNow a b j
  · have no (u v : Word T) (hd : doubleNow u v j) : ¬ fresh u v j := by
      rintro ⟨s,g,hs,_,hb,_⟩
      obtain ⟨t,ht,_,htb⟩ := hd
      have eq : t=s := Fin.ext (ht.trans hs.symm)
      subst t
      exact htb hb
    have flip : doubleNow b a j := by
      obtain ⟨s,hj,ha,hb⟩ := db
      exact ⟨s,hj,hb,ha⟩
    rw [ite_eq_left db]
    have form (x : ℝ) : continuousProfile a b j x =
        (u*v/9*eighteenExp^D)*Real.exp (-x/3) := by
      unfold continuousProfile
      simp only [db, no a b db, no b a flip, ite_true, ite_false, sub_zero]
      rw [show -(↑(completedDoubles a b j)+x)/3 = -(↑(completedDoubles a b j):ℝ)/3+(-x/3) by ring, Real.exp_add, exp_part]
      unfold u v
      ring
    simp_rw [form]
    rw [intervalIntegral.integral_const_mul, integral_exp_third, pow_succ]
    ring
  · rw [ite_eq_right db]
    let A := u*v/9*eighteenExp^D
    let B := ((if fresh a b j then v else 0)+(if fresh b a j then u else 0))/9*eighteenExp^D
    have form (x : ℝ) : continuousProfile a b j x = A-B*x := by
      unfold continuousProfile
      simp only [db, ite_false, add_zero, exp_part]
      unfold A B u v
      split_ifs with h₁ h₂ <;> first | exact (excl ⟨h₁,h₂⟩).elim | ring
    simp_rw [form]
    rw [integral_affine]
    unfold A B
    ring

theorem continuousProfile_endpoint_formula {T : ℕ} (a b : Word T) (j : ℕ) :
    continuousProfile a b j 0 =
      (3-(pastGroups a b j).card)*(3-(pastGroups b a j).card)*
        eighteenExp^(completedDoubles a b j)/9 := by
  unfold continuousProfile
  split_ifs <;> simp only [sub_zero, add_zero, exp_part] <;> ring

/-- Terminal physical upper bound once the two exact table identities have been established. -/
theorem eventually_eighteen_of_coefficients (w : Word 18 → ℝ)
    (hw : ∀ a, 0 ≤ w a) (total : ∑ a,w a=1)
    (area : continuousArea w / 3 = eighteenAreaPoly eighteenExp)
    (endpoint : continuousEnd w = eighteenEndPoly eighteenExp) :
    ∀ᶠ n : ℕ in Filter.atTop, Rendezvous.value n/(n+2:ℕ) ≤
      ENNReal.ofReal (82867653716/100000000000) := by
  apply eventually_value_le_integral_target_all_sizes (by decide) w hw total
  · simpa [endpoint] using eighteen_polynomial_strict.1
  · simpa [area, endpoint] using eighteen_polynomial_strict.2

end
end RendezvousLong

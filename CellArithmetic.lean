module
public import CellWitness
public import Mathlib.Algebra.BigOperators.Field
@[expose] public section
namespace RendezvousCells
open Finset Rendezvous RendezvousReply
noncomputable section

private theorem sum_coeff {r : ℕ} (T : Code → Code → Fin r → ℤ) (z : ℝ) :
    (∑ a,∑ b,(weight a : ℝ)*weight b*(∑ d,(T a b d:ℝ)*z^d.val)) =
      ∑ d : Fin r,(↑(∑ a,∑ b,(weight a : ℤ)*weight b*T a b d):ℝ)*z^d.val := by
  push_cast
  simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  let g (a b : Code) (d : Fin r) := (weight a : ℝ)*((weight b:ℝ)*((T a b d:ℝ)*z^d.val))
  change (∑ a,∑ b,∑ d,g a b d) = ∑ d,∑ a,∑ b,g a b d
  calc
    _ = ∑ a,∑ d,∑ b,g a b d := Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

theorem area_polynomial (z : ℝ) : candidateArea z =
    (∑ d : Fin 10,(areaTable d : ℝ)*z^d.val)/5400000000 := by
  have row (a b : Code) : areaPair a b z =
      (∑ d : Fin 10,(↑(∑ j : Slot,areaCoeff a b j d):ℝ)*z^d.val)/54 := by
    simp only [areaPair,slotArea,←Finset.sum_div,Int.cast_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
  have weights (a b : Code) : mass a * mass b = (weight a : ℝ)*weight b/100000000 := by
    unfold mass; ring
  unfold candidateArea
  simp_rw [row,weights,div_mul_div_comm,←Finset.sum_div]
  rw [sum_coeff]
  change (∑ d : Fin 10,(totalArea d : ℝ)*z^d.val)/(100000000*54) = _
  simp_rw [fun d => (coefficients_checked d).1]
  norm_num

theorem end_polynomial (z : ℝ) : candidateEnd z =
    (∑ d : Fin 10,(endTable d : ℝ)*z^d.val)/900000000 := by
  have weights (a b : Code) : mass a * mass b = (weight a : ℝ)*weight b/100000000 := by
    unfold mass; ring
  unfold candidateEnd
  simp_rw [endPair,weights,div_mul_div_comm,←Finset.sum_div]
  rw [sum_coeff]
  change (∑ d : Fin 10,(totalEnd d : ℝ)*z^d.val)/(100000000*9) = _
  simp_rw [fun d => (coefficients_checked d).2]
  norm_num

def cellExp : ℝ := Real.exp (-(1:ℝ)/3)
def lowerExp : ℝ := 71653130/100000000
def upperExp : ℝ := 71653132/100000000

private theorem cube_one : cellExp^3=Real.exp (-1) := by
  unfold cellExp
  rw [←Real.exp_nat_mul];norm_num

private theorem inv_range : (367879440:ℝ)/1000000000 < Real.exp (-1) ∧
    Real.exp (-1) < (367879443:ℝ)/1000000000 := by
  rw [Real.exp_neg,←one_div]
  constructor
  · apply (lt_div_iff₀ (Real.exp_pos _)).2;linarith only [Real.exp_one_lt_d9]
  · apply (div_lt_iff₀ (Real.exp_pos _)).2;linarith only [Real.exp_one_gt_d9]

theorem cellExp_enclosure : lowerExp ≤ cellExp ∧ cellExp ≤ upperExp := by
  have p : 0≤cellExp := (Real.exp_pos _).le
  constructor
  · by_contra! h
    have h3 := pow_le_pow_left₀ p h.le 3
    rw [cube_one] at h3
    norm_num [lowerExp] at h3
    linarith only [inv_range.1,h3]
  · by_contra! h
    have h3 := pow_le_pow_left₀ (show 0≤upperExp by norm_num [upperExp]) h.le 3
    rw [cube_one] at h3
    norm_num [upperExp] at h3
    linarith only [inv_range.2,h3]

private def capTerm (v : ℤ) (j : ℕ) : ℝ :=
  if v < 0 then (v : ℝ)*lowerExp^j else (v : ℝ)*upperExp^j

private theorem term_le_cap (v : ℤ) (j : ℕ) : (v : ℝ)*cellExp^j ≤ capTerm v j := by
  unfold capTerm
  split
  · rename_i h
    apply mul_le_mul_of_nonpos_left _ (by exact_mod_cast h.le)
    exact pow_le_pow_left₀ (by norm_num [lowerExp]) cellExp_enclosure.1 _
  · rename_i h
    apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast (le_of_not_gt h))
    exact pow_le_pow_left₀ (Real.exp_pos _).le cellExp_enclosure.2 _

theorem candidate_area_le : candidateArea cellExp ≤ 8126699/10000000 := by
  rw [area_polynomial];apply (div_le_iff₀ (by norm_num)).mpr
  apply (Finset.sum_le_sum (fun d _ => term_le_cap (areaTable d) d.val)).trans
  norm_num [Fin.sum_univ_succ,capTerm,areaTable,lowerExp,upperExp]

theorem candidate_end_le : candidateEnd cellExp ≤ 193894/10000000 := by
  rw [end_polynomial];apply (div_le_iff₀ (by norm_num)).mpr
  apply (Finset.sum_le_sum (fun d _ => term_le_cap (endTable d) d.val)).trans
  norm_num [Fin.sum_univ_succ,capTerm,endTable,lowerExp,upperExp]

theorem candidate_strict : candidateArea cellExp + (82874/100000)*candidateEnd cellExp < 82874/100000 := by
  linarith only [candidate_area_le,candidate_end_le]

theorem candidate_renewal_lt : candidateArea cellExp / (1-candidateEnd cellExp) < 82874/100000 := by
  apply (div_lt_iff₀ (by linarith only [candidate_end_le])).mpr
  linarith only [candidate_strict]

theorem aw_above : (82888/100000 : ℝ)<awConstant := by
  rw [parameters_optimal classicalParameters]
  change (82888/100000:ℝ)<classicalCost
  obtain ⟨lo,hi,eq⟩ := cost_data
  by_contra! bad
  have d0 := inv_range.1
  have d1 := inv_range.2
  have factor := mul_nonneg (sub_nonneg.mpr bad)
    (show 0≤82888/100000+classicalCost-Real.exp (-1) by linarith only [lo,d1])
  nlinarith only [eq,factor,d1]

end
end RendezvousCells

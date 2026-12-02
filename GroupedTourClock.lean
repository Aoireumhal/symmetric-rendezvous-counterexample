module

public import CellProfile
import all PureBoardScale

/-! Comparison between the exact finite gate and the continuous slot profile. -/
@[expose] public section
namespace RendezvousGroups
open RendezvousCells
noncomputable section

def exposedMass (L row col : ℕ) : ℝ :=
  ((3*L-row:ℕ):ℝ)*((3*L-col:ℕ):ℝ)*((3*L-1).factorial:ℝ)/((3*L+1).factorial:ℝ)

theorem exposedMass_factor {L row col : ℕ} (hL : 0<L) :
    exposedMass L row col =
      ((3*(L:ℝ))/(3*(L:ℝ)+1))*
      (((3*L-row:ℕ):ℝ)/(3*(L:ℝ)))*
      (((3*L-col:ℕ):ℝ)/(3*(L:ℝ))) := by
  have fa : ((3*L+1).factorial:ℝ) = (3*(L:ℝ)+1)*(3*(L:ℝ))*((3*L-1).factorial:ℝ) := by
    have ft : (3*L).factorial = (3*L)*(3*L-1).factorial := by
      have eq : 3*L-1+1=3*L := by omega
      have hs := Nat.factorial_succ (3*L-1)
      rw [eq] at hs
      exact hs
    exact_mod_cast (show (3*L+1).factorial=(3*L+1)*(3*L)*(3*L-1).factorial from by
      rw [Nat.factorial_succ,ft]
      ring)
  have hp : (0:ℝ)<L := by exact_mod_cast hL
  unfold exposedMass
  rw [fa]
  field_simp

theorem exposedMass_nonneg (L r c : ℕ) : 0≤exposedMass L r c := by
  unfold exposedMass
  positivity

theorem exposedMass_le_one {L r c : ℕ} (hL : 0<L) : exposedMass L r c≤1 := by
  rw [exposedMass_factor hL]
  have hpos : (0:ℝ)<L := by exact_mod_cast hL
  have hp : (0:ℝ)<3*(L:ℝ) := by positivity
  have ha : (3*(L:ℝ))/(3*(L:ℝ)+1)≤1 := (div_le_one (by positivity)).mpr (by linarith)
  have hb : (((3*L-r:ℕ):ℝ)/(3*(L:ℝ)))≤1 := (div_le_one hp).mpr (by exact_mod_cast Nat.sub_le (3*L) r)
  have hc : (((3*L-c:ℕ):ℝ)/(3*(L:ℝ)))≤1 := (div_le_one hp).mpr (by exact_mod_cast Nat.sub_le (3*L) c)
  have hbc : ((3*(L:ℝ))/(3*(L:ℝ)+1))*(((3*L-r:ℕ):ℝ)/(3*(L:ℝ)))≤1 :=
    (mul_le_mul_of_nonneg_right ha (by positivity)).trans (by simpa using hb)
  exact (mul_le_mul_of_nonneg_right hbc (by positivity)).trans (by simpa using hc)

private theorem star_factor {L u k : ℕ} {ρ : Bool} (hL : 0<L) (hu : u≤3) (hk : k≤L)
    (new : ρ = true → 0<u) :
    (((3*L-((3-u)*L+(if ρ then k else 0)):ℕ):ℝ)/(3*(L:ℝ))) =
      ((u:ℝ)-(if ρ then (k:ℝ)/L else 0))/3 := by
  have hp : (0:ℝ)<L := by exact_mod_cast hL
  have small : (3-u)*L+(if ρ then k else 0)≤3*L := by
    cases e : ρ
    · simp
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    · simp
      have step := Nat.mul_le_mul_right L (show 3-u+1≤3 by have := new e; omega)
      rw [Nat.add_mul,one_mul] at step
      omega
  rw [Nat.cast_sub small]
  cases ρ <;> simp only [Bool.false_eq_true,ite_false,ite_true,Nat.add_zero,Nat.cast_add,
    Nat.cast_mul,Nat.cast_sub hu,Nat.cast_ofNat] <;> field_simp <;> ring

private theorem clock_cost {L m : ℕ} (hL : 0<L) (hm : m≤9*L) :
    Real.exp (-(m:ℝ)/(3*(L:ℝ)+1))≤Real.exp (-(m:ℝ)/(3*(L:ℝ)))+3/(3*(L:ℝ)+1) := by
  have hpos : (0:ℝ)<L := by exact_mod_cast hL
  have p : (0:ℝ)<3*(L:ℝ) := by positivity
  have hc : (m:ℝ)≤9*(L:ℝ) := by exact_mod_cast hm
  have gap : (m:ℝ)/(3*(L:ℝ))≤(m:ℝ)/(3*(L:ℝ)+1)+3/(3*(L:ℝ)+1) := by
    have eq : (m:ℝ)/(3*(L:ℝ))-(m:ℝ)/(3*(L:ℝ)+1)=((m:ℝ)/(3*(L:ℝ)))/(3*(L:ℝ)+1) := by
      field_simp
      ring
    have mm : (m:ℝ)/(3*(L:ℝ)) ≤ 3 := (div_le_iff₀ p).mpr (by linarith)
    have ds := div_le_div_of_nonneg_right mm (show 0≤3*(L:ℝ)+1 by positivity)
    linarith only [eq,ds]
  have h := RendezvousStability.exp_lip (x:=(m:ℝ)/(3*(L:ℝ))) (y:=(m:ℝ)/(3*(L:ℝ)+1))
    (by positivity) (by positivity) (show 0≤3/(3*(L:ℝ)+1) by positivity) gap
  simp only [neg_div]
  linarith only [h]

private theorem cell_exponent (L : ℕ) (hL : 0<L) (d k : ℕ) (both : Bool) :
    Real.exp (-((L*d+(if both then k else 0):ℕ):ℝ)/(3*(L:ℝ))) =
      cellExp^d*(if both then Real.exp (-((k:ℝ)/L)/3) else 1) := by
  have hp : (0:ℝ)<L := by exact_mod_cast hL
  rw [cellExp,← Real.exp_nat_mul]
  cases both
  · simp only [Bool.false_eq_true,ite_false,Nat.add_zero,mul_one,Nat.cast_mul]
    congr 1
    field_simp
  · simp only [ite_true,Nat.cast_add,Nat.cast_mul,← Real.exp_add]
    congr 1
    field_simp
    ring

private theorem finite_prefix_states : ∀ (a b : Code) (j : Fin 10),
    remaining a b j.val≤3 ∧ (fresh a b j.val = true → 0<remaining a b j.val) := by decide +kernel

/-- Replacing the finite normalization by the unit-time profile costs at
most 3/(3L+1). No lower asymptotic estimate is needed. -/
theorem exposed_profile_upper {L k : ℕ} (hL : 0<L) (hk : k≤L) (a b : Code) (j : Fin 10)
    (m : ℕ) (hm : m≤9*L)
    (count : m = L*doubles a b j.val+(if isDouble a b j.val then k else 0)) :
    exposedMass L ((3-remaining a b j.val)*L+(if fresh a b j.val then k else 0))
        ((3-remaining b a j.val)*L+(if fresh b a j.val then k else 0)) *
        Real.exp (-(m:ℝ)/(3*(L:ℝ)+1)) ≤
      profile a b j.val ((k:ℝ)/L)+3/(3*(L:ℝ)+1) := by
  let R := (3-remaining a b j.val)*L+(if fresh a b j.val then k else 0)
  let C := (3-remaining b a j.val)*L+(if fresh b a j.val then k else 0)
  let G := exposedMass L R C
  let x := ((remaining a b j.val:ℝ)-(if fresh a b j.val then (k:ℝ)/L else 0))/3
  let y := ((remaining b a j.val:ℝ)-(if fresh b a j.val then (k:ℝ)/L else 0))/3
  let M := Real.exp (-(m:ℝ)/(3*(L:ℝ)))
  let err := (3:ℝ)/(3*(L:ℝ)+1)
  have u := finite_prefix_states a b j
  have v := finite_prefix_states b a j
  have er : (((3*L-R:ℕ):ℝ)/(3*(L:ℝ))) = x := star_factor hL u.1 hk u.2
  have ec : (((3*L-C:ℕ):ℝ)/(3*(L:ℝ))) = y := star_factor hL v.1 hk v.2
  have xp : 0≤x := by rw [← er]; positivity
  have yp : 0≤y := by rw [← ec]; positivity
  have mass : G≤x*y := by
    change exposedMass L R C ≤ x*y
    rw [exposedMass_factor hL,er,ec,mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg xp yp) ((div_le_one (by positivity)).mpr (by linarith))
  have fmt : profile a b j.val ((k:ℝ)/L) = x*y*M := by
    have id : M=cellExp^(doubles a b j.val)*(if isDouble a b j.val then
        Real.exp (-((k:ℝ)/L)/3) else 1) := by
      dsimp only [M]
      rw [count,cell_exponent L hL]
    rw [id]
    unfold profile x y
    ring
  change G*Real.exp (-(m:ℝ)/(3*(L:ℝ)+1))≤_+err
  rw [fmt]
  have scaled := mul_le_mul_of_nonneg_left (clock_cost hL hm) (exposedMass_nonneg L R C)
  have error := mul_le_mul_of_nonneg_right (exposedMass_le_one (r:=R) (c:=C) hL)
    (show 0≤err by unfold err;positivity)
  have main := mul_le_mul_of_nonneg_right mass (show 0≤M by unfold M;positivity)
  change G*Real.exp (-(m:ℝ)/(3*(L:ℝ)+1))≤G*(M+err) at scaled
  change G*err≤1*err at error
  nlinarith only [scaled,error,main]

end
end RendezvousGroups

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Arithmetic of the lower envelope supplied by Dani et al., equations (6),
(9)–(11), and their single-step union bound. The literature inputs are not
declared as axioms. The numerical certificate uses kernel reduction. -/
public section
namespace RendezvousTail

@[expose] noncomputable def expLower (t : ℝ) := ((16-t)/(16+t))^8

theorem expLower_valid_full {t : ℝ} (ht : 0 ≤ t) (hu : t < 16) : expLower t ≤ Real.exp (-t) := by
  have ha : 0 < 16-t := by linarith
  have hb : 0 < 2-t/8 := by linarith
  have h := Real.exp_le_two_add_div_two_sub (x := t/8) (by linarith) (by linarith)
  have h' : (16-t)/(16+t) ≤ Real.exp (-(t/8)) := by
    rw [Real.exp_neg]
    apply (le_inv_comm₀ (by positivity : 0 < (16-t)/(16+t)) (Real.exp_pos _)).mpr
    rw [inv_div]
    exact h.trans_eq ((div_eq_div_iff hb.ne' ha.ne').2 (by ring))
  have h'' := pow_le_pow_left₀ (by positivity : 0 ≤ (16-t)/(16+t)) h' 8
  rw [← Real.exp_nat_mul] at h''
  unfold expLower
  convert h'' using 2; ring

theorem expLower_valid {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 2) : expLower t ≤ Real.exp (-t) :=
  expLower_valid_full ht (by linarith)

/-- Lower bound for the bias-optimized first-block failure given any lower
bound d on exp(-t). Obtained by completing the square. -/
theorem first_envelope (t d p : ℝ) (hd : d ≤ Real.exp (-t)) (hden : 0 < 2*t-1+d) :
    (d-(1-t)^2)/(2*t-1+d) ≤
      p^2 + 2*p*(1-p)*(1-t) + (1-p)^2*Real.exp (-t) := by
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left hd (sq_nonneg _)) _)
  rw [div_le_iff₀ hden]
  nlinarith [sq_nonneg ((2*t-1+d)*p-(d-1+t))]

/-- Integer heights in units of 1/100000, rounded down at right endpoints. -/
@[expose] def rExp (t : ℚ) : ℚ := ((16-t)/(16+t))^8

@[expose] def endpoint (j : ℕ) : ℚ :=
  let t : ℚ := (j:ℚ)/1024
  let d := rExp t
  if j ≤ 1024 then (d-(1-t)^2)/(2*t-1+d)
  else max 0 (max (1 + rExp 1/(1+rExp 1)-t) (d*(1-t/2)))

@[expose] def height (j : ℕ) : Int := (100000 * endpoint j).floor

/-- Sum over the 2^depth consecutive right endpoints after offset. -/
@[expose] def sumHeights : Nat → Nat → Int
  | 0, offset => height (offset+1)
  | depth+1, offset => sumHeights depth offset + sumHeights depth (offset+2^depth)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem exact_grid_area : sumHeights 11 0 = 69138232 := by decide +kernel

theorem grid_sum (k offset : ℕ) :
    sumHeights k offset = ∑ j ∈ Finset.range (2^k), height (offset+j+1) := by
  induction k generalizing offset with
  | zero => simp [sumHeights]
  | succ k ih =>
    rw [sumHeights, ih, ih, pow_succ, Nat.mul_two, Finset.sum_range_add]
    simp [Nat.add_assoc]

theorem integer_area : (∑ j ∈ Finset.range 2048, height (j+1)) = 69138232 := by
  simpa [grid_sum] using exact_grid_area

end RendezvousTail

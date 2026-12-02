module

public import ClassicalPair
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Exact ordering estimate for any discrete sequence of waiting visits.
The tour clock at successive waiting visits is nondecreasing. -/
public section
namespace RendezvousReply
open Finset Set
noncomputable section

@[expose] def orderCost (s : Parameters) (a w v : ℝ) :=
    s.p*max 0 (1-v/a)-s.q*w*Real.exp (-v)

private theorem cap_cost {s : Parameters} {a u w h : ℝ} (ha : 0<a) (hw : 0≤w) (hh : h≤u) :
    orderCost s a w (min h (min a u))≤orderCost s a w h := by
  rw [min_left_comm,min_eq_left hh]
  rcases le_total h a with h'|h'
  · rw [min_eq_right h']
  · rw [min_eq_left h']; unfold orderCost
    rw [div_self ha.ne',sub_self,max_self,max_eq_left (sub_nonpos.mpr ((one_le_div ha).2 h'))]
    have he := Real.exp_le_exp.2 (neg_le_neg h')
    linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg s.qpos hw)]

private theorem chord_cost {s : Parameters} {a w v z : ℝ} (ha : 0<a) (hw : 0≤w)
    (hv : 0<v) (hv' : v≤a) (hz : z∈Icc 0 v) :
    orderCost s a w 0+(z/v)*(orderCost s a w v-orderCost s a w 0)≤orderCost s a w z := by
  let weight := z/v
  have h₀ : 0≤weight := div_nonneg hz.1 hv.le
  have h₁ : weight≤1 := (div_le_one hv).2 hz.2
  have hm : weight*v=z := div_mul_cancel₀ _ hv.ne'
  have he := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-v)) (sub_nonneg.mpr h₁) h₀ (show 1-weight+weight=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,mul_neg,hm,Real.exp_zero,mul_one] at he
  have hq := mul_le_mul_of_nonneg_left he (mul_nonneg s.qpos hw)
  have hv'' : 0≤1-v/a := sub_nonneg.mpr ((div_le_one ha).2 hv')
  have hz' : 0≤1-z/a := sub_nonneg.mpr ((div_le_one ha).2 (hz.2.trans hv'))
  unfold orderCost; rw [max_eq_right hv'',max_eq_right hz']; simp only [zero_div,sub_zero,max_eq_right zero_le_one,neg_zero,Real.exp_zero,mul_one]
  change _+weight*(_-_)≤_
  have hm' : weight*(v/a)=z/a := by rw [←mul_div_assoc,hm]
  nlinarith only [hq,congrArg (s.p*·) hm']

/-- Minimize the order-dependent sum by putting every wait before the tour,
or putting it after the first min(a,u) of the tour. The input tour and
waiting clocks are the real clocks at the successive waiting positions. -/
theorem wait_order_bound {k : ℕ} (s : Parameters) {a u : ℝ} (ha : 0<a) (hu : 0≤u)
    (w tour : Fin k→ℝ) (hw : Monotone w) (hs : Monotone tour)
    (hw₀ : ∀ i,0≤w i) (hh : ∀ i,tour i∈Icc 0 u) :
    min (∑ i,orderCost s a (w i) 0) (∑ i,orderCost s a (w i) (min a u))≤
      ∑ i,orderCost s a (w i) (tour i) := by
  cases k with
  | zero => simp
  | succ k =>
    let v := min a u
    have hv₀ : 0≤v := le_min ha.le hu
    rcases hv₀.eq_or_lt with hv|hv
    · have hu' : u=0 := by dsimp [v] at hv; rcases min_cases a u with hc|hc <;> rw [hc.1] at hv <;> linarith
      have hzero (i : Fin (k+1)) : tour i=0 := le_antisymm ((hh i).2.trans_eq hu') (hh i).1
      simp [hzero,hu',min_eq_right ha.le]
    let weight := fun i ↦ min (tour i) v/v
    let base := fun i ↦ orderCost s a (w i) 0
    let gap := fun i ↦ orderCost s a (w i) v-base i
    have weightRange (i : Fin (k+1)) : weight i∈Icc (0:ℝ) 1 :=
      ⟨div_nonneg (le_min (hh i).1 hv.le) hv.le,(div_le_one hv).2 (min_le_right ..)⟩
    have hmon : Monotone weight := fun _ _ hij ↦ div_le_div_of_nonneg_right (min_le_min (hs hij) le_rfl) hv.le
    have delta (i : Fin (k+1)) : gap i= -(s.p*v/a)+s.q*(w i)*(1-Real.exp (-v)) := by
      have h : 0≤1-v/a := sub_nonneg.mpr ((div_le_one ha).2 (min_le_left ..))
      dsimp [gap,base,orderCost]; rw [max_eq_right h]; simp; ring
    have hgap : Monotone gap := by
      intro i j hij; rw [delta,delta]
      apply add_le_add_right; apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw hij) s.qpos)
      exact sub_nonneg.mpr (Real.exp_le_one_iff.2 (neg_nonpos.mpr hv.le))
    have ch := (hmon.monovary hgap).sum_mul_sum_le_card_mul_sum
    simp only [card_univ,Fintype.card_fin] at ch
    have cardpos : (0:ℝ)<(k+1:ℕ) := by positivity
    have lower (i : Fin (k+1)) : base i+weight i*gap i≤orderCost s a (w i) (tour i) :=
      (chord_cost ha (hw₀ i) hv (min_le_left ..) ⟨le_min (hh i).1 hv.le,min_le_right ..⟩).trans (cap_cost ha (hw₀ i) (hh i).2)
    have tot := sum_le_sum (s:=univ) (fun i _ ↦ lower i)
    rw [sum_add_distrib] at tot
    have eq : (∑ i,orderCost s a (w i) v)=(∑ i,base i)+∑ i,gap i := by
      dsimp [gap]; rw [sum_sub_distrib]; ring
    change min (∑ i,base i) (∑ i,orderCost s a (w i) v)≤_
    rw [eq]
    rcases le_total 0 (∑ i,gap i) with pos|neg
    · have hl := sum_nonneg (s:=univ) (fun i _ ↦ (weightRange i).1)
      have hz := (mul_nonneg_iff_of_pos_left cardpos).1 ((mul_nonneg hl pos).trans ch)
      exact (min_le_left ..).trans (by linarith only [hz,tot])
    · have hle : (∑ i,weight i)≤(k+1:ℕ) := by
        simpa using sum_le_sum (s:=univ) (fun i _ ↦ (weightRange i).2)
      have hmul := (mul_le_mul_of_nonpos_right hle neg).trans ch
      have hch := (mul_le_mul_iff_right₀ cardpos).1 hmul
      exact (min_le_right ..).trans (by linarith only [hch,tot])

end
end RendezvousReply

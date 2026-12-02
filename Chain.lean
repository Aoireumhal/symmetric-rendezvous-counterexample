module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

/-! Quantitative endpoint reduction for the limiting short-horizon
kernel on any chain of waiting sets. Times u,v,t are measured in units N. -/
public section
namespace RendezvousChain
noncomputable section
open Set

@[expose] def chain (t u v : ℝ) := (1-|u-v|)*Real.exp (max u v-t)

theorem chain_symm (t u v : ℝ) : chain t u v=chain t v u := by simp [chain,abs_sub_comm u v,max_comm u v]

private def left (t v u : ℝ) := (1+u-v)*Real.exp (v-t)
private def right (t v u : ℝ) := (1-u+v)*Real.exp (u-t)

private theorem left_branch {t u v : ℝ} (h : u≤v) : chain t u v=left t v u := by
  simp only [chain,left,abs_of_nonpos (sub_nonpos.mpr h),max_eq_right h]; ring

private theorem right_branch {t u v : ℝ} (h : v≤u) : chain t u v=right t v u := by
  simp only [chain,right,abs_of_nonneg (sub_nonneg.mpr h),max_eq_left h]; ring

private theorem curve_le_line {t u v : ℝ} (h : v≤u) : right t v u≤left t v u := by
  have he := Real.add_one_le_exp (v-u)
  have hh := mul_le_mul_of_nonneg_right he (Real.exp_pos (u-t)).le
  rw [← Real.exp_add,show v-u+(u-t)=v-t by ring] at hh
  have h' := mul_nonneg (sub_nonneg.mpr h) (Real.exp_pos (v-t)).le
  unfold right left; nlinarith only [hh,h']

private theorem line_le_curve {t u v : ℝ} (h : u≤v) : left t v u≤right t v u := by
  have he := Real.add_one_le_exp (u-v)
  have hh := mul_le_mul_of_nonneg_right he (Real.exp_pos (v-t)).le
  rw [← Real.exp_add,show u-v+(v-t)=u-t by ring] at hh
  have h' := mul_nonneg (sub_nonneg.mpr h) (Real.exp_pos (u-t)).le
  unfold right left; nlinarith only [hh,h']

private theorem both (t u v : ℝ) : chain t u v≤left t v u ∧ chain t u v≤right t v u := by
  rcases le_total u v with h|h
  · rw [left_branch h]; exact ⟨le_rfl,line_le_curve h⟩
  · rw [right_branch h]; exact ⟨curve_le_line h,le_rfl⟩

private theorem concave_curve {t v : ℝ} (hv : v≤1) : ConcaveOn ℝ (Icc 0 t) (right t v) := by
  let g := fun x : ℝ ↦ (v-x)*Real.exp (x-t)
  let k := fun x : ℝ ↦ (v-x-1)*Real.exp (x-t)
  apply concaveOn_of_hasDerivWithinAt2_nonpos (f':=g) (f'':=k) (convex_Icc ..)
  · unfold right; fun_prop
  · intro x _
    have h₁ := (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).add_const v).mul
      (((hasDerivAt_id x).sub_const t).exp)
    convert h₁.hasDerivWithinAt using 1 <;> first | rfl | (dsimp [right,g]; ring)
  · intro x _
    have h₁ := ((hasDerivAt_const x v).sub (hasDerivAt_id x)).mul (((hasDerivAt_id x).sub_const t).exp)
    convert h₁.hasDerivWithinAt using 1 <;> first | rfl | (dsimp [g,k]; ring)
  · intro x hx
    have hh := (interior_subset hx : x∈Icc 0 t).1
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le

theorem chord {t v a : ℝ} (ht : 0≤t) (hv : v≤1) (ha : a∈Icc (0:ℝ) 1) :
    (1-a)*chain t 0 v+a*chain t t v ≤ chain t (a*t) v := by
  have h₀ : 0≤1-a := sub_nonneg.mpr ha.2
  have linear : (1-a)*chain t 0 v+a*chain t t v ≤ left t v (a*t) := by
    have hh := add_le_add (mul_le_mul_of_nonneg_left (both t 0 v).1 h₀)
      (mul_le_mul_of_nonneg_left (both t t v).1 ha.1)
    convert hh using 1; unfold left; ring
  have curved : (1-a)*chain t 0 v+a*chain t t v ≤ right t v (a*t) := by
    have hh := add_le_add (mul_le_mul_of_nonneg_left (both t 0 v).2 h₀)
      (mul_le_mul_of_nonneg_left (both t t v).2 ha.1)
    have hc := (concave_curve (t:=t) hv).2 (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) h₀ ha.1 (by ring)
    simpa only [smul_eq_mul,mul_zero,zero_add] using hh.trans hc
  rcases le_total (a*t) v with hs|hs
  · rwa [left_branch hs]
  · rwa [right_branch hs]

theorem endpoints {t a b : ℝ} (ht : t∈Icc (0:ℝ) 1) (ha : a∈Icc (0:ℝ) 1) (hb : b∈Icc (0:ℝ) 1) :
    a*b + (a*(1-b)+(1-a)*b)*(1-t) + (1-a)*(1-b)*Real.exp (-t) ≤ chain t (a*t) (b*t) := by
  have hbt : b*t≤1 := (mul_le_mul_of_nonneg_right hb.2 ht.1).trans (by simpa using ht.2)
  have h := chord (v:=b*t) ht.1 hbt ha
  have h₀ := chord (v:=0) ht.1 (by norm_num) hb
  have hₜ := chord (v:=t) ht.1 ht.2 hb
  rw [chain_symm t (b*t) 0] at h₀
  rw [chain_symm t (b*t) t] at hₜ
  have hs := add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ha.2))
    (mul_le_mul_of_nonneg_left hₜ ha.1)
  apply le_trans _ (hs.trans h)
  simp [chain,abs_of_nonneg ht.1,max_eq_right ht.1,max_eq_left ht.1]; ring_nf; rfl

end
end RendezvousChain

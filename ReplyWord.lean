module

public import ReplyTree

/-! Rectangle sums of the actual discrete round clocks dominate the
interpolated single-round formula. The estimate is one-sided even when
the fraction of admissible homes approaches zero. -/
public section
namespace RendezvousReply
open Finset Set
noncomputable section

@[expose] def waitPrimitive (a u : ℝ) :=
  min a u-(min a u)^2/(2*a)

@[expose] def areaPrimitive (s : Parameters) (a u w : ℝ) :=
  s.p*waitPrimitive a u+s.q*(1-(1-w)*Real.exp (-u))

@[expose] def clockSurvival (s : Parameters) (a u w : ℝ) :=
  s.p*max 0 (1-u/a)+s.q*(1-w)*Real.exp (-u)

private theorem light_wait {a u δ : ℝ} (ha : 0<a) (hδ : 0≤δ) :
    waitPrimitive a (u+δ)-waitPrimitive a u≤δ*max 0 (1-u/a) := by
  have hapos : 0<2*a := by linarith
  by_cases hi : a≤u
  · have hy : a≤u+δ := by linarith
    simp [waitPrimitive,min_eq_left hi,min_eq_left hy,max_eq_left (sub_nonpos.mpr ((one_le_div ha).2 hi))]
  have hu := le_of_lt (lt_of_not_ge hi)
  have hz := (div_le_one ha).2 hu
  rw [max_eq_right (sub_nonneg.mpr hz)]
  unfold waitPrimitive
  rw [min_eq_right hu]
  rcases le_total (u+δ) a with hh|hh
  · rw [min_eq_right hh]
    apply (mul_le_mul_iff_right₀ hapos).mp
    field_simp; nlinarith only [sq_nonneg δ]
  · rw [min_eq_left hh]
    apply (mul_le_mul_iff_right₀ hapos).mp
    field_simp
    nlinarith only [sq_nonneg (a-u),mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hh)]

/-- A discrete light step pays at least the increment in the common primitive. -/
theorem light_step (s : Parameters) {a u w δ : ℝ} (ha : 0<a) (hw : w≤1) (hδ : 0≤δ) :
    areaPrimitive s a (u+δ) w-areaPrimitive s a u w ≤ δ*clockSurvival s a u w := by
  have h1 := mul_le_mul_of_nonneg_left (light_wait (u:=u) ha hδ) s.pos
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-δ))
    (mul_nonneg (mul_nonneg s.qpos (sub_nonneg.mpr hw)) (Real.exp_pos (-u)).le)
  dsimp [areaPrimitive,clockSurvival]
  rw [neg_add,Real.exp_add]
  linarith only [h1,h2]

/-- A discrete heavy step incurs its waiting-order charge at the midpoint. -/
theorem heavy_step (s : Parameters) (a u w : ℝ) {δ : ℝ} (hδ : 0≤δ) :
    areaPrimitive s a u (w+δ)-areaPrimitive s a u w+δ*orderCost s a (w+δ/2) u≤
      δ*clockSurvival s a u w := by
  dsimp [areaPrimitive,clockSurvival,orderCost]
  nlinarith only [mul_nonneg (mul_nonneg s.qpos (sq_nonneg δ)) (Real.exp_pos (-u)).le]

private theorem sum_diff_fin (n : ℕ) (F : ℕ → ℝ) :
    (∑ i : Fin n,(F (i.val+1)-F i.val))=F n-F 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc,Fin.val_last]
    rw [ih]; ring

/-- The clock changes by exactly δ at each step. The positions of the
successive heavy visits are identified by the injection mark. -/
theorem discrete_round_area {m k : ℕ} (s : Parameters) {a δ : ℝ}
    (ha : a∈Ioc (0:ℝ) 1) (hδ : 0≤δ) (u w : ℕ → ℝ) (h₀ : u 0=0 ∧ w 0=0)
    (hend : w m=1-u m) (hcur : ∀ i : Fin m,w i.val≤1) (mark : Fin k ↪ Fin m)
    (heavy : ∀ j,u ((mark j).val+1)=u (mark j).val ∧
        w ((mark j).val+1)=w (mark j).val+δ ∧ w (mark j).val=(j.val:ℝ)*δ)
    (light : ∀ i : Fin m,(∀ j,mark j≠i) →
        u (i.val+1)=u i.val+δ ∧ w (i.val+1)=w i.val) :
    roundArea s a (u m) δ (fun j ↦ u (mark j).val) ≤
      ∑ i : Fin m,δ*clockSurvival s a (u i.val) (w i.val) := by
  classical
  let F := fun i ↦ areaPrimitive s a (u i) (w i)
  let c := fun j : Fin k ↦ δ*orderCost s a (waitMid δ j) (u (mark j).val)
  have one (i : Fin m) : F (i.val+1)-F i.val+(∑ j,if mark j=i then c j else 0)≤
      δ*clockSurvival s a (u i.val) (w i.val) := by
    by_cases hx : ∃ j,mark j=i
    · obtain ⟨j,rfl⟩ := hx
      have eq (t : Fin k) : (mark t=mark j) ↔ t=j := mark.injective.eq_iff
      simp_rw [eq]; rw [sum_ite_eq',if_pos (Finset.mem_univ _)]
      obtain ⟨ht,hw,hw'⟩ := heavy j
      have he : waitMid δ j=w (mark j).val+δ/2 := by dsimp [waitMid]; rw [hw']; ring
      dsimp [F,c]; rw [ht,hw,he]; exact heavy_step s _ _ _ hδ
    · have hn (j) : mark j≠i := fun h ↦ hx ⟨j,h⟩
      simp only [hn,ite_false,sum_const_zero,add_zero]
      obtain ⟨ht,hw⟩ := light i hn
      dsimp [F]; rw [ht,hw]; exact light_step s ha.1 (hcur i) hδ
  have total := sum_le_sum (s:=univ) (fun i _ ↦ one i)
  rw [sum_add_distrib,sum_diff_fin,sum_comm (f:=fun i j ↦ if mark j=i then c j else 0)] at total
  simp only [sum_ite_eq,Finset.mem_univ,ite_true] at total
  have hstart : F 0=0 := by simp [F,areaPrimitive,waitPrimitive,h₀.1,h₀.2,min_eq_right ha.1.le]
  rw [hstart,sub_zero] at total
  dsimp [F,c,areaPrimitive,waitPrimitive] at total
  rw [hend,←mul_sum] at total
  dsimp [roundArea]
  linarith only [total]

end
end RendezvousReply

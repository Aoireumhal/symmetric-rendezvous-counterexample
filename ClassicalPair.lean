module

public import ReplyBellman
public import Target
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Instantiate the Bellman parameters at the actual Anderson–Weber optimum,
defined above as the infimum of the full-block mean-time ratio. -/
public section
namespace RendezvousReply
open Set Rendezvous
noncomputable section

@[expose] def classicalCost : ℝ :=
  let d:=Real.exp (-1)
  (d+Real.sqrt (d^2-4*d+3))/2

private theorem exp_range : 1/3<Real.exp (-1) ∧ Real.exp (-1)<3/8 := by
  rw [Real.exp_neg,←one_div]
  constructor
  · exact one_div_lt_one_div_of_lt (Real.exp_pos _) Real.exp_one_lt_three
  · rw [div_lt_div_iff₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<8)]; linarith only [Real.exp_one_gt_d9]

theorem cost_data : 4/5≤classicalCost ∧ classicalCost≤17/20 ∧
    classicalCost^2-Real.exp (-1)*classicalCost+Real.exp (-1)-3/4=0 := by
  let d:=Real.exp (-1)
  have hd : 0≤d := (Real.exp_pos _).le
  have he : d^2-4*d+3≥0 := by nlinarith only [sq_nonneg d,exp_range.2]
  have hr := Real.sq_sqrt he
  have root : 0≤classicalCost := by unfold classicalCost; positivity
  have eq : classicalCost^2-d*classicalCost+d-3/4=0 := by change ((d+Real.sqrt (d^2-4*d+3))/2)^2-d*((d+Real.sqrt (d^2-4*d+3))/2)+d-3/4=0; nlinarith only [hr]
  refine ⟨?_,?_,eq⟩
  · by_contra! bad
    have hh := mul_pos (sub_pos.mpr bad) (show 0<4/5+classicalCost-d by linarith only [root,exp_range.2])
    nlinarith only [hh,eq,exp_range.2]
  · by_contra! bad
    have hh := mul_pos (sub_pos.mpr bad) (show 0<17/20+classicalCost-d by linarith only [root,exp_range.2])
    nlinarith only [hh,eq,exp_range.1]

@[expose] def classicalParameters : Parameters := by
  let c:=classicalCost
  let p:=(c-1/2)/(c+1/2)
  let q:=1/(c+1/2)
  obtain ⟨hc₀,hc₁,he⟩ := cost_data
  change 4/5≤c at hc₀
  change c≤17/20 at hc₁
  have hpos : 0<c+1/2 := by linarith
  refine ⟨p,q,c,?_,?_,?_,hc₀,hc₁,?_,?_,?_⟩
  · dsimp [p,q]; field_simp; ring
  · exact div_nonneg (by linarith) hpos.le
  · exact div_nonneg (by norm_num) hpos.le
  · apply (div_le_iff₀ hpos).2; linarith
  · dsimp [p,q]; field_simp; ring
  · dsimp [p,q]; field_simp; change c^2-Real.exp (-1)*c+Real.exp (-1)-3/4=0 at he; nlinarith only [he]

theorem classical_parameters_cost : classicalParameters.c=classicalCost := rfl

theorem parameters_optimal (s : Parameters) : awConstant=s.c := by
  let d:=Real.exp (-1)
  have hd₀ : 0≤d := (Real.exp_pos _).le
  have hd₁ : d≤1 := Real.exp_le_one_iff.2 (by norm_num)
  have hq : 0<s.q := by linarith only [s.pq,s.small]
  have hq₁ : s.q=1-s.p := by linarith only [s.pq]
  have h₁ : s.q*(1/2-s.c) = -s.p := by nlinarith only [s.wait,congrArg (s.c*·) s.pq]
  have h₂ : s.q*((1-s.c)*(1-d))= -s.p*(1/2-s.c) := by
    have hst : s.p/2+s.q*(1-d)+s.c*s.q*d=s.c := s.tour
    nlinarith only [hst,congrArg (s.c*·) s.pq]
  have h₃ : s.q^2*((1-s.c)*(1-d))=s.p^2 := by
    nlinarith only [congrArg (s.q*·) h₂,congrArg (s.p*·) h₁]
  have det (x : ℝ) :
      s.q^2*(x^2+x*(1-x)+(1-x)^2*(1-d)-s.c*(1-x^2-(1-x)^2*d))=(s.q*x-s.p*(1-x))^2 := by
    have decom : x^2+x*(1-x)+(1-x)^2*(1-d)-s.c*(1-x^2-(1-x)^2*d)=
        x^2+2*x*(1-x)*(1/2-s.c)+(1-x)^2*((1-s.c)*(1-d)) := by ring
    rw [decom]
    nlinarith only [congrArg ((s.q*2*x*(1-x))*·) h₁,congrArg ((1-x)^2*·) h₃]
  have denom (x : ℝ) (hx : x∈Ico (0:ℝ) 1) : 0<1-x^2-(1-x)^2*d := by
    have hh := mul_le_mul_of_nonneg_left exp_range.2.le (sq_nonneg (1-x))
    have hp := mul_nonneg hx.1 (sub_nonneg.mpr hx.2.le)
    have hw := mul_pos (sub_pos.mpr hx.2) (show 0<1+x by linarith [hx.1])
    change (1-x)^2*d≤_ at hh; nlinarith only [hh,hp,hw]
  have hp : s.p∈Ico (0:ℝ) 1 := ⟨s.pos,by linarith [s.small]⟩
  have lower (x : ℝ) (hx : x∈Ico (0:ℝ) 1) : s.c≤awRatio x := by
    apply (le_div_iff₀ (denom x hx)).2
    have h := (sq_nonneg (s.q*x-s.p*(1-x))).trans_eq (det x).symm
    have h' := (mul_nonneg_iff_of_pos_left (sq_pos_of_pos hq)).1 h
    change _≤x^2+x*(1-x)+(1-x)^2*(1-d); linarith only [h']
  have eqp : awRatio s.p=s.c := by
    apply (div_eq_iff (denom s.p hp).ne').2
    have hh := det s.p
    rw [show s.q*s.p-s.p*(1-s.p)=0 by rw [hq₁]; ring,zero_pow (by decide : 2≠0)] at hh
    rcases mul_eq_zero.mp hh with hn|hn
    · exact False.elim ((sq_pos_of_pos hq).ne' hn)
    · exact sub_eq_zero.mp hn
  unfold awConstant
  have ranges : BddBelow (awRatio '' Ico (0:ℝ) 1) := ⟨s.c,by rintro _ ⟨x,hx,rfl⟩; exact lower x hx⟩
  apply le_antisymm
  · exact (csInf_le ranges (Set.mem_image_of_mem _ hp)).trans_eq eqp
  · apply le_csInf ⟨_,Set.mem_image_of_mem _ hp⟩; rintro _ ⟨x,hx,rfl⟩; exact lower x hx

theorem classical_bellman {a u : ℝ} (ha : a∈Ioc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1) (early : Bool) :
    awConstant*a≤block classicalParameters a u early := by
  rw [parameters_optimal classicalParameters]; exact block_bound _ ha hu early

end
end RendezvousReply

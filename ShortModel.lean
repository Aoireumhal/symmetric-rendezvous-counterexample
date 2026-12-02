module

public import Submod
public import Uncross

/-! Every symmetric iid law on short-horizon masks has at least the cost
of some common Bernoulli mixture of full waiting and full touring. -/
public section
namespace RendezvousShort
open Finset RendezvousUncross RendezvousSubmod RendezvousChain
noncomputable section
set_option linter.deprecated false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[expose] def mix (p x y : ℝ) := (1-p)*x+p*y
@[expose] def Q (t p r : ℝ) := mix p (mix r (Real.exp (-t)) (1-t)) (mix r (1-t) 1)

theorem Q_formula (t p r : ℝ) : Q t p r=p*r+(p*(1-r)+(1-p)*r)*(1-t)+(1-p)*(1-r)*Real.exp (-t) := by
  unfold Q mix; ring
private theorem Q_sym (t p r : ℝ) : Q t p r=Q t r p := by simp only [Q_formula]; ring

private theorem mean_mix (w : Law ι) (hw : ∑ x,w x=1) (a : Idx ι → ℝ) (c d : ℝ) :
    mean w (fun x ↦ mix (a x) c d) = mix (mean w a) c d := by
  unfold mean mix
  have hh (x : Idx ι) : w x*((1-a x)*c+a x*d)=(w x-w x*a x)*c+(w x*a x)*d := by ring
  simp_rw [hh]; rw [sum_add_distrib,←sum_mul,←sum_mul,sum_sub_distrib,hw]

private theorem meanQ (t : ℝ) (w : Law ι) (hw : ∑ x,w x=1) (a : Idx ι → ℝ) :
    energy (fun x y ↦ Q t (a x) (a y)) w w=Q t (mean w a) (mean w a) := by
  have hi (x : Idx ι) : mean w (fun y ↦ Q t (a x) (a y))=Q t (a x) (mean w a) := by
    simp_rw [Q_sym t (a x)]
    unfold Q; exact mean_mix w hw a _ _
  unfold energy; simp_rw [hi]; unfold Q; exact mean_mix w hw a _ _

omit [Fintype ι] in
theorem comparable {N : ℝ} (hN : 0≤N) (t : ℝ) (A Y : Finset ι) (h : A⊆Y ∨ Y⊆A) :
    cost N t A Y=chain t (mass N A) (mass N Y) := by
  have one (X Z : Finset ι) (hx : X⊆Z) : cost N t X Z=chain t (mass N X) (mass N Z) := by
    have hm := mass_mono hN hx
    simp only [cost,inter_eq_left.mpr hx,chain,abs_of_nonpos (sub_nonpos.mpr hm),max_eq_right hm]
    rw [show mass N X+mass N Z-mass N X-t=mass N Z-t by ring]; ring
  rcases h with h|h
  · exact one A Y h
  · rw [cost_symm,chain_symm]; exact one Y A h

/-- Short-time endpoint bound for an arbitrary law on subsets of the time
coordinates. No optimality theorem is assumed. -/
theorem mask_lower {N t : ℝ} (hN : 0≤N) (ht : 0<t) (ht₁ : t≤1)
    (hfull : mass N (univ : Finset ι)=t) (w : Law ι) (hw : w∈stdSimplex ℝ (Idx ι)) :
    ∃ p∈Set.Icc (0:ℝ) 1, Q t p p≤energy (cost N t) w w := by
  obtain ⟨v,hv,henergy,hchain⟩ := chain_reduction (cost_symm N t) (cost_submod hN (hfull.trans_le ht₁)) w hw
  let a : Idx ι→ℝ := fun X ↦ mass N X/t
  have ha (X : Idx ι) : a X∈Set.Icc 0 1 := ⟨div_nonneg (mass_nonneg hN _) ht.le,
    (div_le_one ht).2 ((mass_mono hN (subset_univ X)).trans_eq hfull)⟩
  have hp₀ : 0≤mean v a := sum_nonneg (fun X _ ↦ mul_nonneg (hv.1 X) (ha X).1)
  have hp₁ : mean v a≤1 := by
    apply le_trans (sum_le_sum (fun X _ ↦ mul_le_mul_of_nonneg_left (ha X).2 (hv.1 X))) _
    simp only [mul_one,hv.2]; exact le_rfl
  refine ⟨mean v a,⟨hp₀,hp₁⟩,?_⟩
  rw [← meanQ t v hv.2 a]
  apply le_trans _ henergy
  unfold energy mean
  apply sum_le_sum
  intro X _
  rcases (hv.1 X).eq_or_lt with hX|hX
  · rw [←hX]; simp
  · apply mul_le_mul_of_nonneg_left _ (hv.1 X); apply sum_le_sum; intro Y _
    rcases (hv.1 Y).eq_or_lt with hY|hY
    · rw [←hY]; simp
    · apply mul_le_mul_of_nonneg_left _ (hv.1 Y)
      change Q t (a X) (a Y)≤cost N t X Y
      rw [comparable hN t X Y (hchain X Y hX hY),Q_formula]
      simpa only [a,div_mul_cancel₀ _ ht.ne'] using endpoints ⟨ht.le,ht₁⟩ (ha X) (ha Y)

end
end RendezvousShort

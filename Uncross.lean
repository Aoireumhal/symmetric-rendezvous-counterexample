module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! A finite uncrossing principle for two independent samples with a common
law. Choose a compact minimizer of energy and then maximize its squared-rank
moment. It must be supported on a chain. -/
public section
namespace RendezvousUncross
open Finset Set
set_option linter.deprecated false
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Idx (ι : Type*) := Finset ι
abbrev Law (ι : Type*) [Fintype ι] [DecidableEq ι] := Idx ι → ℝ

@[expose] def mean (w : Law ι) (f : Idx ι → ℝ) := ∑ x,w x*f x
@[expose] def energy (F : Idx ι → Idx ι → ℝ) (w v : Law ι) := mean w (fun x ↦ mean v (F x))
private def pot (w : Law ι) := mean w (fun x ↦ (x.card:ℝ)^2)
private def shift (w : Law ι) (A B : Idx ι) (d : ℝ) (x : Idx ι) :=
  w x + (if x=A∩B then d else 0) + (if x=A∪B then d else 0) -
    (if x=A then d else 0) - (if x=B then d else 0)

private theorem mean_shift (w : Law ι) (A B : Idx ι) (d : ℝ) (f : Idx ι → ℝ) :
    mean (shift w A B d) f=mean w f+d*(f (A∩B)+f (A∪B)-f A-f B) := by
  classical
  simp only [mean,shift,sub_mul,add_mul,ite_mul,zero_mul,sum_sub_distrib,sum_add_distrib]
  simp; ring

private theorem shift_law {w : Law ι} (hw : w∈stdSimplex ℝ (Idx ι)) {A B : Idx ι} (hne : A≠B)
    {d : ℝ} (hd : 0≤d) (hA : d≤w A) (hB : d≤w B) : shift w A B d∈stdSimplex ℝ (Idx ι) := by
  classical
  constructor
  · intro x
    have hi : 0≤(if x=A∩B then d else 0) := by split <;> linarith
    have hu : 0≤(if x=A∪B then d else 0) := by split <;> linarith
    unfold shift
    by_cases ha : x=A
    · subst x; simp only [ite_true,ite_eq_right hne,sub_zero]
      linarith only [hA,hi,hu]
    · by_cases hb : x=B
      · subst x; simp only [ite_eq_right ha,ite_true,sub_zero]
        linarith only [hB,hi,hu]
      · simp only [ite_eq_right ha,ite_eq_right hb,sub_zero]
        linarith only [hw.1 x,hi,hu]
  · simpa only [mean,mul_one,hw.2,add_sub_cancel_left,sub_self,mul_zero,add_zero] using
      mean_shift w A B d (fun _ ↦ 1)

private theorem energy_swap {F : Idx ι → Idx ι → ℝ} (hs : ∀ x y,F x y=F y x) (w v : Law ι) :
    energy F w v=energy F v w := by
  unfold energy mean; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro x _; rw [hs x y]; ring

private theorem energy_move {F : Idx ι → Idx ι → ℝ}
    (hc : ∀ A B y,F (A∩B) y+F (A∪B) y≤F A y+F B y)
    (w v : Law ι) (hv : ∀ y,0≤v y) (A B : Idx ι) {d : ℝ} (hd : 0≤d) :
    energy F (shift w A B d) v≤energy F w v := by
  unfold energy; rw [mean_shift]
  have hm : mean v (F (A∩B))+mean v (F (A∪B))≤mean v (F A)+mean v (F B) := by
    unfold mean; rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum; intro y _; rw [← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (hc A B y) (hv y)
  linarith only [mul_nonpos_of_nonneg_of_nonpos hd (show mean v (F (A∩B))+mean v (F (A∪B))-mean v (F A)-mean v (F B)≤0 by linarith)]

omit [Fintype ι] in
private theorem rank_gain {A B : Idx ι} (hA : ¬A⊆B) (hB : ¬B⊆A) :
    0<((A∩B).card:ℝ)^2+((A∪B).card:ℝ)^2-(A.card:ℝ)^2-(B.card:ℝ)^2 := by
  have h₁ : (A∩B).card<A.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left,fun h ↦ hA (h ▸ (show A∩B⊆B from Finset.inter_subset_right))⟩)
  have h₂ : (A∩B).card<B.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_right,fun h ↦ hB (h ▸ (show A∩B⊆A from Finset.inter_subset_left))⟩)
  have h₃ : ((A∪B).card:ℝ)+(A∩B).card=A.card+B.card := by exact_mod_cast card_union_add_card_inter A B
  have x : ((A∩B).card:ℝ)<A.card := by exact_mod_cast h₁
  have y : ((A∩B).card:ℝ)<B.card := by exact_mod_cast h₂
  rw [show ((A∪B).card:ℝ) = A.card+B.card-(A∩B).card by linarith]
  nlinarith only [mul_pos (sub_pos.mpr x) (sub_pos.mpr y)]

/-- From any finite initial law one can find a chain-supported law with no
higher cost, simultaneously replacing both players' common distribution. -/
theorem chain_reduction {F : Idx ι → Idx ι → ℝ} (hs : ∀ x y,F x y=F y x)
    (hc : ∀ A B y,F (A∩B) y+F (A∪B) y≤F A y+F B y) (w : Law ι)
    (hw : w∈stdSimplex ℝ (Idx ι)) :
    ∃ v∈stdSimplex ℝ (Idx ι), energy F v v≤energy F w w ∧
      ∀ A B,0<v A → 0<v B → A⊆B ∨ B⊆A := by
  classical
  have cont : Continuous (fun v : Law ι ↦ energy F v v) := by unfold energy mean; fun_prop
  have cpot : Continuous (pot (ι:=ι)) := by unfold pot mean; fun_prop
  let Z := stdSimplex ℝ (Idx ι) ∩ {v | energy F v v≤energy F w w}
  have compact : IsCompact Z := (isCompact_stdSimplex ℝ (Idx ι)).inter_right (isClosed_le cont continuous_const)
  have hz : Z.Nonempty := ⟨w,hw,show energy F w w≤energy F w w from le_rfl⟩
  obtain ⟨v,hv,hmax⟩ := compact.exists_isMaxOn hz cpot.continuousOn
  refine ⟨v,hv.1,hv.2,?_⟩
  intro A B ha hb
  by_contra! hn
  have hne : A≠B := fun h ↦ hn.1 (h ▸ Finset.Subset.rfl)
  let d := min (v A) (v B)
  have hd : 0<d := lt_min ha hb
  let v' := shift v A B d
  have law : v'∈stdSimplex ℝ (Idx ι) := shift_law hv.1 hne hd.le (min_le_left ..) (min_le_right ..)
  have h₁ := energy_move hc v v' law.1 A B hd.le
  have h₂ := energy_move hc v v hv.1.1 A B hd.le
  have hv' : v'∈Z := ⟨law,h₁.trans (by rw [energy_swap hs v v']; exact h₂.trans hv.2)⟩
  have upper := hmax hv'
  change mean (shift v A B d) _≤mean v _ at upper
  rw [mean_shift] at upper
  exact (not_le_of_gt (lt_add_of_pos_right _ (mul_pos hd (rank_gain hn.1 hn.2)))) upper

end
end RendezvousUncross

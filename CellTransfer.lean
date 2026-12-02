module
public import CellCombine
public import GroupedTourRoute
import all Target
@[expose] public section
namespace RendezvousCells
open Finset Filter Rendezvous RendezvousGroups RendezvousCampaign
open scoped ENNReal Topology
noncomputable section

def uniformError : ℝ := 1/100000000

def PairEstimate {L : ℕ} (hL : 0<L) : Prop :=
  (∀ a b (j : Slot) (k : Fin L), truePair hL a b (j.val*L+k.val)
     ≤ profile a b j.val ((k.val:ℝ)/L) + uniformError) ∧
  (∀ a b, truePair hL a b (9*L) ≤ profile a b 9 0 + uniformError)

private theorem weighted_error (f g : Code → Code → ℝ) (e : ℝ) (h : ∀a b,f a b ≤ g a b +e) :
    mean f ≤ mean g+e := by
  have hs := Finset.sum_le_sum (s:=(univ:Finset Code)) (fun a _ =>
    Finset.sum_le_sum (s:=(univ:Finset Code)) (fun b _ => mul_le_mul_of_nonneg_left (h a b)
      (mul_nonneg (mass_nonnegative a) (mass_nonnegative b))))
  simp only [mul_add,sum_add_distrib,←sum_mul,←mul_sum,mass_sum,mul_one,one_mul] at hs
  exact hs

theorem value_bound_of_pairs {L : ℕ} (large : 100000000≤L) (h : PairEstimate (by omega : 0<L)) :
    value (gameIndex L)/(gameIndex L+2:ℕ) ≤ ENNReal.ofReal (82874/100000) := by
  have hL : 0<L := by omega
  let route := campaignRoute hL
  let w := tokenWeight L
  let miss := periodMiss route w
  have pre (j : Slot) (k : ℕ) (hk : k ∈ range L) :
      miss (j.val*L+k)≤ mixtureProfile j.val ((k:ℝ)/L)+1/100000000 := by
    change periodMiss (campaignRoute hL) (tokenWeight L) _ ≤ _
    rw [periodMiss_codes]
    exact weighted_error _ _ _ (fun a b => h.1 a b j ⟨k,mem_range.mp hk⟩)
  have last : miss (9*L) ≤ mixtureProfile 9 0 + 1/100000000 := by
    change periodMiss (campaignRoute hL) (tokenWeight L) _ ≤ _
    rw [periodMiss_codes]
    exact weighted_error _ _ _ h.2
  obtain ⟨tail,ratio⟩ := finite_margin large miss pre last
  have dur := duration_size hL
  have board := game_size hL
  have yes : periodMiss route w (durationIndex L+2)<1 := by simpa only [dur] using tail
  apply (candidate_renewal hL yes).trans
  apply ENNReal.ofReal_le_ofReal
  change periodArea route w / (1 - miss (durationIndex L+2)) ≤ _
  unfold periodArea
  rw [Fin.sum_univ_eq_sum_range,dur,board]
  push_cast
  exact ratio.le

/-- The physical subsequence has N=3L+1 locations. A strict obstruction on
this subsequence suffices to refute convergence to the classical coefficient. -/
theorem refutes_of_eventual (h : ∀ᶠ L : ℕ in atTop, ∀ hL : 0<L,PairEstimate hL) :
    ¬asymptoticOptimality := by
  intro assumption
  have indices : Tendsto gameIndex atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+1)] with L hl
    dsimp [gameIndex];omega
  unfold asymptoticOptimality at assumption
  have converges := assumption.comp indices
  have sep : ENNReal.ofReal (82874/100000:ℝ) < ENNReal.ofReal awConstant := by
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith only [aw_above])).2 (by linarith only [aw_above])
  have beyond := converges.eventually (Ioi_mem_nhds sep)
  obtain ⟨L,eq,large,strict⟩ := (h.and ((eventually_ge_atTop 100000000).and beyond)).exists
  exact (not_lt_of_ge (value_bound_of_pairs large (eq (by omega)))) strict

end
end RendezvousCells

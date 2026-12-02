module
public import CellTransfer
public import GroupedTourPairs
/-! The proposed convergence to the Anderson–Weber constant fails for the
original symmetric fixed-label game. No extra physical or numerical premise. -/
@[expose] public section
namespace RendezvousCells
open Rendezvous RendezvousGroups Filter
open scoped ENNReal Topology
noncomputable section

theorem actual_estimate {L : ℕ} (large : 6000000000≤L) :
    PairEstimate (by omega : 0<L) := by
  have lp : 2≤L := by omega
  have lower : (6000000000:ℝ)≤L := by exact_mod_cast large
  have loss : 173/(3*(L:ℝ)+1)≤uniformError := by
    unfold uniformError; apply (div_le_iff₀ (by positivity)).mpr;linarith
  constructor
  · intro a b j k
    let t : Fin 10 := ⟨j.val,by have := j.isLt;omega⟩
    exact (truePair_profile_upper lp k.isLt.le a b t).trans (add_le_add_right loss _)
  · intro a b
    have m:=truePair_profile_upper (k:=0) lp (Nat.zero_le _) a b (9:Fin 10)
    simpa using m.trans (add_le_add_right loss _)

theorem nine_slot_bound {L : ℕ} (large : 6000000000≤L) :
    value (gameIndex L)/(gameIndex L+2:ℕ) ≤ ENNReal.ofReal (82874/100000) :=
  value_bound_of_pairs (by omega) (actual_estimate large)

theorem anderson_weber_asymptotic_refuted : ¬asymptoticOptimality := by
  apply refutes_of_eventual
  filter_upwards [eventually_ge_atTop 6000000000] with L hL
  exact fun _ => actual_estimate hL

end
end RendezvousCells

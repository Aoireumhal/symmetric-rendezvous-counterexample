import CellAllSizes
import ClassicalOptimize

/-
A finite-size separation between the nine-slot game upper bound and the
classical strategy reoptimized at the *same* size, rather than its limit.
The game index n denotes N=n+2 physical sites.
-/
namespace RendezvousFiniteGain
open Rendezvous RendezvousCells RendezvousClassicalOptimize RendezvousGroups
open scoped ENNReal

private noncomputable def cap (k : ℕ) : ℝ :=
  (8126699 / 10000000 + 534 / (k:ℝ)) / (1 - 193894 / 10000000 - 175 / (k:ℝ))

theorem finite_same_size {n k : ℕ} (hk : 3000 ≤ k) (hn : k ≤ n) (g : ℝ)
    (cert : cap k + 129 / (k:ℝ) + g ≤ 82888 / 100000) :
    value n / (n+2:ℕ) ≤ ENNReal.ofReal (optimizedCost n - g) := by
  let L := (n+1)/3
  let r := (n+1)%3
  have lp : 1000≤L := by dsimp [L];omega
  have sc : r≤2 := by dsimp [r];omega
  have ni : gameIndex L+r=n := by dsimp [gameIndex,L,r];omega
  have lim := all_residues lp sc
  rw [ni] at lim
  have kp : (0:ℝ)<k := by exact_mod_cast (by omega : 0<k)
  have km : (k:ℝ)≤3*(L:ℝ)+1 := by
    exact_mod_cast (show k≤3*L+1 by dsimp [L];omega)
  have kN : (k:ℝ) ≤ ((n+2:ℕ):ℝ) := by exact_mod_cast (by omega : k ≤ n+2)
  have ku : (3000:ℝ) ≤ k := by exact_mod_cast hk
  have hs := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤175) kp km
  have ha := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤534) kp km
  have he := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤129) kp kN
  have ds := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤175) (by norm_num : (0:ℝ)<3000) ku
  have den : 0<1-(193894/10000000:ℝ)-175/k := by linarith only [ds]
  have dpos : 0<1-(candidateEnd cellExp+175/(3*(L:ℝ)+1)) := by
    linarith only [den,hs,candidate_end_le]
  have bound : finiteCap L ≤ cap k := by
    unfold finiteCap cap
    apply (div_le_div_of_nonneg_right (by linarith only [ha,candidate_area_le] :
      candidateArea cellExp+534/(3*(L:ℝ)+1) ≤ 8126699/10000000+534/(k:ℝ)) dpos.le).trans
    apply div_le_div_of_nonneg_left (by positivity) den
    linarith only [hs,candidate_end_le]
  have oe := (abs_le.mp (optimized_error (n:=n) (by omega))).1
  apply lim.trans (ENNReal.ofReal_le_ofReal ?_)
  linarith only [bound,he,oe,cert,aw_above]

/-- For N≥6,000,002, the normalized game value is at least 4e-6 below
the reoptimized classical cost at that size. -/
theorem six_million {n:ℕ} (h:6000000≤n) :
    value n/(n+2:ℕ) ≤ ENNReal.ofReal (optimizedCost n - 4/1000000) := by
  apply finite_same_size (k:=6000000) (by decide) h
  norm_num [cap]

/-- For N≥20,000,002 the gap is at least 1e-4 per site. -/
theorem twenty_million {n:ℕ} (h:20000000≤n) :
    value n/(n+2:ℕ) ≤ ENNReal.ofReal (optimizedCost n - 1/10000) := by
  apply finite_same_size (k:=20000000) (by decide) h
  norm_num [cap]

#print axioms finite_same_size
#print axioms six_million
#print axioms twenty_million
end RendezvousFiniteGain

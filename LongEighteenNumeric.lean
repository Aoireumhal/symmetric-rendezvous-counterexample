module

public import LongIntegral
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section
namespace RendezvousLong
open Finset

noncomputable section

def eighteenExp : ℝ := Real.exp (-(1:ℝ)/3)
def eighteenExpLo : ℝ := 7165313105737892/10000000000000000
def eighteenExpHi : ℝ := 7165313105737893/10000000000000000

theorem eighteenExp_enclosure : eighteenExpLo ≤ eighteenExp ∧ eighteenExp ≤ eighteenExpHi := by
  have h := Real.exp_bound (x := -(1:ℝ)/3) (by norm_num) (n := 15) (by decide)
  rw [abs_sub_le_iff] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  unfold eighteenExpLo eighteenExpHi eighteenExp
  constructor <;> linarith only [h.1, h.2]

def eighteenAreaCoeffs : Fin 19 → ℤ := ![46983802207012184992, -23080985988301256, -492553930946059152, -4091127462522243306, -11658272928579432, -55261312926134564, -2552751686500341734, -7731289976334006, -35059681820094022, -1571606391574215978, -7237775592937944, -20186051391140826, -1178763288712630128, 0, 0, -1534423839663979314, 0, 0, -1774228953479401944]

def eighteenEndCoeffs : Fin 19 → ℤ := ![449300749401, 0, 0, 20817267476976, 4248398779624, 0, 477501274018271, 105159080406689, 229876920767433, 5991589555670881, 1210573284991311, 1758934085572086, 46914233213621529, 0, 0, 190470077341328763, 0, 0, 295704825579900324]


def eighteenAreaPoly (z : ℝ) : ℝ :=
  (∑ j : Fin 19, (eighteenAreaCoeffs j : ℝ)*z^j.val)/54000000000000000000

def eighteenEndPoly (z : ℝ) : ℝ :=
  (∑ j : Fin 19, (eighteenEndCoeffs j : ℝ)*z^j.val)/9000000000000000000

private def capTerm (a : ℤ) (j : ℕ) : ℝ :=
  if a < 0 then (a : ℝ)*eighteenExpLo^j else (a : ℝ)*eighteenExpHi^j

private theorem term_le_cap (a : ℤ) (j : ℕ) : (a : ℝ)*eighteenExp^j ≤ capTerm a j := by
  unfold capTerm
  split
  · rename_i h
    apply mul_le_mul_of_nonpos_left _ (by exact_mod_cast h.le)
    exact pow_le_pow_left₀ (by norm_num [eighteenExpLo]) eighteenExp_enclosure.1 _
  · rename_i h
    apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast (le_of_not_gt h))
    exact pow_le_pow_left₀ (Real.exp_pos _).le eighteenExp_enclosure.2 _

set_option maxHeartbeats 2000000 in
theorem eighteenAreaPoly_le : eighteenAreaPoly eighteenExp ≤ 828366972008315/1000000000000000 := by
  unfold eighteenAreaPoly
  apply (div_le_iff₀ (by norm_num)).mpr
  apply (sum_le_sum (fun j _ => term_le_cap (eighteenAreaCoeffs j) j.val)).trans
  norm_num [Fin.sum_univ_succ, capTerm, eighteenAreaCoeffs, eighteenExpLo, eighteenExpHi]

set_option maxHeartbeats 2000000 in
theorem eighteenEndPoly_le : eighteenEndPoly eighteenExp ≤ 373565715639/1000000000000000 := by
  unfold eighteenEndPoly
  apply (div_le_iff₀ (by norm_num)).mpr
  apply (sum_le_sum (fun j _ => term_le_cap (eighteenEndCoeffs j) j.val)).trans
  norm_num [Fin.sum_univ_succ, capTerm, eighteenEndCoeffs, eighteenExpLo, eighteenExpHi]

theorem eighteen_polynomial_strict :
    eighteenEndPoly eighteenExp < 1 ∧
    eighteenAreaPoly eighteenExp / (1 - eighteenEndPoly eighteenExp) < 82867653716/100000000000 := by
  have ready : eighteenEndPoly eighteenExp < 1 := by linarith only [eighteenEndPoly_le]
  refine ⟨ready, (div_lt_iff₀ (sub_pos.mpr ready)).mpr ?_⟩
  linarith only [eighteenAreaPoly_le, eighteenEndPoly_le]

end
end RendezvousLong

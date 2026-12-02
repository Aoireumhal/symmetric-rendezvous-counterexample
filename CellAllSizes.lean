module
public import CellRefutation
public import PaddingCampaign
import all CellTransfer
@[expose] public section
namespace RendezvousCells
open Finset Filter Rendezvous RendezvousGroups RendezvousCampaign
open scoped ENNReal Topology
noncomputable section

def limitRatio : ℝ := candidateArea cellExp / (1-candidateEnd cellExp)
def finiteCap (L : ℕ) : ℝ :=
  (candidateArea cellExp+534/(3*(L:ℝ)+1))/(1-(candidateEnd cellExp+175/(3*(L:ℝ)+1)))

/-- A comparison on the three physical sizes 3L+1, 3L+2, and 3L+3
simultaneously, prior to taking a limit. -/
theorem all_residues {L r : ℕ} (large : 1000≤L) (small : r≤2) :
    value (gameIndex L+r)/(gameIndex L+r+2:ℕ) ≤ ENNReal.ofReal (finiteCap L) := by
  let N : ℝ := 3*(L:ℝ)+1
  have hL : 0<L := by omega
  have two : 2≤L := by omega
  have Np : 0<N := by dsimp [N];positivity
  have lr : (1000:ℝ)≤L := by exact_mod_cast large
  have nr : (3001:ℝ)≤N := by dsimp [N];linarith
  let route := campaignRoute hL
  let w := tokenWeight L
  let R := fun a => extendedWord r (route a)
  let M := periodMiss R w
  let old := periodMiss route w
  have den : (gameIndex L:ℝ)+2=N := by dsimp [N];exact_mod_cast game_size hL
  have den' : ((gameIndex L+r+2:ℕ):ℝ)=N+r := by push_cast;linarith only [den]
  have rr : (r:ℝ)≤2 := by exact_mod_cast small
  have bound (j : Fin 10) {k : ℕ} (hk : k≤L) :
      M (j.val*L+k)≤mixtureProfile j.val ((k:ℝ)/L)+175/N := by
    have one := extended_period route w tokenWeight_nonneg (tokenWeight_total L) r (j.val*L+k)
    rw [den] at one
    have base : old (j.val*L+k) ≤ mixtureProfile j.val ((k:ℝ)/L)+173/N := by
      change periodMiss (campaignRoute hL) (tokenWeight L) _≤_
      rw [periodMiss_codes]
      exact weighted_error _ _ _ (fun a b => truePair_profile_upper two hk a b j)
    have extra:=div_le_div_of_nonneg_right rr Np.le
    change M (j.val*L+k)≤old (j.val*L+k)+(r:ℝ)/N at one
    calc
      _ ≤ _ := one
      _ ≤ _ := add_le_add base extra
      _ = _ := by ring
  have endBound : M (9*L)≤candidateEnd cellExp+175/N := by
    have q:=bound 9 (k:=0) (Nat.zero_le L)
    change M (9*L+0)≤mixtureProfile 9 ((0:ℝ)/L)+175/N at q
    simpa only [Nat.add_zero,zero_div,expected_terminal] using q
  have bound175 : (175:ℝ)/N≤175/3001 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) nr
  have denom : 0<1-(candidateEnd cellExp+175/N) := by
    linarith only [candidate_end_le,bound175]
  have sMiss : M (durationIndex L+2)<1 := by rw [duration_size hL];linarith only [denom,endBound]
  have integral := integrated_prefix hL M (175/N) (fun j k hk =>
    bound (j.castLE (by decide : 9≤10)) (mem_range.mp hk).le)
  have upper : (∑ k∈range (9*L),M k) ≤ N*candidateArea cellExp+534 := by
    have stretch : (9*(L:ℝ))≤3*N := by dsimp [N];linarith
    have scale := mul_le_mul_of_nonneg_right stretch (show 0≤175/N by positivity)
    have cancel : 3*N*(175/N)=525 := by field_simp;ring
    change _ ≤ N*candidateArea cellExp+9+9*(L:ℝ)*(175/N) at integral
    linarith only [integral,scale,cancel]
  have aN : 0≤∑ k∈range (9*L),M k := by
    apply sum_nonneg;intro k _
    change 0≤∑ a,∑ b,w a*w b*campaignMiss (R a) (R b) k
    apply sum_nonneg;intro a _;apply sum_nonneg;intro b _
    apply mul_nonneg (mul_nonneg (tokenWeight_nonneg _) (tokenWeight_nonneg _))
    unfold campaignMiss prob;positivity
  have area : periodArea R w ≤ candidateArea cellExp+534/N := by
    unfold periodArea;rw [Fin.sum_univ_eq_sum_range,duration_size hL,den']
    change (∑ k∈range (9*L),M k)/(N+(r:ℝ)) ≤ _
    apply (div_le_div_of_nonneg_left aN Np (by linarith [Nat.cast_nonneg (α:=ℝ) r])).trans
    apply (div_le_iff₀ Np).mpr
    convert upper using 1 <;> field_simp <;> ring
  have a0 : 0≤candidateArea cellExp+534/N := by
    have n0 := div_nonneg (aN.trans upper) Np.le
    convert n0 using 1 <;> field_simp <;> ring
  have s := periodic_value_upper R w tokenWeight_nonneg (tokenWeight_total L) sMiss
  apply s.trans (ENNReal.ofReal_le_ofReal ?_)
  change periodArea R w / (1-M (durationIndex L+2)) ≤ _
  rw [duration_size hL]
  exact (div_le_div_of_nonneg_right area (by linarith only [endBound,denom])).trans
    (div_le_div_of_nonneg_left a0 denom (by linarith only [endBound]))

theorem finiteCap_tendsto : Tendsto finiteCap atTop (𝓝 limitRatio) := by
  have hn : Tendsto (fun L : ℕ => 3*(L:ℝ)+1) atTop atTop := by
    apply tendsto_atTop.2;intro b
    obtain ⟨k,hk⟩ := exists_nat_ge b
    filter_upwards [eventually_ge_atTop k] with L hL
    have h : (k:ℝ)≤L := by exact_mod_cast hL
    linarith only [hk,h,Nat.cast_nonneg (α:=ℝ) L]
  have first : Tendsto (fun L : ℕ => 534/(3*(L:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have second : Tendsto (fun L : ℕ => 175/(3*(L:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have numerator := (tendsto_const_nhds (x:=candidateArea cellExp)).add first
  have denominator := (tendsto_const_nhds (x:=(1:ℝ))).sub
    ((tendsto_const_nhds (x:=candidateEnd cellExp)).add second)
  change Tendsto (fun L : ℕ => (candidateArea cellExp+534/(3*(L:ℝ)+1))/(1-(candidateEnd cellExp+175/(3*(L:ℝ)+1)))) atTop (𝓝 (candidateArea cellExp/(1-candidateEnd cellExp)))
  simpa only [Pi.div_def,Pi.sub_def,Pi.add_def,add_zero] using numerator.div denominator
    (by linarith only [candidate_end_le] : (1:ℝ)-(candidateEnd cellExp+0)≠0)

/-- The same asymptotic improvement holds along the entire sequence of numbers
of locations, including the two remaining residue classes. -/
theorem all_sizes_limsup :
    limsup (fun n : ℕ => value n/(n+2 : ℕ)) atTop ≤ ENNReal.ofReal limitRatio := by
  let groups (n : ℕ) := (n+1)/3
  have inc : Tendsto groups atTop atTop := by
    apply tendsto_atTop.2;intro b
    filter_upwards [eventually_ge_atTop (3*b)] with n h
    dsimp [groups];omega
  have cap : Tendsto (fun n => ENNReal.ofReal (finiteCap (groups n))) atTop (𝓝 (ENNReal.ofReal limitRatio)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (finiteCap_tendsto.comp inc)
  have bound : ∀ᶠ n : ℕ in atTop, value n/(n+2:ℕ) ≤ ENNReal.ofReal (finiteCap (groups n)) := by
    filter_upwards [eventually_ge_atTop 3000] with n hn
    let r := (n+1)%3
    have large : 1000≤groups n := by dsimp [groups];omega
    have small : r≤2 := by dsimp [r];omega
    have eq : gameIndex (groups n)+r=n := by dsimp [gameIndex,groups,r];omega
    simpa only [eq] using all_residues large small
  exact (limsup_le_limsup bound).trans_eq cap.limsup_eq

theorem all_sizes_below_aw :
    limsup (fun n : ℕ => value n/(n+2 : ℕ)) atTop < ENNReal.ofReal awConstant := by
  apply all_sizes_limsup.trans_lt
  apply (ENNReal.ofReal_lt_ofReal_iff (by linarith only [aw_above])).2
  exact candidate_renewal_lt.trans ((by norm_num : (82874/100000:ℝ)<82888/100000).trans aw_above)

/-- An explicit finite threshold, considerably smaller than the one obtained
by separately rounding each prefix error to 10⁻⁸. -/
theorem five_million_sites {n : ℕ} (large : 5000000 ≤ n) :
    value n/(n+2:ℕ) ≤ ENNReal.ofReal (82888/100000) := by
  let L := (n+1)/3
  let r := (n+1)%3
  have lp : 1000≤L := by dsimp [L];omega
  have sc : r≤2 := by dsimp [r];omega
  have ni : gameIndex L+r=n := by dsimp [gameIndex,L,r];omega
  have limit := all_residues lp sc
  rw [ni] at limit
  apply limit.trans (ENNReal.ofReal_le_ofReal ?_)
  have N : (5000000:ℝ)≤3*(L:ℝ)+1 := by
    exact_mod_cast (show 5000000≤3*L+1 by dsimp [L];omega)
  have upperA := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤534) (by norm_num) N
  have upperS := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤175) (by norm_num) N
  unfold finiteCap
  apply (div_le_iff₀ (by linarith only [candidate_end_le,upperS])).mpr
  linarith only [candidate_area_le,candidate_end_le,upperA,upperS]

end
end RendezvousCells

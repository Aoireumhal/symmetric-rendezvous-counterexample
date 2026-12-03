module

public import LongGate
public import GroupedTourClock
import all PureBoardScale

@[expose] public section
namespace RendezvousLong
open Finset Rendezvous RendezvousCampaign RendezvousSparse RendezvousExposure RendezvousHeavy RendezvousGroups

noncomputable section

def doubles {T : ℕ} (L : ℕ) (a b : Word T) (j k : ℕ) : Finset (Moment T L) :=
  (prefixCells T L j k).filter fun si ↦ a si.1≠none ∧ b si.1≠none

def embedding {T : ℕ} (L : ℕ) (a : Word T) : CellMap T L (3*L+1) :=
  fun s => ⟨groupPoint ((a s).getD 0),fun _ _ h ↦ (groupPoint_inj.mp h).2⟩

theorem prefix_light_pairs {T L : ℕ} (a b : Word T) (o p : Orders T L) (j k : ℕ) :
    RendezvousGrouped.lightPairs (prefixBoard (a,o) (b,p) j k) 0 0 =
      (doubles L a b j k).image (doubleEdge (embedding L a) (embedding L b) (o,p)) := by
  have eq (w : Word T) (ord : Orders T L) (si : Moment T L) (active : w si.1≠none) :
      visit w ord si.1 si.2 = embedding L w si.1 (ord si.1 si.2) := by
    cases h : w si.1 with
    | none => exact (active h).elim
    | some g => simp [visit,embedding,h]
  ext z
  constructor
  · intro hz
    obtain ⟨mem,hx,hy⟩ := mem_filter.mp hz
    obtain ⟨si,inPrefix,rfl⟩ := mem_image.mp mem
    have ha : a si.1≠none := fun h => hx ((visit_home ..).mpr h)
    have hb : b si.1≠none := fun h => hy ((visit_home ..).mpr h)
    exact mem_image.mpr ⟨si,mem_filter.mpr ⟨inPrefix,ha,hb⟩,
      Prod.ext (eq a o si ha).symm (eq b p si hb).symm⟩
  · intro hz
    obtain ⟨si,mem,rfl⟩ := mem_image.mp hz
    obtain ⟨inPrefix,ha,hb⟩ := mem_filter.mp mem
    have eg : doubleEdge (embedding L a) (embedding L b) (o,p) si =
        (visit a o si.1 si.2,visit b p si.1 si.2) :=
      Prod.ext (eq a o si ha).symm (eq b p si hb).symm
    rw [eg]
    exact mem_filter.mpr ⟨mem_image_of_mem _ inPrefix,
      fun h => ha ((visit_home ..).mp h),fun h => hb ((visit_home ..).mp h)⟩

/-- The normalized comparison profile on the lattice of actual visit times. -/
def profile {T : ℕ} (L : ℕ) (a b : Word T) (j k : ℕ) : ℝ :=
  ((((3*L-covered L a b j k : ℕ):ℝ)/(3*(L:ℝ))) *
   (((3*L-covered L b a j k : ℕ):ℝ)/(3*(L:ℝ)))) *
    Real.exp (-(((doubles L a b j k).card:ℝ)/(3*(L:ℝ))))

def truePair {T L : ℕ} (hL : 0<L) (hT : 2≤T*L) (a b : Word T) (h : ℕ) : ℝ :=
  (∑ X : Orders T L × Orders T L,
      campaignMiss (route hL hT (a,X.1)) (route hL hT (b,X.2)) h) /
    (Fintype.card (Orders T L × Orders T L):ℝ)

private theorem clock_cost {T L m : ℕ} (hL : 0<L) (hm : m≤T*L) :
    Real.exp (-(m:ℝ)/(3*(L:ℝ)+1))≤
    Real.exp (-(m:ℝ)/(3*(L:ℝ))) + (T:ℝ)/(3*(L:ℝ)+1) := by
  have hpos : (0:ℝ)<L := by exact_mod_cast hL
  have hp : (0:ℝ)<3*(L:ℝ) := by positivity
  have hc : (m:ℝ)≤T*(L:ℝ) := by exact_mod_cast hm
  have gap : (m:ℝ)/(3*(L:ℝ))≤(m:ℝ)/(3*(L:ℝ)+1)+T/(3*(L:ℝ)+1) := by
    have eq : (m:ℝ)/(3*(L:ℝ))-(m:ℝ)/(3*(L:ℝ)+1)=((m:ℝ)/(3*(L:ℝ)))/(3*(L:ℝ)+1) := by
      field_simp
      ring
    have mm : (m:ℝ)/(3*(L:ℝ)) ≤ T := (div_le_iff₀ hp).mpr (by nlinarith)
    have ds := div_le_div_of_nonneg_right mm (show 0≤3*(L:ℝ)+1 by positivity)
    linarith only [eq,ds]
  have h := RendezvousStability.exp_lip (x:=(m:ℝ)/(3*(L:ℝ))) (y:=(m:ℝ)/(3*(L:ℝ)+1))
    (by positivity) (by positivity) (show 0≤(T:ℝ)/(3*(L:ℝ)+1) by positivity) gap
  simp only [neg_div]
  linarith only [h]

/-- Uniform physical prefix bound for arbitrary finite routes of any fixed
slot count. In particular no gate-count assumption is imposed on the routes. -/
theorem truePair_profile_upper {T L : ℕ} (hL : 2≤L) (hT : 2≤T*L) (a b : Word T)
    (j k : ℕ) (hk : k≤L) :
    truePair (by omega : 0<L) hT a b (j*L+k) ≤
      profile L a b j k + ((T:ℝ)^2+13*T+3)/(3*(L:ℝ)+1) := by
  let I := doubles L a b j k
  let R := covered L a b j k
  let C := covered L b a j k
  let G := exposedMass L R C
  let board (X : Orders T L × Orders T L) := prefixBoard (a,X.1) (b,X.2) j k
  have pos : 0<L := by omega
  have gate (X : Orders T L × Orders T L) :
      prob (fun π : Equiv.Perm (Fin (3*L+1)) =>
        RendezvousHeavy.gate (board X) {0} {0} (readout {0} {0} π))=G := by
    rw [RendezvousGrouped.two_home_gate_probability]
    dsimp only [board,G,exposedMass,R,C]
    rw [rowStars_count _ _ _ _ hk,colStars_count _ _ _ _ hk]
    rw [Nat.add_sub_cancel,show 3*L+1-2=3*L-1 by omega,mul_comm
      ((3*L-covered L b a j k:ℕ):ℝ)]
  have estimate := mean_two_home_upper_of_size (by omega : 6≤3*L+1) pos (by omega)
    (embedding L a) (embedding L b) I 0 0 board
    (fun X => prefix_light_pairs a b X.1 X.2 j k) G (exposedMass_nonneg _ _ _)
    (exposedMass_le_one pos) gate
  have ci : I.card≤T*L := by simpa [Fintype.card_prod] using card_le_univ I
  have pure := clock_cost pos ci
  let U := (((3*L-R:ℕ):ℝ)/(3*(L:ℝ)))
  let V := (((3*L-C:ℕ):ℝ)/(3*(L:ℝ)))
  have lpos : (0:ℝ)<L := by exact_mod_cast pos
  have g : G≤U*V := by
    dsimp only [G]
    rw [exposedMass_factor pos]
    have alpha : (3*(L:ℝ))/(3*(L:ℝ)+1)≤1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right alpha (by positivity)).trans_eq (one_mul _)
  have ge := mul_le_mul_of_nonneg_left pure (exposedMass_nonneg L R C)
  have gx := mul_le_mul_of_nonneg_right g
    (Real.exp_nonneg (-((I.card:ℝ)/(3*(L:ℝ)))))
  have le1 := mul_le_mul_of_nonneg_right (exposedMass_le_one (r:=R) (c:=C) pos)
    (show 0≤(T:ℝ)/(3*(L:ℝ)+1) by positivity)
  unfold truePair
  simp_rw [campaignMiss_board pos hT _ _ j k hk]
  apply estimate.trans
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  change G*Real.exp (-(I.card:ℝ)/(3*(L:ℝ)+1))+_ ≤
    U*V*Real.exp (-((I.card:ℝ)/(3*(L:ℝ))))+_
  change G * Real.exp (-(I.card:ℝ)/(3*(L:ℝ)+1)) ≤
    G * (Real.exp (-(I.card:ℝ)/(3*(L:ℝ)))+(T:ℝ)/(3*(L:ℝ)+1)) at ge
  change G * ((T:ℝ)/(3*(L:ℝ)+1)) ≤ 1 * ((T:ℝ)/(3*(L:ℝ)+1)) at le1
  simp only [mul_add,one_mul] at ge le1
  simp only [← add_assoc]
  rw [show ((T:ℝ)^2+13*T+3)/(3*(L:ℝ)+1) =
    ((T:ℝ)^2+12*T+3)/(3*(L:ℝ)+1)+T/(3*(L:ℝ)+1) by ring]
  simp only [neg_div] at *
  linarith only [ge,gx,le1]

end
end RendezvousLong

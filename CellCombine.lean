module
public import CellProfile
public import CampaignRenewal
@[expose] public section
namespace RendezvousCells
open Finset Rendezvous
open scoped ENNReal
noncomputable section

def mean (f : Code → Code → ℝ) := ∑ a, ∑ b, mass a*mass b*f a b

theorem mass_nonnegative (a : Code) : 0≤mass a := by unfold mass;positivity
theorem mass_sum : ∑ a,mass a=1 := by
  simp only [mass,←sum_div,←Nat.cast_sum,weight_total];norm_num

private theorem mean_const (c : ℝ) : mean (fun _ _ => c)=c := by
  have total : (∑ a, ∑ b,mass a*mass b)=1 := by
    simp only [←mul_sum,mass_sum,mul_one]
  simp only [mean,←sum_mul,total,one_mul]
private theorem mean_add (f g : Code → Code → ℝ) :
    mean (fun a b => f a b+g a b)=mean f +mean g := by simp [mean,mul_add,sum_add_distrib]
private theorem mean_scale (c : ℝ) (f : Code → Code → ℝ) :
    mean (fun a b => c*f a b)=c*mean f := by
  simp only [mean,Finset.mul_sum]; apply sum_congr rfl;intro a _
  apply sum_congr rfl;intro b _;ring
private theorem mean_mono {f g : Code → Code → ℝ} (h : ∀ a b,f a b≤g a b) :
    mean f ≤ mean g :=
  sum_le_sum (fun a _ => sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (h a b)
    (mul_nonneg (mass_nonnegative a) (mass_nonnegative b))))

private theorem mean_sum {ι : Type*} (s : Finset ι) (f : ι → Code → Code → ℝ) :
    (∑ i∈s,mean (f i)) = mean (fun a b => ∑ i∈s, f i a b) := by
  simp only [mean,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl;intro a _
  exact sum_comm

private theorem sum_blocks (f : ℕ → ℝ) (M L : ℕ) :
    (∑ i∈range (M*L),f i) = ∑ j∈range M,∑ k∈range L,f (j*L+k) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

def mixtureProfile (j : ℕ) (x : ℝ) := mean (fun a b => profile a b j x)

theorem expected_terminal : mixtureProfile 9 0 = candidateEnd cellExp := by
  simp only [mixtureProfile,profile_end,mean,candidateEnd]

theorem integrated_prefix {L : ℕ} (hp : 0<L) (miss : ℕ → ℝ) (ε : ℝ)
    (pointwise : ∀ j : Slot, ∀ k∈range L, miss (j.val*L+k) ≤ mixtureProfile j.val ((k:ℝ)/L) + ε) :
    (∑ k∈range (9*L),miss k) ≤ (3*(L:ℝ)+1)*candidateArea cellExp+9+(9*(L:ℝ))*ε := by
  have per (j : Slot) :
      (∑ k∈range L,miss (j.val*L+k)) ≤
      (3*(L:ℝ)+1)*mean (fun a b => slotArea a b j cellExp)+1+L*ε := by
    have one:=sum_le_sum (s:=range L) (pointwise j)
    simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mixtureProfile] at one
    rw [mean_sum] at one
    have h:=mean_mono (fun a b => slot_sum_upper a b j L hp)
    have split : mean (fun a b => (3*(L:ℝ)+1)*slotArea a b j cellExp+1) =
        (3*(L:ℝ)+1)*mean (fun a b => slotArea a b j cellExp)+1 :=
      (mean_add _ _).trans (by rw [mean_scale,mean_const])
    rw [split] at h
    linarith only [one,h]
  rw [sum_blocks,←Fin.sum_univ_eq_sum_range]
  have h:=sum_le_sum (s:=univ) (fun j _ => per j)
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mean_sum] at h
  change _ ≤ (3*(L:ℝ)+1)*mean (fun a b => ∑ j : Slot, slotArea a b j cellExp)+9+9*(L:ℝ)*ε
  convert h using 1 <;> push_cast <;> ring

/-- A fixed error tolerance suffices to separate the resulting infinite play
from the Anderson–Weber coefficient. All constants are rational. -/
theorem finite_margin {L : ℕ} (large : 100000000≤L) (miss : ℕ → ℝ)
    (pre : ∀ j : Slot, ∀ k∈range L, miss (j.val*L+k) ≤ mixtureProfile j.val ((k:ℝ)/L) + 1/100000000)
    (last : miss (9*L) ≤ mixtureProfile 9 0 + 1/100000000) :
    miss (9*L)<1 ∧ ((∑ k∈range (9*L),miss k)/(3*(L:ℝ)+1))/(1-miss (9*L))<82874/100000 := by
  rw [expected_terminal] at last
  have limit := integrated_prefix (show 0<L by omega) miss (1/100000000) pre
  have lp : (100000000:ℝ)≤L := by exact_mod_cast large
  have dp : 0<3*(L:ℝ)+1 := by positivity
  have small : miss (9*L)<1 := by linarith only [candidate_end_le,last]
  refine ⟨small,(div_lt_iff₀ (sub_pos.mpr small)).mpr ?_⟩
  apply (div_lt_iff₀ dp).mpr
  have areaBound:=mul_le_mul_of_nonneg_left candidate_area_le dp.le
  have endBound := mul_le_mul_of_nonneg_right
    (show miss (9*L)≤193894/10000000+1/100000000 by linarith only [candidate_end_le,last]) dp.le
  nlinarith only [limit,areaBound,endBound,lp]

end
end RendezvousCells

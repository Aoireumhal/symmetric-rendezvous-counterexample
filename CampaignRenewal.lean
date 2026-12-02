module
public import CampaignEmbed
public import CorrelatedUpper
import all CorrelatedUpper
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Fresh periodic labels allow exact independent repeats conditional
on every physical relative labeling. -/
public section
namespace RendezvousCampaign
open Finset Rendezvous
open scoped ENNReal
noncomputable section

@[expose] def campaignMiss {n length : ℕ} (x y : Prefix n (length+2)) (h : ℕ) :=
  prob (fun π : Renaming n ↦ ∀i : Fin (length+2),i.val<h → x i≠π (y i))
@[expose] def periodMiss {n length} {A : Type*} [Fintype A] (route : A→Prefix n (length+2)) (w : A→ℝ) (h : ℕ) :=
  RendezvousEpoch.double w (fun x y ↦ campaignMiss (route x) (route y) h)
@[expose] def periodArea {n length} {A : Type*} [Fintype A] (route : A→Prefix n (length+2)) (w : A→ℝ) :=
  (∑ h : Fin (length+2),periodMiss route w h.val)/(n+2:ℕ)

private def renamedRoute {n length} {A : Type*} (route : A→Prefix n (length+2)) (t : A×Renaming n) : Prefix n (length+2) :=fun i ↦ t.2 (route t.1 i)
private def renamedWeight {n} {A : Type*} (w : A→ℝ) (t : A×Renaming n) : ℝ :=w t.1/(Fintype.card (Renaming n):ℝ)
private theorem renamedTotal {n} {A : Type*} [Fintype A] (w : A→ℝ) (hw : ∑a,w a=1) :
    ∑ t : A×Renaming n,renamedWeight w t=1:=by
  unfold renamedWeight;rw [Fintype.sum_prod_type];simp only [sum_const,card_univ,nsmul_eq_mul]
  have e (a:A) : (Fintype.card (Renaming n):ℝ)*(w a/(Fintype.card (Renaming n):ℝ))=w a:=by field_simp
  simp_rw [e];exact hw
def periodicStrategy {n length} {A : Type*} [Fintype A] (route : A→Prefix n (length+2)) (w : A→ℝ)
    (hw : ∀a,0≤w a) (total : ∑a,w a=1) : Strategy n :=
  independentCampaigns (renamedRoute route) (fun _ ↦ renamedWeight w)
    (fun _ t ↦ div_nonneg (hw t.1) (Nat.cast_nonneg _)) (fun _ ↦ renamedTotal w total)

private def renamedMiss {n length : ℕ} (x y : Prefix n (length+2)) (π : Renaming n) (h : ℕ)
    (t : Renaming n × Renaming n) : Prop :=
  ∀ i : Fin (length + 2), i.val < h → t.1 (x i) ≠ π (t.2 (y i))

private theorem renamedMiss_prob {n length : ℕ} (x y : Prefix n (length+2)) (π : Renaming n) (h : ℕ) :
    Rendezvous.prob (renamedMiss x y π h) = campaignMiss x y h := by
  let e := RendezvousEpoch.relativeLabels π
  let E := fun θ : Renaming n ↦ ∀ i : Fin (length+2), i.val<h → x i ≠ θ (y i)
  have hE (t : Renaming n × Renaming n) : renamedMiss x y π h t ↔ True ∧ E (e t).2 := by
    change (∀ i : Fin (length + 2), i.val < h → t.1 (x i) ≠ π (t.2 (y i))) ↔
      True ∧ ∀ i : Fin (length+2), i.val<h → x i ≠ t.1.symm (π (t.2 (y i)))
    simp [Equiv.eq_symm_apply]
  rw [Rendezvous.prob_congr e (q := fun u ↦ True ∧ E u.2) hE, prob_prod (fun _ : Renaming n ↦ True) E]
  have hu : Rendezvous.prob (fun _ : Renaming n ↦ True) = 1 := by
    simp [Rendezvous.prob, Nat.card_eq_fintype_card]
  rw [hu, one_mul]
  rfl

private theorem renamed_score {n length : ℕ} {A : Type*} [Fintype A] (route : A → Prefix n (length+2)) (w : A→ℝ) (π : Renaming n) (h : ℕ) :
    RendezvousCampaign.conditionalMiss (renamedRoute route) (renamedWeight (n:=n) w) π h =
      periodMiss route w h := by
  classical
  let D : ℝ := Fintype.card (Renaming n)
  let F (x y : A) (σ τ : Renaming n) :=
    (w x / D) * (w y / D) * (if renamedMiss (route x) (route y) π h (σ, τ) then (1 : ℝ) else 0)
  have expand : RendezvousCampaign.conditionalMiss (renamedRoute route) (renamedWeight (n:=n) w) π h =
      ∑ x : A, ∑ σ : Renaming n, ∑ y : A, ∑ τ : Renaming n, F x y σ τ := by
    unfold conditionalMiss
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro σ _
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro τ _
    dsimp only [F, renamedWeight, D]
    have he : (∀ i : Fin (length + 2), i.val < h →
        renamedRoute route (x, σ) i ≠ π (renamedRoute route (y, τ) i)) ↔
        renamedMiss (route x) (route y) π h (σ, τ) := Iff.rfl
    by_cases H : renamedMiss (route x) (route y) π h (σ, τ)
    · rw [ite_eq_left (he.mpr H), ite_eq_left H]
    · rw [ite_eq_right (fun hr ↦ H (he.mp hr)), ite_eq_right H]
  rw [expand]
  have swap (x : A) : (∑ σ : Renaming n, ∑ y : A, ∑ τ, F x y σ τ) =
      ∑ y : A, ∑ σ : Renaming n, ∑ τ, F x y σ τ := sum_comm
  simp_rw [swap]
  unfold periodMiss RendezvousEpoch.double
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  have hprob := renamedMiss_prob (route x) (route y) π h
  rw [RendezvousStars.prob_as_sum, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type] at hprob
  change (∑ σ, ∑ τ, F x y σ τ) = w x * w y * campaignMiss (route x) (route y) h
  rw [← hprob]
  change (∑ σ, ∑ τ, F x y σ τ) =
    w x * w y * ((∑ σ : Renaming n, ∑ τ : Renaming n,
      if renamedMiss (route x) (route y) π h (σ, τ) then (1 : ℝ) else 0) / (D * D))
  simp only [F, ← mul_sum]
  ring

theorem periodic_survival {n length m h} {A : Type*} [Fintype A] (route : A→Prefix n (length+2)) (w : A→ℝ)
    (hw : ∀a,0≤w a) (total : ∑a,w a=1) (hh : h<length+2) :
    survival (periodicStrategy route w hw total) (m*(length+2)+h)=(periodMiss route w (length+2))^m*periodMiss route w h:=by
  unfold periodicStrategy
  rw [independentCampaigns_survival (m:=m) (renamedRoute route) (fun _ ↦ renamedWeight (n:=n) w) (fun _ t ↦ div_nonneg (hw t.1) (Nat.cast_nonneg _)) (fun _ ↦ renamedTotal w total) hh]
  simp_rw [renamed_score];simp [mul_div_cancel_left₀]

private theorem miss_nonneg {n length h} {A : Type*} [Fintype A] (route : A→Prefix n (length+2)) (w : A→ℝ) (hw : ∀a,0≤w a) :
    0≤periodMiss route w h:=by
  unfold periodMiss RendezvousEpoch.double
  exact sum_nonneg (fun a _ ↦ sum_nonneg (fun b _ ↦ mul_nonneg (mul_nonneg (hw a) (hw b)) (by unfold campaignMiss prob;positivity)))

theorem periodic_cost {n length} {A : Type*} [Fintype A] (route : A→Prefix n (length+2)) (w : A→ℝ)
    (hw : ∀a,0≤w a) (total : ∑a,w a=1) (hs : periodMiss route w (length+2)<1) :
    expected (periodicStrategy route w hw total)/(n+2:ℕ)=ENNReal.ofReal (periodArea route w/(1-periodMiss route w (length+2))) :=by
  let K:=length+2;let N:=n+2
  let : NeZero K:=⟨by omega⟩
  have hp : (0:ℝ)<N:=by dsimp [N];positivity
  let S:=periodicStrategy route w hw total;let surv:=periodMiss route w K
  have sp : 0≤surv:=miss_nonneg route w hw
  have ap : 0≤periodArea route w:=by unfold periodArea;exact div_nonneg (sum_nonneg (fun i _ ↦ miss_nonneg route w hw)) hp.le
  have div (k) : ENNReal.ofReal (survival S k/(N:ℝ))=ENNReal.ofReal (survival S k)/(N:ℕ):=by rw [ENNReal.ofReal_div_of_pos hp,ENNReal.ofReal_natCast]
  have left : expected S/(N:ℕ)=∑' k,ENNReal.ofReal (survival S k/(N:ℝ)):=by unfold expected; simp_rw [div];simp only [div_eq_mul_inv,ENNReal.tsum_mul_right]
  change expected S/(N:ℕ)=_
  rw [left,←(Nat.divModEquiv K).symm.tsum_eq,tsum_prod']
  simp only [Nat.divModEquiv_symm_apply,tsum_fintype]
  have one (i : ℕ) : (∑j : Fin K,ENNReal.ofReal (survival S (i*K+j.val)/(N:ℝ)))=ENNReal.ofReal (surv^i*periodArea route w):=by
    rw [←ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ div_nonneg (RendezvousEpoch.survival_nonneg S) hp.le)]
    congr 1
    have term (j : Fin K) : survival S (i*K+j.val)/(N:ℝ)=surv^i*(periodMiss route w j.val/N):=by rw [show survival S (i*K+j.val)=_ from periodic_survival route w hw total j.isLt,mul_div_assoc]
    simp_rw [term];rw [←mul_sum];congr 1;unfold periodArea;simp only [div_eq_mul_inv,Finset.sum_mul,N,K]
  simp_rw [one]
  have geo:=summable_geometric_of_lt_one sp hs
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (pow_nonneg sp i) ap) (geo.mul_right _),tsum_mul_right,tsum_geometric_of_lt_one sp hs]
  congr 1;change (1-surv)⁻¹*periodArea route w=periodArea route w/(1-surv);ring

theorem periodic_value_upper {n length} {A : Type*} [Fintype A] (route : A→Prefix n (length+2)) (w : A→ℝ)
    (hw : ∀a,0≤w a) (total : ∑a,w a=1) (hs : periodMiss route w (length+2)<1) :
    value n/(n+2:ℕ)≤ENNReal.ofReal (periodArea route w/(1-periodMiss route w (length+2))) :=by
  rw [←periodic_cost route w hw total hs]
  gcongr
  exact iInf_le _ (periodicStrategy route w hw total)

end
end RendezvousCampaign

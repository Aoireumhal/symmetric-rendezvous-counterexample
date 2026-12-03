module

public import LongPrefixBound

@[expose] public section
namespace RendezvousLong
open Finset Rendezvous RendezvousCampaign

noncomputable section

def tokenWeight {T L : ℕ} (w : Word T → ℝ) (a : Token T L) : ℝ :=
  w a.1/(Fintype.card (Orders T L):ℝ)

theorem tokenWeight_nonneg {T L : ℕ} {w : Word T → ℝ} (hw : ∀a,0≤w a) (a : Token T L) :
    0≤tokenWeight w a :=
  div_nonneg (hw a.1) (Nat.cast_nonneg _)

theorem tokenWeight_total {T L : ℕ} {w : Word T → ℝ} (total : ∑a,w a=1) :
    ∑ a : Token T L,tokenWeight w a=1 := by
  rw [Fintype.sum_prod_type]
  simp only [tokenWeight,sum_const,card_univ,nsmul_eq_mul]
  have e (a : Word T) : (Fintype.card (Orders T L):ℝ)*
      (w a/(Fintype.card (Orders T L):ℝ))=w a := by field_simp
  simp_rw [e]
  exact total

theorem periodMiss_words {T L : ℕ} (hL : 0<L) (hT : 2≤T*L) (w : Word T → ℝ) (h : ℕ) :
    periodMiss (route hL hT) (tokenWeight w) h=
      ∑ a,∑ b,w a*w b*truePair hL hT a b h := by
  unfold periodMiss RendezvousEpoch.double
  let D:ℝ := Fintype.card (Orders T L)
  let F (a b : Word T) (o p : Orders T L) :=
    campaignMiss (route hL hT (a,o)) (route hL hT (b,p)) h
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [sum_comm (s:=(univ : Finset (Orders T L))) (t:=(univ : Finset (Word T)))]
  apply sum_congr rfl
  intro b _
  unfold truePair
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  change (∑ o,∑ p,(w a/D)*(w b/D)*F a b o p)=w a*w b*((∑ o,∑ p,F a b o p)/(D*D))
  simp only [←mul_sum]
  ring

def mixture {T : ℕ} (L : ℕ) (w : Word T → ℝ) (j k : ℕ) : ℝ :=
  ∑ a,∑ b,w a*w b*profile L a b j k

def prefixError (T L r : ℕ) : ℝ := ((T:ℝ)^2+13*T+3+r)/(3*(L:ℝ)+1)

theorem padded_mixture_upper {T L : ℕ} (hL : 2≤L) (hT : 2≤T*L) (w : Word T → ℝ)
    (hw : ∀a,0≤w a) (total : ∑a,w a=1) (r j k : ℕ) (hk : k≤L) :
    periodMiss (fun a => extendedWord r (route (by omega) hT a)) (tokenWeight w) (j*L+k) ≤
      mixture L w j k + prefixError T L r := by
  have pos : 0<L := by omega
  have base := padded_period pos hT (tokenWeight w) (tokenWeight_nonneg hw)
    (tokenWeight_total total) r (j*L+k)
  have point := sum_le_sum (s:=(univ : Finset (Word T))) (fun a _ =>
    sum_le_sum (s:=(univ : Finset (Word T))) (fun b _ =>
      mul_le_mul_of_nonneg_left (truePair_profile_upper hL hT a b j k hk)
        (mul_nonneg (hw a) (hw b))))
  simp only [mul_add,sum_add_distrib,←sum_mul,←mul_sum,total,mul_one,one_mul] at point
  rw [periodMiss_words] at base
  have g : (gameIndex L : ℝ)+2 = 3*(L:ℝ)+1 := by
    have e := congrArg (fun n : ℕ => (n:ℝ)) (game_size pos)
    push_cast at e
    exact e
  rw [g] at base
  unfold mixture prefixError
  rw [add_div]
  linarith only [base,point]

def upperArea {T : ℕ} (L r : ℕ) (w : Word T → ℝ) : ℝ :=
  (∑ si : Moment T L, (mixture L w si.1.val si.2.val + prefixError T L r)) /
    ((gameIndex L+r+2:ℕ):ℝ)

def upperEnd {T : ℕ} (L r : ℕ) (w : Word T → ℝ) : ℝ :=
  mixture L w T 0 + prefixError T L r

/-- Physical upper bound with grid quadrature for arbitrary normalized word weights
and every padded board, after checking a positive renewal denominator. -/
theorem padded_value_of_mixture {T L : ℕ} (hL : 2≤L) (hT : 2≤T*L) (w : Word T → ℝ)
    (hw : ∀a,0≤w a) (total : ∑a,w a=1) (r : ℕ) (ready : upperEnd L r w<1) :
    value (gameIndex L+r)/(gameIndex L+r+2:ℕ) ≤
      ENNReal.ofReal (upperArea L r w/(1-upperEnd L r w)) := by
  have pos : 0<L := by omega
  let P := fun a => extendedWord r (route pos hT a)
  let weights : Token T L → ℝ := tokenWeight w
  let K := durationIndex T L+2
  let M := gameIndex L+r+2
  have last : periodMiss P weights K ≤ upperEnd L r w := by
    unfold K upperEnd
    rw [duration_size hT]
    simpa only [Nat.add_zero] using padded_mixture_upper hL hT w hw total r T 0 (Nat.zero_le L)
  have area : periodArea P weights ≤ upperArea L r w := by
    unfold periodArea upperArea
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
    let E : Moment T L ≃ Fin K := finProdFinEquiv.trans (finCongr (duration_size hT).symm)
    rw [← E.sum_comp]
    apply sum_le_sum
    rintro ⟨s,i⟩ _
    change periodMiss P weights (i.val+L*s.val) ≤ _
    rw [show i.val+L*s.val=s.val*L+i.val by ring]
    exact padded_mixture_upper hL hT w hw total r s.val i.val (Nat.le_of_lt i.isLt)
  have b0 : 0≤upperArea L r w := by
    unfold upperArea mixture profile prefixError
    exact div_nonneg (sum_nonneg fun si _ =>
      add_nonneg (sum_nonneg fun a _ => sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (hw a) (hw b)) (by positivity)) (by positivity)) (by positivity)
  apply (padded_value_upper pos hT weights (tokenWeight_nonneg hw) (tokenWeight_total total) r
    (last.trans_lt ready)).trans
  apply ENNReal.ofReal_le_ofReal
  exact (div_le_div_of_nonneg_right area (by linarith [last.trans_lt ready])).trans
    (div_le_div_of_nonneg_left b0 (by linarith) (by linarith))

end
end RendezvousLong

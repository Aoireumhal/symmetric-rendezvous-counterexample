module

public import StayUpper

/-! Unrestricted private randomized replies are modeled by consistent laws
of the whole finite role-contingency tree. Each tree can choose a different
route after each disclosed opponent role. The expected cost is the supremum
of its actual normalized truncated expectations, and the value is the
infimum over all such laws. -/
public section
namespace RendezvousReply
open Finset Filter
open scoped ENNReal
noncomputable section

@[expose] def zeroEquiv (n : ℕ) : Unit ≃ GameTree n 0 where
  toFun _ := .leaf
  invFun _ := ()
  left_inv := by intro u; cases u; rfl
  right_inv := by intro T; cases T; rfl

@[expose] def succEquiv (n k : ℕ) :
    ((Fin (n+2)→Fin (n+2)) × GameTree n k × GameTree n k) ≃ GameTree n (k+1) where
  toFun q := .node q.1 q.2.1 q.2.2
  invFun T := match T with | .node x w t => (x,w,t)
  left_inv := by intro q; rfl
  right_inv := by intro T; cases T; rfl

noncomputable instance treeFintype (n : ℕ) (k : ℕ) : Fintype (GameTree n k) := by
  induction k with
  | zero => exact Fintype.ofEquiv Unit (zeroEquiv n)
  | succ k ih => letI := ih; exact Fintype.ofEquiv _ (succEquiv n k)

noncomputable instance treeDecidableEq (n k : ℕ) : DecidableEq (GameTree n k) := Classical.decEq _

@[expose] def truncateTree {n : ℕ} : (k : ℕ)→GameTree n (k+1)→GameTree n k
  | 0,_ => .leaf
  | k+1,.node x w t => .node x (truncateTree k w) (truncateTree k t)

private theorem truncate_stay {n} (d : Fin (n+2)) (k : ℕ) :
    truncateTree k (stay d (k+1))=stay d k := by
  induction k with
  | zero => rfl
  | succ k ih => change GameTree.node _ (truncateTree k (stay d (k+1))) (truncateTree k (stay d (k+1)))=GameTree.node _ (stay d k) (stay d k); rw [ih]

structure ResponseLaw (n : ℕ) where
  mass (k : ℕ) : GameTree n k → ℝ
  nonneg : ∀ k T,0≤mass k T
  total : ∀ k,∑ T,mass k T=1
  consistent : ∀ k T, ∑ Q, (if truncateTree k Q=T then mass (k+1) Q else 0)=mass k T

@[expose] def responseValue (s : Parameters) (n : ℕ) : ℝ≥0∞ :=
  ⨅ S : ResponseLaw n, ⨆ k : ℕ,
    ENNReal.ofReal (∑ T,S.mass k T*homeMean univ (fun b ↦ T.value s b))

private def stayMass {n} (k : ℕ) (T : GameTree n k) : ℝ :=
  (∑ d : Fin (n+2),if stay d k=T then 1 else 0)/(n+2:ℕ)

private theorem at_one {n k} (d : Fin (n+2)) (f : GameTree n k→ℝ) :
    (∑ T : GameTree n k, (if stay d k=T then (1:ℝ) else 0)*f T)=f (stay d k) := by
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

private theorem stay_integral {n k} (f : GameTree n k→ℝ) :
    (∑ T,stayMass k T*f T)=homeMean univ (fun d ↦ f (stay d k)) := by
  unfold stayMass homeMean
  simp only [div_eq_mul_inv,card_univ,Fintype.card_fin]
  have factor (T : GameTree n k) :
      ((∑ d : Fin (n+2),if stay d k=T then (1:ℝ) else 0)*(↑(n+2:ℕ):ℝ)⁻¹)*f T=
      (∑ d : Fin (n+2),(if stay d k=T then (1:ℝ) else 0)*f T)*(↑(n+2:ℕ):ℝ)⁻¹ := by rw [←sum_mul]; ring
  simp_rw [factor]; rw [←sum_mul,sum_comm]; simp_rw [at_one]

private def stationaryLaw (n : ℕ) : ResponseLaw n where
  mass := stayMass
  nonneg k T := by
    unfold stayMass; apply div_nonneg _ (Nat.cast_nonneg _); apply sum_nonneg; intro d _; split <;> norm_num
  total k := by
    have h:=stay_integral (n:=n) (k:=k) (fun _ ↦ (1:ℝ))
    rw [mean_const _ (by simp)] at h
    simpa only [mul_one] using h
  consistent k T := by
    classical
    have h:=stay_integral (fun Q : GameTree n (k+1) ↦ if truncateTree k Q=T then (1:ℝ) else 0)
    simp only [truncate_stay,mul_ite,mul_one,mul_zero] at h
    simpa only [homeMean,stayMass,card_univ,Fintype.card_fin] using h

theorem response_upper (s : Parameters) (n : ℕ) :
    responseValue s n≤ENNReal.ofReal (s.c+1/(s.p*(n+2:ℕ))) := by
  apply (iInf_le _ (stationaryLaw n)).trans
  apply iSup_le; intro k; apply ENNReal.ofReal_le_ofReal
  change (∑ T,stayMass k T*homeMean univ (fun b ↦ T.value s b))≤_
  rw [stay_integral]; exact stationary_upper s k

/-- The normalized optimal infinite-horizon expected duration of *all*
unilateral randomized replies to the genuine classical fixed-home player
converges to the Anderson–Weber constant, even with role disclosures. -/
theorem response_squeeze :
    ∀ ε : ℝ,0<ε → ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Rendezvous.awConstant-ε)≤responseValue classicalParameters n ∧
      responseValue classicalParameters n≤ENNReal.ofReal (Rendezvous.awConstant+ε) := by
  intro ε hε
  let s:=classicalParameters
  obtain ⟨k,base⟩ := classical_physical_response ε hε
  have hp : 0<s.p := by
    by_contra! h; have hh:=le_antisymm h s.pos; have hq : s.q=1 := by linarith only [s.pq,hh]
    have he:=s.wait; rw [hh,hq] at he; linarith only [he,s.low]
  obtain ⟨M,hM⟩:=exists_nat_ge (1/(s.p*ε))
  filter_upwards [base,eventually_ge_atTop M] with n lower hn
  constructor
  · apply le_iInf; intro S; apply le_trans _ (le_iSup _ k)
    apply ENNReal.ofReal_le_ofReal
    have hh := sum_le_sum (s:=univ) (fun T _ ↦ mul_le_mul_of_nonneg_left (lower T) (S.nonneg k T))
    rw [←sum_mul,S.total,one_mul] at hh; exact hh
  · apply (response_upper s n).trans; apply ENNReal.ofReal_le_ofReal
    rw [parameters_optimal s]
    have NP : (0:ℝ)<(n+2:ℕ) := by positivity
    apply add_le_add_right
    apply (div_le_iff₀ (mul_pos hp NP)).2
    have h := (div_le_iff₀ (mul_pos hp hε)).1 (hM.trans (by exact_mod_cast (show M≤n+2 by omega) : (M:ℝ)≤(n+2:ℕ)))
    nlinarith only [h]


/-- Exact unrestricted single-player value in the sense of a topological
limit of extended-real expected meeting times. -/
theorem response_tendsto :
    Tendsto (responseValue classicalParameters) atTop (nhds (ENNReal.ofReal Rendezvous.awConstant)) := by
  let s:=classicalParameters
  have finite (n : ℕ) : responseValue s n≠⊤ :=
    (lt_of_le_of_lt (response_upper s n) ENNReal.ofReal_lt_top).ne
  have hc : 0≤Rendezvous.awConstant := by rw [parameters_optimal s]; linarith only [s.low]
  have realLimit : Tendsto (fun n ↦ (responseValue s n).toReal) atTop (nhds Rendezvous.awConstant) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ : 0<ε/2 := by linarith
    filter_upwards [response_squeeze (ε/2) hδ] with n bounds
    have lo := (ENNReal.ofReal_le_iff_le_toReal (finite n)).mp bounds.1
    have hi := (ENNReal.toReal_le_toReal (finite n) ENNReal.ofReal_ne_top).mpr bounds.2
    rw [ENNReal.toReal_ofReal (add_nonneg hc hδ.le)] at hi
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [lo,hi,hε]
  have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp realLimit
  simpa only [Function.comp_def,ENNReal.ofReal_toReal (finite _)] using he

end
end RendezvousReply

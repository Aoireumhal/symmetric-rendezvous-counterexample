module

public import ReplyRound

/-! A finite adaptive tree permits a fresh response after the opponent's
previous role has been disclosed. The uniform estimate is independent of the
tree and becomes the Anderson–Weber constant as the horizon tends to infinity. -/
public section
namespace RendezvousReply
open Set
noncomputable section

structure ResponseRound (a : ℝ) where
  k : ℕ
  u : ℝ
  δ : ℝ
  afterWait : ℝ
  tourClock : Fin k → ℝ
  prior : a ∈ Ioc (0:ℝ) 1
  toured : u ∈ Icc (0:ℝ) 1
  step_nonneg : 0≤δ
  clock_total : (k:ℝ)*δ=1-u
  ordered : Monotone tourClock
  visits : ∀ i,tourClock i∈Icc 0 u
  remaining : afterWait ∈ Icc (max 0 (a-u)) a

inductive RoleTree : ℕ → ℝ → Type where
  | terminal {a} : RoleTree 0 a
  | empty (t) : RoleTree (t+1) 0
  | branch {t a} (r : ResponseRound a) (ifWait : RoleTree t r.afterWait)
      (ifTour : RoleTree t a) : RoleTree (t+1) a

@[expose] def RoleTree.cost (s : Parameters) {t a} : RoleTree t a → ℝ
  | .terminal => 0
  | .empty _ => 0
  | @RoleTree.branch _ b r l h => roundArea s b r.u r.δ r.tourClock+
      s.p*(r.afterWait/b)*l.cost s+s.q*(r.u*Real.exp (-r.u))*h.cost s

@[expose] def attenuation (s : Parameters) := s.p+s.q/2

private theorem attenuation_range (s : Parameters) : attenuation s ∈ Ico (0:ℝ) 1 := by
  unfold attenuation; constructor <;> linarith [s.pos,s.qpos,s.small,s.pq]

private theorem wait_factor {a : ℝ} (r : ResponseRound a) :
    r.afterWait/a∈Icc (0:ℝ) 1 :=
  ⟨div_nonneg ((le_max_left ..).trans r.remaining.1) r.prior.1.le,
    (div_le_one r.prior.1).2 r.remaining.2⟩

private theorem tour_factor {a : ℝ} (r : ResponseRound a) :
    r.u*Real.exp (-r.u) ∈ Icc (0:ℝ) (1/2) := by
  constructor
  · positivity [r.toured.1]
  · rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp r.u,r.toured.2]

/-- Each admissible adaptive tree has the same uniform finite-horizon lower
bound, including trees that erase strictly fewer homes than their tour count. -/
theorem adaptive_response_lower (s : Parameters) {t a} (plan : RoleTree t a) (ha : a∈Icc (0:ℝ) 1) :
    s.c*a-s.c*(attenuation s)^t≤plan.cost s := by
  have hc : 0≤s.c := by linarith [s.low]
  have hη := (attenuation_range s).1
  induction plan with
  | terminal => simp only [RoleTree.cost,pow_zero,mul_one]; exact sub_nonpos.mpr (by simpa using mul_le_mul_of_nonneg_left ha.2 hc)
  | empty t => simp only [RoleTree.cost,mul_zero,zero_sub,neg_nonpos]; exact mul_nonneg hc (pow_nonneg hη _)
  | @branch t a r l h il ih =>
    have hw := wait_factor r
    have ht := tour_factor r
    have leftFactor := mul_nonneg s.pos hw.1
    have rightFactor := mul_nonneg s.qpos ht.1
    have rem := (le_max_left 0 (a-r.u)).trans r.remaining.1
    have hl := mul_le_mul_of_nonneg_left (il ⟨rem,r.remaining.2.trans ha.2⟩) leftFactor
    have hh := mul_le_mul_of_nonneg_left (ih ha) rightFactor
    have contraction : s.p*(r.afterWait/a)+s.q*(r.u*Real.exp (-r.u))≤attenuation s := by
      have h₁ := mul_le_mul_of_nonneg_left hw.2 s.pos
      have h₂ := mul_le_mul_of_nonneg_left ht.2 s.qpos
      dsimp [attenuation]; linarith only [h₁,h₂]
    have err := mul_le_mul_of_nonneg_right contraction (mul_nonneg hc (pow_nonneg hη t))
    have pot := arbitrary_order_bellman s r.prior r.toured r.step_nonneg r.clock_total r.tourClock r.ordered r.visits
    have increase := mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [(le_max_left 0 (a-r.u))]) r.remaining.1) (div_nonneg (mul_nonneg hc s.pos) r.prior.1.le)
    dsimp [potentialAfter] at pot
    rw [RoleTree.cost,pow_succ]
    simp only [div_eq_mul_inv] at hl pot increase err ⊢
    nlinarith only [hl,hh,err,pot,increase]

/-- Uniformity allows a different role-contingent response for each horizon. -/
theorem adaptive_limit (plans : (t : ℕ)→RoleTree t 1) :
    ∀ ε : ℝ,0<ε → ∀ᶠ t in Filter.atTop,
      Rendezvous.awConstant-ε≤(plans t).cost classicalParameters := by
  let s := classicalParameters
  have hη := attenuation_range s
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hη.1 hη.2).const_mul s.c
  simp only [mul_zero] at hlim
  intro ε hε
  filter_upwards [hlim.eventually_lt_const hε] with t ht
  have hi := adaptive_response_lower s (plans t) (by norm_num)
  rw [parameters_optimal s]
  linarith only [hi,ht]

end
end RendezvousReply

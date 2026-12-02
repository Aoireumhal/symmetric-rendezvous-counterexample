module

public import Chain
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! The analytic boundary checks in the fixed-home unilateral Bellman
inequality. The full finite-physics to response-tree transfer is in the note. -/
public section
namespace RendezvousReply
open Set
noncomputable section

structure Jet where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

@[expose] def Jet.eval (P : Jet) (x : ℝ) :=
  P.a+P.b*x+P.c*x^2+(P.d+P.e*x+P.f*x^2)*Real.exp (-x)

@[expose] def Jet.next (P : Jet) : Jet :=
  ⟨P.b,2*P.c,0,P.e-P.d,2*P.f-P.e,-P.f⟩

private theorem quad_deriv (a b c x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a+b*s+c*s^2) (b+2*c*x) x := by
  have h := ((hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b)).add (((hasDerivAt_id x).pow 2).const_mul c)
  convert h using 1 <;> first | rfl | (dsimp; ring)

theorem Jet.der (P : Jet) (x : ℝ) : HasDerivAt P.eval (P.next.eval x) x := by
  have h := (quad_deriv P.a P.b P.c x).add ((quad_deriv P.d P.e P.f x).mul ((hasDerivAt_id x).neg.exp))
  convert h using 1 <;> first | rfl | (dsimp [Jet.eval,Jet.next]; ring)

private theorem Jet.cont (P : Jet) : Continuous P.eval := continuous_iff_continuousAt.2
  (fun x ↦ (P.der x).continuousAt)

private theorem secant (P : Jet) {a b : ℝ} (hab : a<b) :
    ∃ x∈Ioo a b,P.next.eval x=(P.eval b-P.eval a)/(b-a) :=
  exists_hasDerivAt_eq_slope P.eval P.next.eval hab P.cont.continuousOn (fun x _ ↦ P.der x)

/-- Hermite sign for the three nodes 0,1,1. -/
theorem triple_sign (P : Jet) (P₀ : P.eval 0=0) (P₁ : P.eval 1=0) (D₁ : P.next.eval 1=0)
    (pos : ∀ x∈Icc (0:ℝ) 1,0≤P.next.next.next.eval x) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    0≤P.eval u := by
  rcases hu.1.eq_or_lt with hx|hx
  · rw [←hx,P₀]
  rcases hu.2.eq_or_lt with hy|hy
  · rw [hy,P₁]
  by_contra! hn
  obtain ⟨a,ha,he⟩ := secant P hx
  obtain ⟨b,hb,hf⟩ := secant P hy
  rw [P₀,sub_zero,sub_zero] at he
  rw [P₁,zero_sub] at hf
  have har : P.next.eval a<0 := he.trans_lt (div_neg_of_neg_of_pos hn hx)
  have hbr : 0<P.next.eval b := hf.symm ▸ div_pos (neg_pos.mpr hn) (sub_pos.mpr hy)
  obtain ⟨v,hv,hg⟩ := secant P.next (ha.2.trans hb.1)
  obtain ⟨w,hw,hh⟩ := secant P.next hb.2
  have hv' : 0<P.next.next.eval v := hg.symm ▸ div_pos (sub_pos.mpr (har.trans hbr)) (sub_pos.mpr (ha.2.trans hb.1))
  have hw' : P.next.next.eval w<0 := by rw [hh,D₁,zero_sub]; exact div_neg_of_neg_of_pos (neg_neg_of_pos hbr) (sub_pos.mpr hb.2)
  obtain ⟨z,hz,hj⟩ := secant P.next.next (hv.2.trans hw.1)
  have hneg := div_neg_of_neg_of_pos (sub_neg.mpr (hw'.trans hv')) (sub_pos.mpr (hv.2.trans hw.1))
  exact (not_lt_of_ge (pos z ⟨(ha.1.trans (hv.1.trans hz.1)).le,(hz.2.trans hw.2).le⟩)) (hj.trans_lt hneg)

private theorem double_sign (P : Jet) (P₀ : P.eval 0=0) (P₁ : P.eval 1=0)
    (neg : ∀ x∈Icc (0:ℝ) 1,P.next.next.eval x≤0) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    0≤P.eval u := by
  have conc : ConcaveOn ℝ (Icc (0:ℝ) 1) P.eval := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (f':=P.next.eval) (f'':=P.next.next.eval) (convex_Icc ..) P.cont.continuousOn
    · intro x _; exact (P.der x).hasDerivWithinAt
    · intro x _; exact (P.next.der x).hasDerivWithinAt
    · intro x hx; exact neg x (interior_subset hx)
  have h := conc.2 (left_mem_Icc.mpr (zero_le_one : (0:ℝ)≤1)) (right_mem_Icc.mpr (zero_le_one : (0:ℝ)≤1))
    (sub_nonneg.mpr hu.2) hu.1 (show 1-u+u=1 by ring)
  simpa only [smul_eq_mul,P₀,P₁,mul_zero,mul_one,zero_add] using h

/-- Identities and wide rational ranges for the classical parameter pair. -/
structure Parameters where
  p : ℝ
  q : ℝ
  c : ℝ
  pq : p+q=1
  pos : 0≤p
  qpos : 0≤q
  low : 4/5≤c
  high : c≤17/20
  small : p≤3/10
  wait : p+q/2+c*p=c
  tour : p/2+q*(1-Real.exp (-1))+c*q*Real.exp (-1)=c

@[expose] def first (s : Parameters) : Jet :=
  ⟨s.p*(1+s.c)+s.q/2-s.c,-2*s.p*s.c+s.q,s.p*(s.c-1/2)-s.q/2,0,s.q*(s.c-1),0⟩

@[expose] def last (s : Parameters) : Jet :=
  ⟨s.p*(1+s.c)+s.q-s.c,s.p*(-1-2*s.c),s.p*(1/2+s.c),-s.q/2,s.q*s.c,-s.q/2⟩

@[expose] def diagonal (s : Parameters) : Jet :=
  ⟨s.q,s.p/2-s.c,0,-s.q/2,0,s.q*(s.c-1/2)⟩

theorem first_nonneg (s : Parameters) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) : 0≤(first s).eval u := by
  apply double_sign _ _ _ _ hu
  · simp [first,Jet.eval]; linarith only [s.wait]
  · simp [first,Jet.eval]; nlinarith only [s.tour]
  · intro x hx
    have h0 : 0≤Real.exp (-x) := (Real.exp_pos _).le
    have h1 : Real.exp (-x)≤1 := Real.exp_le_one_iff.2 (neg_nonpos.mpr hx.1)
    have hs : 0≤s.q*(1-s.c) := mul_nonneg s.qpos (by linarith [s.high])
    have he := mul_le_mul_of_nonneg_left (mul_le_mul (show 2-x≤2 by linarith [hx.1]) h1 h0 (by norm_num)) hs
    have hq : s.q≤1 := by linarith [s.pq,s.pos]
    have hsmall := mul_le_mul (show 1-s.c≤1/5 by linarith [s.low]) hq s.qpos (by norm_num)
    have hp := mul_le_mul s.high s.small s.pos (by norm_num)
    dsimp [first,Jet.next,Jet.eval]
    nlinarith only [he,hsmall,hp,s.pq]

theorem last_nonneg (s : Parameters) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) : 0≤(last s).eval u := by
  apply triple_sign _ _ _ _ _ hu
  · simp [last,Jet.eval]; linarith only [s.wait]
  · simp [last,Jet.eval]; nlinarith only [s.tour]
  · simp [last,Jet.eval,Jet.next]; ring
  · intro x hx
    have hh : 0≤7/2+3*s.c-(3+s.c)*x+x^2/2 := by
      nlinarith only [mul_nonneg (show 0≤3+s.c by linarith [s.low]) (sub_nonneg.mpr hx.2),s.low,sq_nonneg x]
    have he := mul_nonneg (mul_nonneg s.qpos (Real.exp_pos (-x)).le) hh
    dsimp [last,Jet.next,Jet.eval]; nlinarith only [he]
end
end RendezvousReply

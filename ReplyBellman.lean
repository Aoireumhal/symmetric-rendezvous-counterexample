module

public import BestReply
public import Mathlib.Analysis.Convex.Jensen
import all BestReply

/-! Fully quantified scalar Bellman bound for an arbitrary proportion of
candidate home locations and any one-round tour budget. -/
public section
namespace RendezvousReply
open Set
noncomputable section

private theorem concave_between (P : Jet) {l r x : ℝ} (hx : x∈Icc l r)
    (h₀ : 0≤P.eval l) (h₁ : 0≤P.eval r)
    (der : ∀ y∈Icc l r,P.next.next.eval y≤0) : 0≤P.eval x := by
  have h := hx.1.trans hx.2
  have conc : ConcaveOn ℝ (Icc l r) P.eval := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (f':=P.next.eval) (f'':=P.next.next.eval)
      (convex_Icc ..) P.cont.continuousOn
    · intro y _; exact (P.der y).hasDerivWithinAt
    · intro y _; exact (P.next.der y).hasDerivWithinAt
    · intro y hy; exact der y (interior_subset hy)
  exact (le_min h₀ h₁).trans (conc.min_le_of_mem_Icc (left_mem_Icc.2 h) (right_mem_Icc.2 h) hx)

private theorem diag_nonneg (s : Parameters) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) : 0≤(diagonal s).eval u := by
  let P := diagonal s
  have hder (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : P.next.eval x≤0 := by
    have eh := Real.exp_le_one_iff.2 (neg_nonpos.mpr hx.1)
    have hv : 2*x-x^2≤1 := by nlinarith only [sq_nonneg (1-x)]
    have hc : 0≤s.c-1/2 := by linarith [s.low]
    have he := mul_le_mul (show 1/2+(s.c-1/2)*(2*x-x^2)≤s.c by
        nlinarith only [mul_le_mul_of_nonneg_left hv hc]) eh (Real.exp_pos _).le (by linarith [s.low])
    have hq := mul_le_mul_of_nonneg_left he s.qpos
    have hsum : s.q=1-s.p := by linarith [s.pq]
    have hn := mul_nonneg s.pos hc
    dsimp [P,diagonal,Jet.next,Jet.eval]
    nlinarith only [hq,hn,congrArg (·*s.c) hsum]
  have hmono : AntitoneOn P.eval (Icc (0:ℝ) 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=P.next.eval) (convex_Icc ..) P.cont.continuousOn
    · intro x _; exact (P.der x).hasDerivWithinAt
    · intro x hx; exact hder x (interior_subset hx)
  have h1 : P.eval 1=0 := by dsimp [P,diagonal,Jet.eval]; nlinarith only [s.tour]
  simpa only [h1] using hmono hu (right_mem_Icc.2 zero_le_one) hu.2

private def diagAt (s : Parameters) (u : ℝ) (early : Bool) :=
  (diagonal s).eval u+(if early then (1-u)*(s.p-s.q*(1-u)*(1-Real.exp (-u))/2) else 0)

private theorem diag_all (s : Parameters) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) (early : Bool) : 0≤diagAt s u early := by
  have h := diag_nonneg s hu
  cases early with
  | false => simpa [diagAt] using h
  | true =>
    have e := Real.add_one_le_exp (-u)
    have hw : 0≤1-u := sub_nonneg.mpr hu.2
    have he := mul_le_mul_of_nonneg_left (show 1-Real.exp (-u)≤u by linarith only [e]) hw
    have hh : (1-u)*u≤1/4 := by nlinarith only [sq_nonneg (u-1/2)]
    have hp : s.q/8≤s.p := by
      have hs : s.p=s.q*(s.c-1/2) := by nlinarith only [s.wait,congrArg (s.c*·) s.pq]
      nlinarith only [hs,mul_nonneg s.qpos (show 0≤s.c-5/8 by linarith [s.low])]
    have hq := mul_le_mul_of_nonneg_left (he.trans hh) s.qpos
    simpa [diagAt] using add_nonneg h (mul_nonneg hw (show 0≤s.p-s.q*(1-u)*(1-Real.exp (-u))/2 by nlinarith only [hp,hq]))

private theorem ue {u : ℝ} (hu : u∈Icc (0:ℝ) 1) : u*Real.exp (-u)≤1/2 := by
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [Real.add_one_le_exp u,hu.2]

/-- Scale the Bellman gap by a on the region u≤a. -/
private def high (s : Parameters) (u z : ℝ) : Jet :=
  ⟨s.p*(-u^2/2-(1-u)*z)+s.c*s.p*u^2,
   s.p+ s.q*(1-u*Real.exp (-u)-(1-u)^2*Real.exp (-z)/2)-2*s.c*s.p*u,
   s.q*s.c*u*Real.exp (-u)+s.c*s.p-s.c,0,0,0⟩

/-- Bellman gap on the region a≤u. -/
private def low (s : Parameters) (u : ℝ) (early : Bool) : Jet :=
  ⟨s.q*(1-u*Real.exp (-u))+(if early then s.p*(1-u)-s.q*(1-u)^2/2 else 0),
   s.p/2+s.q*s.c*u*Real.exp (-u)-s.c,0,
   (if early then 0 else -s.q*(1-u)^2/2),0,0⟩

private theorem low_pos (s : Parameters) {u a : ℝ} (hu : u∈Icc (0:ℝ) 1) (ha : a∈Icc 0 u)
    (early : Bool) : 0≤(low s u early).eval a := by
  apply concave_between _ ha
  · have hw : (1-u)^2≤1 := by nlinarith only [mul_nonneg hu.1 (sub_nonneg.mpr hu.2),hu.1]
    have hq := mul_nonneg s.qpos (show 0≤1-u*Real.exp (-u)-(1-u)^2/2 by linarith only [ue hu,hw])
    have hp := mul_nonneg s.pos (sub_nonneg.mpr hu.2)
    cases early <;> (simp [low,Jet.eval]; nlinarith only [hq,hp])
  · convert diag_all s hu early using 1
    cases early <;> simp [low,Jet.eval,diagAt,diagonal] <;> ring
  · intro x _
    have hh := mul_nonneg (mul_nonneg s.qpos (sq_nonneg (1-u))) (Real.exp_pos (-x)).le
    cases early <;> simp [low,Jet.next,Jet.eval] <;> nlinarith only [hh]

private theorem high_pos (s : Parameters) {u a : ℝ} (hu : u∈Icc (0:ℝ) 1) (ha : a∈Icc u 1)
    (early : Bool) : 0≤(high s u (if early then 0 else u)).eval a := by
  apply concave_between _ ha
  · have h := mul_nonneg hu.1 (diag_all s hu early)
    convert h using 1
    cases early <;> simp [high,Jet.eval,diagAt,diagonal] <;> ring
  · cases early with
    | true =>
      convert first_nonneg s hu using 1
      simp [high,first,Jet.eval]; ring
    | false =>
      convert last_nonneg s hu using 1
      simp [high,last,Jet.eval]; ring
  · intro x _
    have hc : 0≤s.c := by linarith [s.low]
    have hq := mul_nonneg (mul_nonneg s.qpos hc) (show 0≤1-u*Real.exp (-u) by linarith only [ue hu])
    have hsum := congrArg (s.c*·) s.pq
    dsimp [high,Jet.next,Jet.eval]; nlinarith only [hq,hsum]

@[expose] def block (s : Parameters) (a u : ℝ) (early : Bool) :=
  let v:=min a u
  let z:=if early then 0 else v
  s.p*(v-v^2/(2*a)+(1-u)*(1-z/a))+
    s.q*(1+(s.c*a-1)*u*Real.exp (-u)-(1-u)^2*Real.exp (-z)/2)+
      s.c*s.p*(max 0 (a-u))^2/a

/-- The two-dimensional Bellman inequality for both optimal candidate
orderings. The parameters are explicit equilibrium identities and ranges. -/
theorem block_bound (s : Parameters) {a u : ℝ} (ha : a∈Ioc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1)
    (early : Bool) : s.c*a≤block s a u early := by
  rcases le_total a u with hh|hh
  · have h := low_pos s hu ⟨ha.1.le,hh⟩ early
    have eq : block s a u early-s.c*a=(low s u early).eval a := by
      cases early <;> simp [block,low,Jet.eval,min_eq_left hh,max_eq_left (sub_nonpos.mpr hh),ha.1.ne'] <;> field_simp [ha.1.ne'] <;> ring
    linarith only [h,eq]
  · have h := high_pos s hu ⟨hh,ha.2⟩ early
    have eq : a*(block s a u early-s.c*a)=(high s u (if early then 0 else u)).eval a := by
      cases early <;> simp [block,high,Jet.eval,min_eq_right hh,max_eq_right (sub_nonneg.mpr hh)] <;> field_simp [ha.1.ne'] <;> ring
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left ha.1).1 (eq.symm ▸ h))
end
end RendezvousReply

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Rational error estimates relating the heavy/light finite-board theorem to
an additive O(1/L) deterministic tail bound, with L³≤N<(L+1)³. -/
public section
namespace RendezvousScale

theorem loss {N K T s D m L p : ℝ} (hL : 1≤L) (hN : L^3≤N) (hK : 2≤K)
    (hs : 0≤s) (hsl : s≤64*L) (hc : K+s=N) (hhalf : N≤2*K)
    (hD₀ : 0≤D) (hD : D≤4*L^2) (hm₀ : 0≤m) (hm : m≤T) (hT : T≤4*N)
    (hp₀ : 0≤p) (hp : p≤1) :
    Real.exp (-T/N)*p-5000/L ≤
      max 0 (Real.exp (-m/K)-((1+2*D)/K+m/(K*(K-1)))) * (p-s^2/N) := by
  have lpos : 0<L := by linarith
  have kpos : 0<K := by linarith
  have k1 : 0<K-1 := by linarith
  have hL2 : L≤L^2 := by nlinarith [mul_nonneg lpos.le (sub_nonneg.mpr hL)]
  have hL3 : L^2≤L^3 := by nlinarith [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hL)]
  have npos : 0<N := by linarith
  let A := Real.exp (-T/N)
  let E := max 0 (Real.exp (-m/K)-((1+2*D)/K+m/(K*(K-1))))
  have apos : 0≤A := (Real.exp_pos _).le
  have amax : A≤1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) npos.le)
  have epos : 0≤E := le_max_left ..
  have emax : E≤1 := by
    apply max_le (by norm_num)
    have hh := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm₀) kpos.le)
    linarith [div_nonneg (show 0≤1+2*D by linarith) kpos.le,div_nonneg hm₀ (mul_nonneg kpos.le k1.le)]
  have edeg : (1+2*D)/K ≤ 18/L := by
    apply (div_le_div_iff₀ kpos lpos).2
    nlinarith only [mul_le_mul_of_nonneg_right hD lpos.le,hL2,hL3,hN,hhalf]
  have epair : m/(K*(K-1)) ≤ 32/L := by
    have hm' : m≤8*K := by linarith
    have hlk : L≤2*K := by linarith
    calc _ ≤ (8*K)/(K*(K-1)) := div_le_div_of_nonneg_right hm' (by positivity)
         _ = 8/(K-1) := by field_simp
         _ ≤ 16/K := (div_le_div_iff₀ k1 kpos).2 (by linarith)
         _ ≤ 32/L := (div_le_div_iff₀ kpos lpos).2 (by linarith)
  have ecoll : s^2/N ≤ 4096/L := by
    apply (div_le_div_iff₀ npos lpos).2
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hsl 2) lpos.le
    nlinarith only [hh,hN]
  let gap := T/K-T/N
  have hgap : gap=T*s/(N*K) := by
    dsimp [gap]; field_simp; nlinarith only [congrArg (T*·) hc]
  have eGap : 0≤gap := by rw [hgap]; exact div_nonneg (mul_nonneg (by linarith) hs) (by positivity)
  have eclock : gap≤512/L := by
    rw [hgap]
    calc _ ≤ (4*N)*s/(N*K) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hT hs) (by positivity)
         _ = 4*s/K := by field_simp
         _ ≤ 512/L := by
           apply (div_le_div_iff₀ kpos lpos).2
           nlinarith only [mul_le_mul_of_nonneg_right hsl lpos.le,hL3,hN,hhalf]
  have hcomp : A-gap ≤ Real.exp (-m/K) := by
    have hp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-gap)) apos
    have hh : Real.exp (-T/K) = A*Real.exp (-gap) := by
      rw [← Real.exp_add]; congr 1; dsimp [gap]; ring
    have hh' := mul_nonneg (sub_nonneg.mpr amax) eGap
    apply le_trans _ (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hm) kpos.le))
    rw [hh]; nlinarith only [hp,hh']
  have herr : A-E≤562/L := by
    have hh : Real.exp (-m/K)-((1+2*D)/K+m/(K*(K-1))) ≤ E := le_max_right ..
    simp only [div_eq_mul_inv] at eclock edeg epair hh hcomp ⊢
    linarith only [hh,hcomp,eclock,edeg,epair]
  have hprod := mul_le_mul_of_nonneg_right herr hp₀
  have hpen := mul_le_mul_of_nonneg_left ecoll epos
  have small1 := mul_le_mul_of_nonneg_left hp (show 0≤562/L by positivity)
  have small2 := mul_le_mul_of_nonneg_right emax (show 0≤4096/L by positivity)
  change A*p-5000/L ≤ E*(p-s^2/N)
  have pos : 0≤1/L := by positivity
  simp only [div_eq_mul_inv] at hprod hpen small1 small2 pos ⊢
  nlinarith only [hprod,hpen,small1,small2,pos]

end RendezvousScale

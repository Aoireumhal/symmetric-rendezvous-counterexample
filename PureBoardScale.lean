module
public import HeavyBoard

/-! Quantitative Poisson/stargate error for any fixed number of pure epochs.
The bound is valid for arbitrary numbers of previous matching rounds. -/
public section
namespace RendezvousStability
noncomputable section

private theorem exp_lip {x y : ℝ} (hx : 0≤x) (hy : 0≤y) {d : ℝ} (hd : 0≤d) (h : x≤y+d) :
    Real.exp (-y)-d≤Real.exp (-x) :=by
  have ey:=Real.exp_le_one_iff.2 (neg_nonpos.mpr hy)
  have t:=Real.add_one_le_exp (-d)
  have z:=mul_le_mul_of_nonneg_left t (Real.exp_pos (-y)).le
  have w:=mul_le_mul_of_nonneg_right ey hd
  have ex : Real.exp (-y)*Real.exp (-d)≤Real.exp (-x):=by rw [←Real.exp_add]; apply Real.exp_le_exp.2; linarith only [h]
  nlinarith only [z,w,ex]

/-- M remaining is N or N−1. Light graph has at most rateN+k+1 edges and
degree at most k+1. The heavy gate misses its ideal target by O(k/N). -/
theorem pure_board_scale {N M k rate D J G P : ℝ} (hn : 4≤N) (hm : N-1≤M) (hk : 0≤k) (kn : k+1≤N)
    (hD : 0≤D) (hDu : D≤k+1) (hJ : 0≤J) (hJu : J≤rate*N+k+1) (hl : 0≤rate) (hlu : rate≤k+1)
    (hp : 0≤P) (hpu : P≤1) (hg : P-(k+2)/N≤G) :
    Real.exp (-rate)*P-(20*(k+2))/N ≤
      max 0 (Real.exp (-J/M)-((1+2*D)/M+J/(M*(M-1))))*G :=by
  have np : 0<N:=by linarith
  have mp : 0<M:=by linarith
  have m1 : 0<M-1:=by linarith
  have half : N≤2*M:=by linarith
  have half1 : N≤2*(M-1):=by linarith
  have jm : J≤(k+2)*N :=by
    have z:=mul_le_mul_of_nonneg_right hlu np.le
    nlinarith only [z,hJu,kn]
  have degree : (1+2*D)/M≤(4*k+6)/N :=
    (div_le_div_iff₀ mp np).2 (by nlinarith only [mul_le_mul_of_nonneg_right hDu np.le,mul_le_mul_of_nonneg_left half (show 0≤1+2*(k+1) by linarith)])
  have pair : J/(M*(M-1))≤(4*(k+2))/N :=by
    have jM : J≤2*(k+2)*M:=jm.trans (by nlinarith only [mul_le_mul_of_nonneg_left half (show 0≤k+2 by linarith)])
    calc _ ≤ (2*(k+2)*M)/(M*(M-1)):=div_le_div_of_nonneg_right jM (by positivity)
         _ = (2*(k+2))/(M-1):=by field_simp
         _ ≤ _ :=(div_le_div_iff₀ m1 np).2 (by nlinarith only [mul_le_mul_of_nonneg_left half1 (show 0≤2*(k+2) by linarith)])
  let d:=(4*(k+1))/N
  have dp : 0≤d:=by dsimp [d]; positivity
  have jex : J/M≤rate+d :=by
    apply (div_le_iff₀ mp).2
    have ls:=mul_le_mul_of_nonneg_left hm hl
    have de : 2*(k+1)≤d*M:=by
      dsimp [d]; rw [div_mul_eq_mul_div,le_div_iff₀ np]
      nlinarith only [mul_le_mul_of_nonneg_left half (show 0≤2*(k+1) by linarith)]
    nlinarith only [hJu,ls,de,hlu]
  have ex:=exp_lip (div_nonneg hJ mp.le) hl dp jex
  let E:=max 0 (Real.exp (-J/M)-((1+2*D)/M+J/(M*(M-1))))
  have ep : 0≤E:=le_max_left ..
  have ub : E≤1:=by
    apply max_le (by norm_num)
    have e:=Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hJ) mp.le)
    linarith only [e,div_nonneg (show 0≤1+2*D by linarith) mp.le,div_nonneg hJ (mul_nonneg mp.le m1.le)]
  have ed : Real.exp (-rate)-(12*k+18)/N≤E:=by
    have u : Real.exp (-J/M)-((1+2*D)/M+J/(M*(M-1)))≤E:=le_max_right ..
    rw [← neg_div] at ex
    dsimp [d] at ex
    simp only [div_eq_mul_inv] at ex degree pair u ⊢
    nlinarith only [ex,degree,pair,u]
  have eP:=mul_le_mul_of_nonneg_right ed hp
  have PG:=mul_le_mul_of_nonneg_left hg ep
  have p1:=mul_le_mul_of_nonneg_left hpu (show 0≤(12*k+18)/N by positivity)
  have e1:=mul_le_mul_of_nonneg_right ub (show 0≤(k+2)/N by positivity)
  change Real.exp (-rate)*P-(20*(k+2))/N≤E*G
  have ik:=mul_nonneg hk (inv_nonneg.mpr np.le)
  have iN:=inv_nonneg.mpr np.le
  simp only [div_eq_mul_inv] at eP PG p1 e1 ⊢
  nlinarith only [eP,PG,p1,e1,ik,iN]

end
end RendezvousStability

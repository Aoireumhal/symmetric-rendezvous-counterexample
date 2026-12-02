module
public import CellArithmetic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Ring.GeomSum
@[expose] public section
namespace RendezvousCells
open Finset
noncomputable section

/-- Fraction x of the current slot has elapsed. At most one home-exclusion
factor decreases during a mixed slot. A double scan instead decays by exp(-x/3). -/
def profile (a b : Code) (j : ℕ) (x : ℝ) :=
  cellExp^(doubles a b j) *
  (((remaining a b j : ℝ) - (if fresh a b j then x else 0))/3) *
  (((remaining b a j : ℝ) - (if fresh b a j then x else 0))/3) *
  (if isDouble a b j then Real.exp (-x/3) else 1)

private theorem finite_states : ∀ (a b : Code) (j : Slot),
    doubles a b j.val + 1 < 10 ∧ remaining a b j.val ≤ 3 ∧
    remaining b a j.val ≤ 3 ∧
    (isDouble a b j.val = true → fresh a b j.val = false ∧ fresh b a j.val = false) ∧
    (fresh a b j.val = true → 0 < remaining a b j.val ∧ fresh b a j.val = false) ∧
    (fresh b a j.val = true → 0 < remaining b a j.val) := by decide +kernel

private theorem one_coefficient (k : ℕ) (hk : k<10) (c : ℤ) (z : ℝ) :
    (∑ d : Fin 10,((if d.val=k then c else 0 : ℤ):ℝ)*z^d.val)=(c:ℝ)*z^k := by
  let q : Fin 10 := ⟨k,hk⟩
  have eq (d : Fin 10) : d.val=k ↔ d=q := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
  simp only [eq,apply_ite,Int.cast_zero,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,q]

theorem endPair_formula (a b : Code) (z : ℝ) : endPair a b z =
    (remaining a b 9:ℝ)*(remaining b a 9:ℝ)*z^(doubles a b 9)/9 := by
  have cap : ∀ x y : Code, doubles x y 9<10 := by decide +kernel
  simp only [endPair,endCoeff,one_coefficient _ (cap _ _),Int.cast_mul,Int.cast_natCast]

theorem profile_end (a b : Code) : profile a b 9 0 = endPair a b cellExp := by
  rw [endPair_formula];simp [profile];ring

theorem slot_formula (a b : Code) (j : Slot) (z : ℝ) : slotArea a b j z =
    let u : ℝ := remaining a b j.val
    let v : ℝ := remaining b a j.val
    let d := doubles a b j.val
    if isDouble a b j.val then z^d*(1-z)*u*v/9
    else if fresh a b j.val then z^d*(2*u-1)*v/54
    else if fresh b a j.val then z^d*u*(2*v-1)/54
    else z^d*u*v/27 := by
  obtain ⟨hk,_⟩ := finite_states a b j
  have hk' : doubles a b j.val<10 := by omega
  dsimp only
  by_cases dd : isDouble a b j.val=true
  · simp only [slotArea,areaCoeff,dd,ite_true,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,
      one_coefficient _ hk,one_coefficient _ hk',Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,pow_succ]
    ring
  · by_cases f : fresh a b j.val=true <;> by_cases g : fresh b a j.val=true <;>
      simp only [slotArea,areaCoeff,dd,Bool.false_eq_true,ite_false,f,g,ite_true,ite_not,
        one_coefficient _ hk',Int.cast_mul,Int.cast_sub,Int.cast_ofNat,Int.cast_one,Int.cast_natCast] <;> ring

/-- The factor 3L+1 in the physical model makes the entire double-tour
left sum at most its limiting area. This follows from 1+h ≤ exp h. -/
theorem exponential_sum_upper (L : ℕ) (hp : 0<L) :
    (∑ k ∈ range L, Real.exp (-((k:ℝ)/L)/3)) ≤ (3*(L:ℝ)+1)*(1-cellExp) := by
  have lp : 0<(L:ℝ) := by exact_mod_cast hp
  let x : ℝ := 1/(3*L)
  let r := Real.exp (-x)
  have xp : 0<x := by dsimp [x];positivity
  have nz : (L:ℝ)≠0 := lp.ne'
  have exponent (k : ℕ) : Real.exp (-((k:ℝ)/L)/3) = r^k := by
    dsimp only [r,x];rw [←Real.exp_nat_mul];congr 1;ring
  have terminal : r^L=cellExp := by
    dsimp [r,x,cellExp];rw [←Real.exp_nat_mul];congr 1;field_simp
  have step : 1 ≤ (3*(L:ℝ)+1)*(1-r) := by
    have ex := Real.add_one_le_exp x
    have xeq : (3*(L:ℝ))*x=1 := by dsimp [x];field_simp
    have bound := mul_le_mul_of_nonneg_left ex (show 0≤3*(L:ℝ) by positivity)
    dsimp [r];rw [Real.exp_neg]
    apply (le_of_sub_nonneg ?_)
    field_simp
    nlinarith only [bound,xeq]
  simp_rw [exponent]
  have g := geom_sum_mul r L
  have sn : 0 ≤ ∑ k ∈ range L,r^k := sum_nonneg (fun i _ => pow_nonneg (Real.exp_pos _).le i)
  have bound := mul_le_mul_of_nonneg_left step sn
  rw [←terminal]
  nlinarith only [bound,congrArg (fun t : ℝ => (3*(L:ℝ)+1)*t) g]

private theorem linear_sum (L : ℕ) (hp : 0<L) (u A : ℝ) (hu : 0≤u) (ha : 0≤A) (cap : A≤1) :
    (∑ k ∈ range L, A*(u-(k:ℝ)/L)) ≤ (3*L+1)*A*(2*u-1)/6 + 1 := by
  have lp : 0<(L:ℝ) := by exact_mod_cast hp
  have sumNat := sum_range_id_mul_two L
  have cast : (∑ k ∈ range L,(k:ℝ))*2=(L:ℝ)*(L-1) := by
    have v := congrArg (fun n : ℕ => (n:ℝ)) sumNat
    push_cast [Nat.cast_sub (show 1≤L from hp)] at v
    exact v
  have sumFractions : (∑ k ∈ range L, (k:ℝ)/L)=((L:ℝ)-1)/2 := by
    rw [←Finset.sum_div]
    apply (div_eq_iff lp.ne').2
    linarith [cast]
  rw [←Finset.mul_sum,sum_sub_distrib,sumFractions,sum_const,card_range,nsmul_eq_mul]
  nlinarith only [cap,ha,mul_nonneg ha hu]

/-- A finite error bound for each discrete slot, uniform over the two plans.
The error is at most one unnormalized time step. -/
theorem slot_sum_upper (a b : Code) (j : Slot) (L : ℕ) (hp : 0<L) :
    (∑ k ∈ range L,profile a b j.val ((k:ℝ)/L)) ≤
      (3*(L:ℝ)+1)*slotArea a b j cellExp+1 := by
  obtain ⟨_,ua,ub,iffD,fa,fb⟩ := finite_states a b j
  let u : ℝ := remaining a b j.val
  let v : ℝ := remaining b a j.val
  let z := cellExp^(doubles a b j.val)
  have zu : z≤1 := pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by norm_num))
  have zp : 0≤z := pow_nonneg (Real.exp_pos _).le _
  have up : 0≤u := Nat.cast_nonneg _
  have vp : 0≤v := Nat.cast_nonneg _
  have uc : u≤3 := by dsimp [u];exact_mod_cast ua
  have vc : v≤3 := by dsimp [v];exact_mod_cast ub
  have cz (x : ℝ) (h : 0≤x) (h' : x≤3) : z*x/9 ≤ 1 := by
    have m := mul_le_mul_of_nonneg_right zu h
    linarith only [m,h']
  by_cases dd : isDouble a b j.val=true
  · obtain ⟨ff,gg⟩ := iffD dd
    have eq (k : ℕ) : profile a b j.val ((k:ℝ)/L) =
        (z*u*v/9)*Real.exp (-((k:ℝ)/L)/3) := by simp [profile,ff,gg,dd,z,u,v];ring
    simp_rw [eq]
    rw [←mul_sum,slot_formula]
    simp only [dd,ite_true]
    have t := mul_le_mul_of_nonneg_left (exponential_sum_upper L hp) (show 0≤z*u*v/9 by positivity)
    change _ ≤ (3*(L:ℝ)+1)*(z*(1-cellExp)*u*v/9)+1
    linarith only [t]
  · by_cases f : fresh a b j.val=true
    · have g := (fa f).2
      have eq (k : ℕ) : profile a b j.val ((k:ℝ)/L) =
          (z*v/9)*(u-(k:ℝ)/L) := by simp [profile,f,g,dd,z,u,v];ring
      simp_rw [eq]
      rw [slot_formula]
      simp only [dd,ite_false,f,ite_true]
      have h:=linear_sum L hp u (z*v/9) up (by positivity) (cz v vp vc)
      change _ ≤ (3*(L:ℝ)+1)*(z*(2*u-1)*v/54)+1
      linarith only [h]
    · by_cases g : fresh b a j.val=true
      · have eq (k : ℕ) : profile a b j.val ((k:ℝ)/L) =
            (z*u/9)*(v-(k:ℝ)/L) := by simp [profile,f,g,dd,z,u,v];ring
        simp_rw [eq]
        rw [slot_formula]
        simp only [dd,ite_false,f,g,ite_true]
        have h:=linear_sum L hp v (z*u/9) vp (by positivity) (cz u up uc)
        change _ ≤ (3*(L:ℝ)+1)*(z*u*(2*v-1)/54)+1
        linarith only [h]
      · have eq (k : ℕ) : profile a b j.val ((k:ℝ)/L) = z*u*v/9 := by
          simp [profile,f,g,dd,z,u,v];ring
        simp_rw [eq]
        rw [sum_const,card_range,nsmul_eq_mul,slot_formula]
        simp only [dd,f,g,ite_false]
        change _ ≤ (3*(L:ℝ)+1)*(z*u*v/27)+1
        nlinarith only [mul_nonneg (mul_nonneg zp up) vp]

end
end RendezvousCells

module

public import Sparse
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Finite probability generating functions for permutation-hit couplings. -/
public section
namespace RendezvousCoupling
open Finset Set

/-- A finite generating polynomial satisfies the Poisson zero-hit estimate
if its first derivative approximates the Poisson differential equation. -/
theorem zero_hit_ode {rate δ : ℝ} {G d : ℝ → ℝ} (_hl : 0≤rate) (hδ : 0≤δ)
    (hG : ∀ z, HasDerivAt G (d z) z) (h₁ : G 1=1)
    (hdef : ∀ z∈Set.Icc (0:ℝ) 1, |d z-rate*G z| ≤ rate*δ) :
    |G 0-Real.exp (-rate)| ≤ δ := by
  let f := fun a z ↦ Real.exp (-rate*z)*(G z+a)
  have hd (a z : ℝ) : HasDerivAt (f a) (Real.exp (-rate*z)*(d z-rate*(G z+a))) z := by
    have h₁ := (((hasDerivAt_id z).const_mul (-rate)).exp).mul ((hG z).add_const a)
    change HasDerivAt ((fun x ↦ Real.exp (-rate*x))*(fun x ↦ G x+a)) _ z
    change HasDerivAt ((fun x ↦ Real.exp (-rate*x))*(fun x ↦ G x+a))
      (Real.exp (-rate*z)*(-rate*1)*(G z+a)+Real.exp (-rate*z)*d z) z at h₁
    convert h₁ using 1; ring
  have hdiff (a : ℝ) : Differentiable ℝ (f a) := fun z ↦ (hd a z).differentiableAt
  have hdec : AntitoneOn (f δ) (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) (hdiff _).continuous.continuousOn (hdiff _).differentiableOn
    intro z hz; rw [(hd δ z).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    have hh := (abs_le.mp (hdef z (interior_subset hz))).2
    linarith only [hh]
  have hinc : MonotoneOn (f (-δ)) (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) (hdiff _).continuous.continuousOn (hdiff _).differentiableOn
    intro z hz; rw [(hd (-δ) z).deriv]
    apply mul_nonneg (Real.exp_pos _).le
    have hh := (abs_le.mp (hdef z (interior_subset hz))).1
    linarith only [hh]
  have hmin := hdec (by norm_num : (0:ℝ)∈Set.Icc 0 1) (by norm_num : (1:ℝ)∈Set.Icc 0 1) zero_le_one
  have hmax := hinc (by norm_num : (0:ℝ)∈Set.Icc 0 1) (by norm_num : (1:ℝ)∈Set.Icc 0 1) zero_le_one
  simp [f,h₁] at hmin hmax
  rw [abs_le]; constructor <;> nlinarith [mul_nonneg (Real.exp_pos (-rate)).le hδ]

private theorem power_diff (z : ℝ) (hz₀ : 0≤z) (hz₁ : z≤1) (a b : ℕ) :
    |z^a-z^b| ≤ |(a:ℝ)-(b:ℝ)| := by
  by_cases h : a=b
  · simp [h]
  · have h₁ : |z^a-z^b|≤1 := abs_le.mpr
        ⟨by linarith [pow_nonneg hz₀ a,(show z^b≤1 from pow_le_one₀ hz₀ hz₁)],
         by linarith [pow_nonneg hz₀ b,(show z^a≤1 from pow_le_one₀ hz₀ hz₁)]⟩
    apply h₁.trans
    rcases lt_or_gt_of_ne h with hab | hab
    · rw [abs_of_nonpos (by exact_mod_cast (sub_nonpos.mpr (by exact_mod_cast hab.le) : (a:ℝ)-(b:ℝ)≤0))]
      have : (a:ℝ)+1≤b := by exact_mod_cast (Nat.succ_le_of_lt hab)
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hab.le))]
      have : (b:ℝ)+1≤a := by exact_mod_cast (Nat.succ_le_of_lt hab)
      linarith

/-- All expectations here are finite sums on an actual common coupling space.
`Y` is the forced-hit count minus one. The identity is the size-bias identity. -/
theorem finite_zero_hit {α : Type*} [Fintype α] (w : α → ℝ) (X Y : α → ℕ)
    (hw : ∑ i, w i=1) (hwp : ∀ i, 0≤w i) {rate δ : ℝ} (hl : 0≤rate) (hδ : 0≤δ)
    (dist : ∑ i, w i*|(X i:ℝ)-(Y i:ℝ)| ≤ δ)
    (biased : ∀ z∈Set.Icc (0:ℝ) 1, (∑ i, w i*(X i:ℝ)*z^(X i-1)) = rate*(∑ i, w i*z^(Y i))) :
    |(∑ i, if X i=0 then w i else 0)-Real.exp (-rate)| ≤ δ := by
  let G := fun z : ℝ ↦ ∑ i, w i*z^(X i)
  let d := fun z : ℝ ↦ ∑ i, w i*(X i:ℝ)*z^(X i-1)
  have hd (z : ℝ) : HasDerivAt G (d z) z := by
    unfold G d; apply HasDerivAt.fun_sum; intro i _
    convert (hasDerivAt_pow (X i) z).const_mul (w i) using 1; ring
  have h₁ : G 1=1 := by simpa [G] using hw
  have he (z : ℝ) (hz : z∈Set.Icc (0:ℝ) 1) : |d z-rate*G z|≤rate*δ := by
    simp only [d,G,biased z hz,← mul_sub,abs_mul,abs_of_nonneg hl]
    apply mul_le_mul_of_nonneg_left _ hl
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans _ dist; apply sum_le_sum; intro i _
    rw [← mul_sub,abs_mul,abs_of_nonneg (hwp i)]
    exact mul_le_mul_of_nonneg_left (by simpa only [abs_sub_comm (z^(X i)) (z^(Y i))] using power_diff _ hz.1 hz.2 (X i) (Y i)) (hwp i)
  have h := zero_hit_ode hl hδ hd h₁ he
  have h₀ : G 0 = ∑ i, if X i=0 then w i else 0 := by
    apply sum_congr rfl; intro i _; by_cases hx : X i=0 <;> simp [hx]
  rwa [h₀] at h

/-- Force the prescribed value at j using one exchange of matched targets. -/
@[expose] def force {M : ℕ} (i j : Fin M) (π : Equiv.Perm (Fin M)) :=
  (Equiv.swap j (π.symm i)).trans π

theorem force_at {M : ℕ} (i j : Fin M) (π : Equiv.Perm (Fin M)) : force i j π j=i := by
  simp [force]

/-- The old preimage of i and the forced permutation reconstruct π.
In particular each possible forced permutation has exactly M preimages. -/
noncomputable def forceEquiv {M : ℕ} (i j : Fin M) :
    Equiv.Perm (Fin M) ≃ Fin M × {σ : Equiv.Perm (Fin M) // σ j=i} where
  toFun π := (π.symm i,⟨force i j π,force_at i j π⟩)
  invFun q := (Equiv.swap j q.1).trans q.2.val
  left_inv π := by apply Equiv.ext; intro x; simp [force]
  right_inv q := by
    obtain ⟨u,σ,hσ⟩ := q
    have he : ((Equiv.swap j u).trans σ).symm i=u := by
      rw [← hσ]; simp
    apply Prod.ext he
    apply Subtype.ext; apply Equiv.ext; intro x
    simp [force,← hσ]

theorem forced_average {M : ℕ} (i j : Fin M) (f : Equiv.Perm (Fin M) → ℝ) :
    (∑ π, f (force i j π)) = (M:ℝ)* ∑ σ : {σ : Equiv.Perm (Fin M) // σ j=i}, f σ.val := by
  let e := forceEquiv i j
  have h := e.sum_comp (fun q ↦ f q.2.val)
  change (∑ π, f (force i j π)) = _ at h
  rw [h,Fintype.sum_prod_type]; simp

/-- Exact, unnormalized size-bias identity for the forbidden board.
Dividing by M! and |S| gives E[Wf(π)] = (|S|/M)E[f(π forced at a random edge)]. -/
theorem board_bias {M : ℕ} (S : Finset (RendezvousSparse.Edge M))
    (f : Equiv.Perm (Fin M) → ℝ) :
    (M:ℝ)*(∑ π : Equiv.Perm (Fin M), (RendezvousSparse.hits S π:ℝ)*f π) =
      ∑ e ∈ S, ∑ π : Equiv.Perm (Fin M), f (force e.1 e.2 π) := by
  classical
  have count (π : Equiv.Perm (Fin M)) : (RendezvousSparse.hits S π:ℝ)*f π =
      ∑ e ∈ S, if π e.2=e.1 then f π else 0 := by
    rw [← sum_filter]; simp [RendezvousSparse.hits,eq_comm]
  simp_rw [count]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl; intro e _
  rw [forced_average]
  congr 1
  rw [← sum_filter]; exact sum_subtype _ (by simp) _

/-- Exact bound for a physical forbidden board in terms of its one-exchange error. -/
theorem board_zero_from_exchange {M : ℕ} (hM : 0<M) (S : Finset (RendezvousSparse.Edge M))
    (hS : 0<S.card) :
    let F := (M.factorial:ℝ)
    let X := fun (π : Equiv.Perm (Fin M)) ↦ RendezvousSparse.hits S π
    let Y := fun (e : S) (π : Equiv.Perm (Fin M)) ↦ X (force e.val.1 e.val.2 π)-1
    |(∑ π, if X π=0 then (1:ℝ) else 0)/F - Real.exp (-(S.card:ℝ)/M)| ≤
      (∑ e : S, ∑ π, |(X π:ℝ)-(Y e π:ℝ)|)/((S.card:ℝ)*F) := by
  classical
  let P := Equiv.Perm (Fin M)
  let F : ℝ := M.factorial
  let m : ℝ := S.card
  let w : ℝ := 1/(m*F)
  let X := fun (π : P) ↦ RendezvousSparse.hits S π
  let Y := fun (e : S) (π : P) ↦ X (force e.val.1 e.val.2 π)-1
  let err : ℝ := (∑ e : S, ∑ π, |(X π:ℝ)-(Y e π:ℝ)|)/(m*F)
  let miss : ℝ := ∑ π, if X π=0 then (1:ℝ) else 0
  have hmp : 0<m := by dsimp [m]; exact_mod_cast hS
  have hFp : 0<F := by dsimp [F]; positivity
  have hMr : (0:ℝ)<M := by exact_mod_cast hM
  have cp : (Fintype.card P:ℝ)=F := by simp [P,F,Fintype.card_perm]
  have hw : 0≤w := by dsimp [w]; positivity
  have same (g : P → ℝ) : (∑ ω : S × P, w * g ω.2) = (∑ π, g π)/F := by
    rw [Fintype.sum_prod_type]; simp only [← mul_sum,sum_const,nsmul_eq_mul]
    dsimp [w]; field_simp; simp [m]
  have diff (g : S → P → ℝ) : (∑ ω : S × P, w*g ω.1 ω.2) =
      (∑ e : S, ∑ π, g e π)/(m*F) := by
    rw [Fintype.sum_prod_type]; simp only [← mul_sum]; dsimp [w]; ring
  have hw₁ : ∑ _ω : S × P, w = 1 := by
    simpa [cp,hFp.ne'] using same (fun _ ↦ (1:ℝ))
  have herr : 0≤err := by dsimp [err]; positivity
  have hh := finite_zero_hit (fun _ω : S × P ↦ w) (fun ω ↦ X ω.2) (fun ω ↦ Y ω.1 ω.2)
    hw₁ (fun _ ↦ hw) (div_nonneg hmp.le hMr.le) herr
    (le_of_eq (diff (fun e π ↦ |(X π:ℝ)-(Y e π:ℝ)|)))
  have bias (z : ℝ) (_ : z∈Set.Icc 0 1) :
      (∑ ω : S × P, w*(X ω.2:ℝ)*z^(X ω.2-1)) =
      m/(M:ℝ)*(∑ ω : S × P, w*z^(Y ω.1 ω.2)) := by
    simp_rw [mul_assoc]
    rw [same (fun π ↦ (X π:ℝ)*z^(X π-1)),diff (fun e π ↦ z^(Y e π))]
    let g := fun π : P ↦ z^(X π-1)
    have hf := board_bias S g
    rw [← sum_attach S (fun e ↦ ∑ π, g (force e.1 e.2 π))] at hf
    change (M:ℝ)*(∑ π, (X π:ℝ)*z^(X π-1)) = ∑ e : S, ∑ π, z^(Y e π) at hf
    rw [← hf]; field_simp
  have bound := hh bias
  have zero : (∑ ω : S × P, if X ω.2=0 then w else 0) = miss/F := by
    calc _ = ∑ ω : S × P, w*(if X ω.2=0 then 1 else 0) := by
           apply sum_congr rfl; intro ω _; by_cases h : X ω.2=0 <;> simp [h]
         _ = _ := same (fun π ↦ if X π=0 then 1 else 0)
  rw [zero] at bound
  simpa only [neg_div] using bound

end RendezvousCoupling

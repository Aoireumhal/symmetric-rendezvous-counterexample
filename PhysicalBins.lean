module

public import CompleteLower

/-! From the deterministic-schedule bound of Dani et al. to uniform tail
bounds on the full prefix-based rendezvous game. -/
public section
namespace Rendezvous
noncomputable section
open scoped ENNReal BigOperators
open Finset Filter RendezvousTail RendezvousBins

/-- A wait is a visit to a label occurring more than N^(2/3) times (Dani,
Hayes, Moore, Russell, Definition 4). Cubes avoid real-power rounding. -/
@[expose] def waitBit {n T : ℕ} (i : Fin T) (x : Prefix n T) : ℕ :=
  if (n+2)^2 < ((univ.filter (fun j ↦ x j=x i)).card)^3 then 1 else 0

@[expose] def waitMass {n T : ℕ} (x : Prefix n T) : ℕ := ∑ i, waitBit i x

private theorem waitMass_le {n T : ℕ} (x : Prefix n T) : waitMass x ≤ T := by
  have : ∀ i : Fin T, waitBit i x ≤ 1 := by intro i; unfold waitBit; split <;> omega
  exact (sum_le_sum (fun i _ ↦ this i)).trans_eq (by simp)

private def binId {n T : ℕ} (L : ℕ) (hL : 0<L) (x : Prefix n T) : Fin L :=
  ⟨waitMass x * L/(T+1), (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ T)).2
    ((Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le (waitMass_le x)) hL).trans_eq (Nat.mul_comm ..))⟩

private theorem bin_diameter {n T L : ℕ} (hL : 0<L) {x y : Prefix n T}
    (h : binId L hL x = binId L hL y) :
    |(waitMass x:ℝ)-(waitMass y:ℝ)| ≤ (T:ℝ)/L := by
  have he : waitMass x*L/(T+1) = waitMass y*L/(T+1) := congrArg Fin.val h
  have bound (a b : ℕ) (hab : a*L/(T+1)=b*L/(T+1)) : a*L ≤ b*L+T := by
    have hlo := Nat.div_mul_le_self (b*L) (T+1)
    have hhi := Nat.lt_mul_div_succ (a*L) (Nat.zero_lt_succ T)
    rw [hab,Nat.mul_comm (T+1),Nat.add_mul] at hhi
    omega
  have h₁ : (waitMass x:ℝ)*L ≤ (waitMass y:ℝ)*L+T := by exact_mod_cast bound _ _ he
  have h₂ : (waitMass y:ℝ)*L ≤ (waitMass x:ℝ)*L+T := by exact_mod_cast bound _ _ he.symm
  rw [abs_le]; constructor
  · rw [neg_le, le_div_iff₀ (by exact_mod_cast hL : (0:ℝ)<L)]
    linarith only [h₂]
  · rw [le_div_iff₀ (by exact_mod_cast hL : (0:ℝ)<L)]
    linarith only [h₁]

@[expose] def bitReal {n T : ℕ} (i : Fin T) (x : Prefix n T) : ℝ := waitBit i x

@[expose] def kernel {n T : ℕ} (x y : Prefix n T) : ℝ :=
  max 0 (1-mixed (n+2:ℕ) bitReal x y)*max 0 (1-mixed (n+2:ℕ) bitReal y x)

private theorem kernel_pos {n T : ℕ} (x y : Prefix n T) : 0≤ kernel x y :=
  mul_nonneg (le_max_left ..) (le_max_left ..)

private theorem fiber_bound {n T L : ℕ} (hL : 0<L) (ht : (T:ℝ)/(n+2:ℕ)≤4)
    (S : Strategy n) (i : Fin L) :
    let m := ∑ x : {x : Prefix n T // binId L hL x=i}, S.mass T x.val
    m^2*max 0 ((1-(T:ℝ)/(n+2:ℕ)/4)^2-((T:ℝ)/(n+2:ℕ)/L)^2/4) ≤
    ∑ x : {x : Prefix n T // binId L hL x=i},
      ∑ y : {y : Prefix n T // binId L hL y=i}, S.mass T x.val * S.mass T y.val * kernel x.val y.val := by
  classical
  let F := {x : Prefix n T // binId L hL x = i}
  let m : ℝ := ∑ x : F, S.mass T x.val
  let w := fun x : F ↦ S.mass T x.val/m
  let v := fun j (x : F) ↦ bitReal j x.val
  have hn : 0 < ((n+2:ℕ):ℝ) := by positivity
  let k := fun x y : F ↦ kernel x.val y.val
  let t : ℝ := (T:ℝ)/(n+2:ℕ)
  let a := (1-t/4)^2-(t/L)^2/4
  change m^2*max 0 a ≤ pairMean (fun x : F ↦ S.mass T x.val) k
  have hk : 0≤pairMean (fun x : F ↦ S.mass T x.val) k :=
    sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ mul_nonneg (mul_nonneg (S.nonneg ..) (S.nonneg ..)) (kernel_pos ..)
  have hm₀ : 0≤m := sum_nonneg fun _ _ ↦ S.nonneg ..
  rcases hm₀.eq_or_lt with hm | hm
  · simp [← hm,hk]
  · have hsum : ∑ x, w x = 1 := by
      simp only [w,div_eq_mul_inv,← sum_mul]
      change m*m⁻¹=1; exact mul_inv_cancel₀ hm.ne'
    have hwp : ∀ x, 0≤w x := fun x ↦ div_nonneg (S.nonneg ..) hm.le
    have diam : ∀ x y : F, |mixed (n+2:ℕ) v x y-mixed (n+2:ℕ) v y x|≤t/L := by
      intro x y
      rw [mixed_difference,abs_div,abs_of_pos hn]
      have he : (∑ j, v j x)-(∑ j, v j y) = (waitMass x.val:ℝ)-(waitMass y.val:ℝ) := by
        simp [v,bitReal,waitMass]
      rw [he]
      have hd := div_le_div_of_nonneg_right (bin_diameter hL (x.property.trans y.property.symm)) hn.le
      simpa [t,div_right_comm] using hd
    have hh := within_bin hn ht v w hsum hwp diam
    change a ≤ pairMean w k at hh
    have hm1 (x : F) : m*w x = S.mass T x.val := by dsimp [w]; field_simp
    have norm : m^2*pairMean w k = pairMean (fun x : F ↦ S.mass T x.val) k := by
      unfold pairMean; simp_rw [mul_sum]
      apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
      rw [← hm1 x,← hm1 y]; ring
    rcases le_total a 0 with ha | ha
    · simpa [max_eq_left ha] using hk
    · rw [max_eq_right ha,← norm]
      exact mul_le_mul_of_nonneg_left hh (sq_nonneg m)

private theorem partition_lemma {α : Type*} [Fintype α] {L : ℕ} (hL : 0<L)
    (w : α → ℝ) (hw : ∑ x, w x = 1) (hwp : ∀ x, 0≤w x)
    (b : α → Fin L) (k : α → α → ℝ) (hk : ∀ x y, 0≤k x y)
    (a : ℝ) (ha : 0≤a)
    (localEstimate : ∀ i : Fin L, (∑ x : {x // b x=i}, w x.val)^2*a ≤
      ∑ x : {x // b x=i}, ∑ y : {y // b y=i}, w x.val*w y.val*k x.val y.val) :
    (1/(L:ℝ))*a ≤ pairMean w k := by
  classical
  let mass := fun i : Fin L ↦ ∑ x : {x // b x=i}, w x.val
  have hm : ∑ i, mass i=1 := (Fintype.sum_fiberwise b w).trans hw
  let g := fun x y ↦ w x*w y*k x y
  have nonneg (x y : α) : 0≤g x y := mul_nonneg (mul_nonneg (hwp x) (hwp y)) (hk x y)
  have rest (i : Fin L) (x : α) : (∑ y : {y // b y=i}, g x y.val) ≤ ∑ y, g x y := by
    let c := fun j : Fin L ↦ ∑ y : {y // b y=j}, g x y.val
    have hc (j : Fin L) : 0≤c j := sum_nonneg fun y _ ↦ nonneg x y.val
    have hh : c i ≤ ∑ j, c j := single_le_sum (fun j _ ↦ hc j) (mem_univ i)
    exact hh.trans_eq (Fintype.sum_fiberwise b (g x))
  calc _ ≤ (∑ i, (mass i)^2)*a := mul_le_mul_of_nonneg_right (same_bin hL mass hm) ha
       _ = ∑ i, (mass i)^2*a := sum_mul ..
       _ ≤ ∑ i, ∑ x : {x // b x=i}, ∑ y : {y // b y=i}, g x.val y.val :=
         sum_le_sum fun i _ ↦ localEstimate i
       _ ≤ ∑ i, ∑ x : {x // b x=i}, ∑ y, g x.val y :=
         sum_le_sum fun i _ ↦ sum_le_sum fun x _ ↦ rest i x.val
       _ = _ := Fintype.sum_fiberwise b (fun x ↦ ∑ y, g x y)

theorem all_bins {n T L : ℕ} (hL : 0<L) (ht : (T:ℝ)/(n+2:ℕ)≤4) (S : Strategy n) :
    (1/(L:ℝ))*max 0 ((1-(T:ℝ)/(n+2:ℕ)/4)^2-((T:ℝ)/(n+2:ℕ)/L)^2/4) ≤
      pairMean (S.mass T) kernel := by
  let a := max 0 ((1-(T:ℝ)/(n+2:ℕ)/4)^2-((T:ℝ)/(n+2:ℕ)/L)^2/4)
  let b : Prefix n T → Fin L := binId L hL
  apply partition_lemma hL (S.mass T) (S.total T) (S.nonneg T) b kernel (@kernel_pos n T) a (le_max_left ..)
  exact fun i ↦ fiber_bound hL ht S i

/-- The published deterministic-schedule probability estimate (Dani et al.,
Lemma 2), weakened by replacing the number of two-wander steps by T. -/
@[expose] def DaniDeterministic : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, ∀ T : ℕ, T≤4*(n+2) →
    ∀ x y : Prefix n T, Real.exp (-((T:ℝ)/(n+2:ℕ)))*kernel x y-ε ≤
      prob (fun π : Renaming n ↦ ∀ i, x i ≠ π (y i))

private theorem average_deterministic {n T : ℕ} (ε : ℝ) (S : Strategy n)
    (hd : ∀ x y : Prefix n T, Real.exp (-((T:ℝ)/(n+2:ℕ)))*kernel x y-ε ≤
      prob (fun π : Renaming n ↦ ∀ i, x i ≠ π (y i))) :
    Real.exp (-((T:ℝ)/(n+2:ℕ)))*pairMean (S.mass T) kernel-ε ≤ survival S T := by
  let e := Real.exp (-((T:ℝ)/(n+2:ℕ)))
  have h := pair_le (S.mass T) (S.nonneg T) (fun x y ↦
    (show -ε+e*kernel x y ≤ prob (fun π : Renaming n ↦ ∀ i, x i ≠ π (y i)) by
      linarith only [hd x y]))
  rw [linearity _ _ _ _ (S.total T)] at h
  change e*pairMean (S.mass T) kernel-ε ≤ pairMean (S.mass T)
    (fun x y ↦ prob (fun π : Renaming n ↦ ∀ i, x i ≠ π (y i)))
  linarith only [h]

private theorem shape_mono {s t L : ℝ} (hs : 0≤s) (hst : s≤t) (ht : t≤4) (hL : 0<L) :
    max 0 ((1-t/4)^2-t^2/(4*L^2)) ≤ max 0 ((1-s/4)^2-(s/L)^2/4) := by
  apply max_le_max_left
  have hA := pow_le_pow_left₀ (show 0≤1-t/4 by linarith)
    (show 1-t/4≤1-s/4 by linarith) 2
  have hB := div_le_div_of_nonneg_right (pow_le_pow_left₀ hs hst 2) (show 0≤4*L^2 by positivity)
  have he : (s/L)^2/4 = s^2/(4*L^2) := by ring
  rw [he]; linarith only [hA,hB]

theorem binned_late_from_deterministic (hd : DaniDeterministic) : BinnedLate := by
  intro ε hε j L hL
  filter_upwards [hd ε hε] with n hn
  intro S
  let N := n+2
  let T := (65+j.val)*N/32
  let t : ℝ := lateTime j
  let s : ℝ := (T:ℝ)/N
  have hN : 0<N := by dsimp [N]; omega
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  have hLr : (0:ℝ)<L.val := by exact_mod_cast hL
  have ht : t≤4 := by
    have hj : (j.val:ℝ)<64 := by exact_mod_cast j.isLt
    have hj' : (j.val:ℝ)≤63 := by exact_mod_cast (show j.val≤63 by omega)
    dsimp [t,lateTime]; push_cast; linarith
  have hs : 0≤s := div_nonneg (Nat.cast_nonneg _) hNr.le
  have hst : s≤t := by
    have hdv : ((T:ℕ):ℝ) ≤ (((65+j.val)*N:ℕ):ℝ)/32 := Nat.cast_div_le
    rw [div_le_iff₀ hNr]; dsimp [t,lateTime]; push_cast at hdv ⊢; linarith
  have hT : T≤4*N := by
    have hav := (div_le_iff₀ hNr).1 (hst.trans ht)
    exact_mod_cast hav
  have hb := all_bins hL (hst.trans ht) S
  have hsurv := average_deterministic ε S (hn T hT)
  let shape := fun u : ℝ ↦ max 0 ((1-u/4)^2-(u/(L.val:ℝ))^2/4)
  have hshape := shape_mono hs hst ht hLr
  have hshape0 : (0:ℝ)≤max 0 ((1-t/4)^2-t^2/(4*(L.val:ℝ)^2)) := le_max_left ..
  have hex : Real.exp (-t)/(L.val:ℝ) ≤ Real.exp (-s)/(L.val:ℝ) :=
    div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hst)) hLr.le
  have hm := mul_le_mul hex hshape hshape0 (div_nonneg (Real.exp_pos _).le hLr.le)
  have hmb := mul_le_mul_of_nonneg_left hb (Real.exp_pos (-s)).le
  change Real.exp (-s)*((1/(L.val:ℝ))*shape s) ≤ _ at hmb
  change _ ≤ Real.exp (-s)/(L.val:ℝ)*shape s at hm
  change Real.exp (-s)*pairMean (S.mass T) kernel-ε ≤ survival S T at hsurv
  change Real.exp (-t)/(L.val:ℝ)*max 0 ((1-t/4)^2-t^2/(4*(L.val:ℝ)^2))-ε ≤ survival S T
  calc _ ≤ Real.exp (-s)/(L.val:ℝ)*shape s-ε := sub_le_sub_right hm _
       _ = Real.exp (-s)*((1/(L.val:ℝ))*shape s)-ε := by ring
       _ ≤ _ := (sub_le_sub_right hmb _).trans hsurv

private theorem mixed_nonneg {n T : ℕ} (x y : Prefix n T) : 0≤mixed (n+2:ℕ) bitReal x y := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg; intro i _
  unfold bitReal waitBit; split <;> split <;> norm_num

private theorem long_shape {n T : ℕ} (S : Strategy n) :
    1-(T:ℝ)/(n+2:ℕ)/2 ≤ pairMean (S.mass T) kernel := by
  let v := fun x y : Prefix n T ↦ mixed (n+2:ℕ) bitReal x y+mixed (n+2:ℕ) bitReal y x
  have hn : 0<((n+2:ℕ):ℝ) := by positivity
  have hmean : pairMean (S.mass T) v ≤ (T:ℝ)/(n+2:ℕ)/2 := mixed_total _ hn bitReal _ (S.total T)
  have one (b c : ℝ) (hb : 0≤b) (hc : 0≤c) : 1+(-1)*(b+c) ≤ max 0 (1-b)*max 0 (1-c) := by
    rcases le_total b 1 with h₁|h₁ <;> rcases le_total c 1 with h₂|h₂
    · rw [max_eq_right (by linarith),max_eq_right (by linarith)]; nlinarith [mul_nonneg hb hc]
    all_goals nlinarith [mul_nonneg (le_max_left 0 (1-b)) (le_max_left 0 (1-c))]
  have hp := pair_le (S.mass T) (S.nonneg T) (f := fun x y ↦ 1+(-1)*v x y) (g := kernel)
    (fun x y ↦ one _ _ (mixed_nonneg x y) (mixed_nonneg y x))
  rw [linearity _ _ _ _ (S.total T)] at hp
  linarith only [hmean,hp]

/-- Only the short-horizon optimality theorem and the deterministic-path
bound from the published work are needed as external inputs. -/
@[expose] def DaniShort : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ j : Fin 2048, (j:ℕ)<1024 → ∀ᶠ n : ℕ in atTop,
    ∀ S : Strategy n, ∃ p : ℝ, p∈Set.Icc (0:ℝ) 1 ∧
      p^2+2*p*(1-p)*(1-timeAt j)+(1-p)^2*Real.exp (-timeAt j)-ε ≤
      survival S ((j.val+1)*(n+2)/1024)

theorem older_inputs (hshort : DaniShort) (hd : DaniDeterministic) : DaniTailInputs := by
  refine ⟨hshort,?_⟩
  intro ε hε j _
  filter_upwards [hd ε hε] with n hn
  intro S
  let N := n+2
  let T := (j.val+1)*N/1024
  let s : ℝ := (T:ℝ)/N
  let t := timeAt j
  have hN : (0:ℝ)<N := by dsimp [N]; positivity
  have ht : t≤2 := by
    dsimp [t,timeAt]
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<1024)]
    exact_mod_cast (show j.val+1≤2*1024 by omega)
  have hs : s≤t := by
    have hf : ((T:ℕ):ℝ) ≤ (((j.val+1)*N:ℕ):ℝ)/1024 := Nat.cast_div_le
    change (T:ℝ)/(N:ℝ) ≤ t; rw [div_le_iff₀ hN]
    dsimp [t,timeAt]; push_cast at hf ⊢; linarith
  have hT : T≤4*N := by
    have hav := (div_le_iff₀ hN).1 ((show s≤4 by linarith only [hs,ht]))
    exact_mod_cast hav
  have hprob := average_deterministic ε S (hn T hT)
  have h₁ := mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hs))
    (show 1-t/2≤1-s/2 by linarith) (show 0≤1-t/2 by linarith) (Real.exp_pos _).le
  have h₂ := mul_le_mul_of_nonneg_left (long_shape (T:=T) S) (Real.exp_pos (-s)).le
  change Real.exp (-s)*pairMean (S.mass T) kernel-ε ≤ survival S T at hprob
  change Real.exp (-s)*(1-s/2) ≤ _ at h₂
  change Real.exp (-t)*(1-t/2)-ε ≤ survival S T
  linarith only [h₁,h₂,hprob]

/-- Entire 0.677031171875 bound on the unrestricted symmetric game. -/
theorem unrestricted_677 (short : DaniShort) (hdet : DaniDeterministic)
    (c : ℝ) (hc : c<69327992/102400000) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c*(n+2:ℕ)) ≤ value n :=
  complete_lower_from_dani_and_bins (older_inputs short hdet) (binned_late_from_deterministic hdet) c hc

/-- The explicit liminf in the same extended nonnegative reals as the target. -/
theorem liminf_unrestricted_677 (short : DaniShort) (hd : DaniDeterministic) :
    ENNReal.ofReal (69327992/102400000) ≤
      Filter.liminf (fun n : ℕ ↦ value n / ↑(n+2:ℕ)) atTop := by
  apply le_of_forall_lt_imp_le_of_dense; intro x hx
  have hxfin : x≠⊤ := (hx.trans_le le_top).ne
  have hc := (ENNReal.toReal_lt_toReal hxfin ENNReal.ofReal_ne_top).2 hx
  rw [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤69327992/102400000)] at hc
  apply Filter.le_liminf_of_le (h := ?_)
  filter_upwards [unrestricted_677 short hd x.toReal hc] with n hn
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hxfin,ENNReal.ofReal_natCast] at hn
  apply (ENNReal.le_div_iff_mul_le (Or.inl ?_) (Or.inl (ENNReal.natCast_ne_top _))).2 hn
  exact_mod_cast (by omega : n+2≠0)

end
end Rendezvous

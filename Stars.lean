module

public import Exposure
public import Mathlib.Data.Fintype.BigOperators

/-! Uniform independent requests for the visible rows and columns, their
collision probability, and avoidance of two families of stars. -/
public section
namespace RendezvousStars
open Finset RendezvousExposure

private theorem product_union {ι : Type*} [Fintype ι] (x : ι→ℝ) (h₀ : ∀ i, 0≤x i) (h₁ : ∀ i, x i≤1) :
    max 0 (1-∑ i,x i) ≤ ∏ i, (1-x i) := by
  classical
  have hu (s : Finset ι) : 1-∑ i∈s,x i ≤ ∏ i∈s, (1-x i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,prod_insert hi]
      have hp : (∏ j∈s, (1-x j))≤1  := prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (h₁ j)) (fun j _ ↦ by linarith [h₀ j])
      nlinarith [mul_nonneg (h₀ i) (sub_nonneg.mpr hp)]
  exact max_le (prod_nonneg fun i _ ↦ sub_nonneg.mpr (h₁ i)) (hu univ)

/-- One independent uniform location for each coordinate. -/
theorem side_star {M : ℕ} (hM : 0<M) {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ι → Finset (Fin M)) :
    max 0 (1-(∑ i, (B i).card:ℕ)/(M:ℝ)) ≤
      Rendezvous.prob (fun f : ι → Fin M ↦ ∀ i, f i ∉ B i) := by
  classical
  let e : {f : ι → Fin M // ∀ i, f i∉B i} ≃ (∀ i, {x // x∉B i}) :=
    { toFun := fun f i ↦ ⟨f.val i,f.property i⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).val,fun i ↦ (f i).property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hMr : (0:ℝ)<M := by exact_mod_cast hM
  let x := fun i ↦ ((B i).card:ℝ)/M
  have h₀ (i) : 0≤x i := div_nonneg (Nat.cast_nonneg _) hMr.le
  have h₁ (i) : x i≤1 := by
    apply (div_le_one hMr).2; exact_mod_cast card_finset_fin_le (B i)
  unfold Rendezvous.prob
  simp only [Nat.card_eq_fintype_card,Fintype.card_congr e,Fintype.card_pi,
    Fintype.card_subtype_compl,Fintype.card_coe,Fintype.card_fin, Nat.cast_prod,prod_const,card_univ,Nat.cast_pow]
  have hpr (i) : 1-x i = (((M-(B i).card:ℕ):ℝ)/M) := by
    rw [Nat.cast_sub (card_finset_fin_le _)]; dsimp [x]; field_simp
  have hu := product_union x h₀ h₁
  simp_rw [hpr] at hu
  rw [prod_div_distrib] at hu; simp only [prod_const,card_univ] at hu
  simpa only [x,Nat.cast_sum,div_eq_mul_inv,← sum_mul] using hu

/-- Probability of missing every independently sampled one-sided star.
The exponent-independent loss uses the total number of distinct neighbors. -/
theorem independent_stars {M : ℕ} (hM : 0<M) (R C : Finset (Fin M))
    (A : R → Finset (Fin M)) (B : C → Finset (Fin M)) :
    max 0 (1-(∑ r,(A r).card:ℕ)/(M:ℝ)) * max 0 (1-(∑ c,(B c).card:ℕ)/(M:ℝ)) ≤
    Rendezvous.prob (fun q : Observation R C ↦ (∀ r,q.1 r∉A r) ∧ (∀ c,q.2 c∉B c)) := by
  rw [Rendezvous.prob_prod (fun f : R→Fin M ↦ ∀ r,f r∉A r) (fun g : C→Fin M ↦ ∀ c,g c∉B c)]
  apply mul_le_mul (side_star hM A) (side_star hM B) (le_max_left ..)
  exact (le_max_left ..).trans (side_star hM A)

/-- Independent visible coordinates are good except for at most s²/M of mass,
where s is the number of requested rows plus columns. -/
theorem independent_good {M : ℕ} (hM : 0<M) (R C : Finset (Fin M)) (hs : R.card+C.card≤M) :
    1-((R.card+C.card:ℕ):ℝ)^2/M ≤ Rendezvous.prob (fun q : Observation R C ↦ good q) := by
  classical
  let s := R.card+C.card
  have hMr : (0:ℝ)<M := by exact_mod_cast hM
  have hsr : (s:ℝ)≤M := by exact_mod_cast hs
  have lo (a b : ℕ) (h : a+b=s) : (M-s)^a ≤ (M-b).descFactorial a := by
    apply le_trans _ (Nat.pow_sub_le_descFactorial (M-b) a)
    exact Nat.pow_le_pow_left (by omega) _
  have hcount : (M-s)^s ≤ Fintype.card {q : Observation R C // good q} := by
    rw [count_good]
    calc _ = (M-s)^R.card*(M-s)^C.card := by rw [← pow_add]
         _ ≤ _ := Nat.mul_le_mul (lo _ _ rfl) (lo _ _ (Nat.add_comm ..))
  have probForm : Rendezvous.prob (fun q : Observation R C ↦ good q) =
      (Fintype.card {q : Observation R C // good q}:ℝ)/(M:ℝ)^s := by
    simp [Rendezvous.prob,Nat.card_eq_fintype_card,Observation,s,pow_add]
  rw [probForm]
  have hshape : (1-(s:ℝ)/M)^s = (((M-s:ℕ):ℝ)^s)/(M:ℝ)^s := by
    rw [← div_pow,Nat.cast_sub hs]; congr 1; field_simp; rfl
  have bern := one_add_mul_le_pow (a := -((s:ℝ)/M)) (by
    have := (div_le_one hMr).2 hsr
    linarith) s
  have hf : 1-(s:ℝ)^2/M ≤ (1-(s:ℝ)/M)^s := by
    convert bern using 1; ring
  change 1-(s:ℝ)^2/M ≤ _
  rw [hshape] at hf
  exact hf.trans (div_le_div_of_nonneg_right (by exact_mod_cast hcount) (pow_nonneg hMr.le _))

theorem prob_as_sum {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    Rendezvous.prob p = (∑ x, if p x then (1:ℝ) else 0)/(Fintype.card α:ℝ) := by
  classical
  simp [Rendezvous.prob,Nat.card_eq_fintype_card,Fintype.card_subtype]

private theorem intersection_lower {α : Type*} [Fintype α] [Nonempty α] (p q : α → Prop) :
    Rendezvous.prob p+Rendezvous.prob q-1 ≤ Rendezvous.prob (fun x ↦ p x ∧ q x) := by
  classical
  have hh (x : α) : (if p x then (1:ℝ) else 0)+(if q x then 1 else 0)-1 ≤
      if p x ∧ q x then 1 else 0 := by by_cases h₁ : p x <;> by_cases h₂ : q x <;> simp [h₁,h₂]
  have hs := sum_le_sum (s := (univ:Finset α)) (fun x _ ↦ hh x)
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ] at hs
  simp only [prob_as_sum,← add_div]
  have hc : 0<(Fintype.card α:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simpa [sub_div,hc.ne'] using div_le_div_of_nonneg_right hs hc.le

/-- Combined good-and-safe independent gate. -/
theorem independent_gate {M : ℕ} (hM : 0<M) (R C : Finset (Fin M)) (hs : R.card+C.card≤M)
    (A : R→Finset (Fin M)) (B : C→Finset (Fin M)) :
    max 0 (1-(∑ r,(A r).card:ℕ)/(M:ℝ))*max 0 (1-(∑ c,(B c).card:ℕ)/(M:ℝ))-
      ((R.card+C.card:ℕ):ℝ)^2/M ≤ Rendezvous.prob (fun q : Observation R C ↦
        good q ∧ (∀ r,q.1 r∉A r) ∧ (∀ c,q.2 c∉B c)) := by
  have : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  have h₁ := independent_good hM R C hs
  have h₂ := independent_stars hM R C A B
  have h₃ := intersection_lower (fun q : Observation R C ↦ good q)
    (fun q ↦ (∀ r,q.1 r∉A r) ∧ (∀ c,q.2 c∉B c))
  linarith only [h₁,h₂,h₃]

/-- Total probability over the finite fibers of a readout, requiring a lower
bound only on good accepted fibers. Empty fibers contribute zero. -/
theorem conditioned_gate {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (gate : β → Prop) (event : α → Prop) (a : ℝ)
    (hcond : ∀ q, gate q → a≤Rendezvous.prob (fun x : {x // f x=q} ↦ event x.val)) :
    a*Rendezvous.prob (fun x ↦ gate (f x)) ≤ Rendezvous.prob event := by
  classical
  simp only [prob_as_sum]
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Fintype.sum_fiberwise f (fun x ↦ if gate (f x) then (1:ℝ) else 0),
      ← Fintype.sum_fiberwise f (fun x ↦ if event x then (1:ℝ) else 0),mul_sum]
  apply sum_le_sum; intro q _
  have he (x : {x // f x=q}) : f x.val=q := x.property
  simp_rw [he]
  by_cases hq : gate q
  · simp only [hq,ite_true,sum_const,nsmul_eq_mul,mul_one,card_univ]
    let F := {x // f x=q}
    have hf := hcond q hq
    rw [prob_as_sum] at hf
    by_cases hempty : Fintype.card F=0
    · have hz : (Fintype.card {x // f x=q}:ℝ)=0 := by exact_mod_cast hempty
      rw [hz,mul_zero]; exact sum_nonneg fun x _ ↦ by split <;> norm_num
    · exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hempty))).1 hf
  · simp only [hq,ite_false,sum_const_zero,mul_zero]
    exact sum_nonneg fun x _ ↦ by split <;> norm_num

end RendezvousStars

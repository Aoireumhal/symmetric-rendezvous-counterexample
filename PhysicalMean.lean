module

public import PhysicalWord

/-! Uniform home averages of actual one-round costs, with a never-used
last slot. All underlying distributions are genuine finite probabilities. -/
public section
namespace RendezvousReply
open Finset Rendezvous
noncomputable section

@[expose] def homeMean {m} (V : Finset (Fin m)) (f : Fin m→ℝ) := (∑ b∈V,f b)/(V.card:ℝ)

theorem mean_mono {m} (V : Finset (Fin m)) {f g : Fin m→ℝ} (h : ∀ b∈V,f b≤g b) :
    homeMean V f≤homeMean V g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem mean_const {m} (V : Finset (Fin m)) (hv : 0<V.card) (r : ℝ) :
    homeMean V (fun _ ↦ r)=r := by
  simp [homeMean,show (V.card:ℝ)≠0 by exact_mod_cast hv.ne']

theorem mean_add {m} (V : Finset (Fin m)) (f g : Fin m→ℝ) :
    homeMean V (fun b ↦ f b+g b)=homeMean V f+homeMean V g := by
  simp [homeMean,sum_add_distrib,add_div]

theorem mean_smul {m} (V : Finset (Fin m)) (r : ℝ) (f : Fin m→ℝ) :
    homeMean V (fun b ↦ r*f b)=r*homeMean V f := by
  unfold homeMean; rw [←mul_sum]; ring

theorem mean_sum {m} {I : Type*} [Fintype I] (V : Finset (Fin m)) (f : I→Fin m→ℝ) :
    homeMean V (fun b ↦ ∑ i,f i b)=∑ i,homeMean V (f i) := by
  unfold homeMean; rw [sum_comm]; simp only [div_eq_mul_inv,sum_mul]

@[expose] def waitSurv {m} (x : Fin m→Fin m) (b : Fin m) (t : ℕ) : ℝ :=
  if b∈(prefixSlots t).image x then 0 else 1

theorem weighted_wait {m} (x : Fin m→Fin m) (V : Finset (Fin m)) (t : ℕ) (f : Fin m→ℝ) :
    homeMean V (fun b ↦ waitSurv x b t*f b)=
      ((remainingHomes x V t).card:ℝ)/V.card*homeMean (remainingHomes x V t) f := by
  have eq : ∑ b∈V,waitSurv x b t*f b=∑ b∈remainingHomes x V t,f b := by
    have filt : remainingHomes x V t=V.filter (fun b ↦ b∉(prefixSlots t).image x) := by
      ext b; simp [remainingHomes]
    rw [filt,sum_filter]; apply sum_congr rfl; intro b _
    by_cases hh : b∈(prefixSlots t).image x <;> simp [waitSurv,hh]
  unfold homeMean; rw [eq]
  by_cases h : (remainingHomes x V t).card=0
  · have he := card_eq_zero.mp h; simp [he]
  · have hn : ((remainingHomes x V t).card:ℝ)≠0 := by exact_mod_cast h
    field_simp

theorem mean_wait {m} (x : Fin m→Fin m) (V : Finset (Fin m)) (t : ℕ) :
    homeMean V (fun b ↦ waitSurv x b t)=((remainingHomes x V t).card:ℝ)/V.card := by
  by_cases h : (remainingHomes x V t).card=0
  · simpa [h] using weighted_wait x V t (fun _ ↦ (1:ℝ))
  · simpa [mean_const _ (Nat.pos_of_ne_zero h)] using weighted_wait x V t (fun _ ↦ (1:ℝ))

theorem tour_unit {n} (x : Fin (n+2)→Fin (n+2)) (b : Fin (n+2)) (t : ℕ) :
    tourSurv x b t∈Set.Icc (0:ℝ) 1 := by
  unfold tourSurv prob
  constructor
  · positivity
  · apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective

theorem wait_unit {m} (x : Fin m→Fin m) (b : Fin m) (t : ℕ) :
    waitSurv x b t∈Set.Icc (0:ℝ) 1 := by unfold waitSurv; split <;> constructor <;> norm_num

@[expose] def roundSurv {n} (s : Parameters) (x : Fin (n+2)→Fin (n+2)) (b : Fin (n+2)) (t : ℕ) :=
  s.p*waitSurv x b t+s.q*tourSurv x b t

@[expose] def realCost {n} (s : Parameters) (x : Fin (n+2)→Fin (n+2)) (b : Fin (n+2)) :=
  ∑ i : Fin (n+1),(1/(n+2:ℕ):ℝ)*roundSurv s x b i.val

theorem round_unit {n} (s : Parameters) (x : Fin (n+2)→Fin (n+2)) (b : Fin (n+2)) (t : ℕ) :
    roundSurv s x b t∈Set.Icc (0:ℝ) 1 := by
  have w:=wait_unit x b t; have h:=tour_unit x b t
  constructor
  · exact add_nonneg (mul_nonneg s.pos w.1) (mul_nonneg s.qpos h.1)
  · unfold roundSurv
    linarith only [mul_le_mul_of_nonneg_left w.2 s.pos,mul_le_mul_of_nonneg_left h.2 s.qpos,s.pq]

theorem cost_unit {n} (s : Parameters) (x : Fin (n+2)→Fin (n+2)) (b : Fin (n+2)) :
    realCost s x b∈Set.Icc (0:ℝ) 1 := by
  have hn : (0:ℝ)≤1/(n+2:ℕ) := by positivity
  constructor
  · exact sum_nonneg (fun i _ ↦ mul_nonneg hn (round_unit s x b i.val).1)
  · have h := sum_le_sum (s:=univ) (fun (i : Fin (n+1)) _ ↦ mul_le_mul_of_nonneg_left (round_unit s x b i.val).2 hn)
    simp only [mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    apply h.trans; rw [←div_eq_mul_one_div]; apply (div_le_one (by positivity)).2
    exact_mod_cast (show n+1≤n+2 by omega)

@[expose] def pathError (n L : ℕ) : ℝ := 5000/(L:ℝ)+1/(n+2:ℕ)

theorem finite_area_mean {n L} (s : Parameters) (x : Fin (n+2)→Fin (n+2)) (V : Finset (Fin (n+2)))
    (hV : 0<V.card) (d : Disjoint V (RendezvousPaths.heavy x))
    (hL : 16≤L) (hlo : L^3≤n+2) (hhi : n+2<(L+1)^3) :
    let a : ℝ := (V.card:ℝ)/(n+2:ℕ)
    let A := waitSlots x
    (∑ i : Fin (n+2), (1/(n+2:ℕ):ℝ)*clockSurvival s a (wordClock Aᶜ i.val) (wordClock A i.val))-
      pathError n L-1/(n+2:ℕ) ≤ homeMean V (realCost s x) := by
  let N:=n+2
  let dlt : ℝ := 1/(N:ℝ)
  let ε := pathError n L
  let a : ℝ := (V.card:ℝ)/N
  let A:=waitSlots x
  have hδ : 0≤dlt := by dsimp [dlt,N]; positivity
  have hhε : 0≤ε := by dsimp [ε,pathError]; positivity
  have gap (i : Fin (n+2)) : clockSurvival s a (wordClock Aᶜ i.val) (wordClock A i.val)-ε≤
      homeMean V (fun b ↦ roundSurv s x b i.val) := by
    have hw := wait_home_clock (m:=n+2) (by omega) x V hV d i.val
    have hu : (1-wordClock A i.val)*Real.exp (-wordClock Aᶜ i.val)-ε ≤
        homeMean V (fun b ↦ tourSurv x b i.val) := by
      rw [←mean_const V hV ((1-wordClock A i.val)*Real.exp (-wordClock Aᶜ i.val)-ε)]
      apply mean_mono; intro b _
      have h := physical_tour_clock x b (by omega : i.val≤n+1) hL hlo hhi
      dsimp [A,ε,pathError]; linarith only [h]
    unfold roundSurv; rw [mean_add,mean_smul,mean_smul,mean_wait]
    have hqε := mul_le_mul_of_nonneg_right (show s.q≤1 by linarith only [s.pos,s.pq]) hhε
    dsimp [clockSurvival,a,A,N] at *
    nlinarith only [mul_le_mul_of_nonneg_left hw s.pos,mul_le_mul_of_nonneg_left hu s.qpos,hqε]
  have sums := sum_le_sum (s:=univ) (fun (i : Fin (n+2)) _ ↦ mul_le_mul_of_nonneg_left (gap i) hδ)
  simp_rw [mul_sub] at sums
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sums
  have norm : ((n+2:ℕ):ℝ)*dlt=1 := by dsimp [dlt,N]; field_simp
  rw [←mul_assoc,norm,one_mul,Fin.sum_univ_castSucc (fun i : Fin (n+2) ↦ dlt*homeMean V (fun b ↦ roundSurv s x b i.val))] at sums
  have last := mean_mono V (fun b _ ↦ (round_unit s x b (n+1)).2)
  rw [mean_const V hV] at last
  have last' := mul_le_mul_of_nonneg_left last hδ
  change _≤homeMean V (fun b ↦ ∑ i : Fin (n+1),dlt*roundSurv s x b i.val)
  rw [mean_sum]; simp_rw [mean_smul]
  change (∑ i : Fin (n+2),dlt*clockSurvival s a (wordClock Aᶜ i.val) (wordClock A i.val))-ε-dlt≤_
  simp only [Fin.val_castSucc,Fin.val_last] at sums
  linarith only [sums,last']

end
end RendezvousReply

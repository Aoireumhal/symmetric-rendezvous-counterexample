module

public import Deterministic
public import ShortModel

/-! The final bridge from physical schedules to the symmetric mask model,
its finite short-horizon bound, and an unconditional unrestricted liminf. -/
public section
namespace RendezvousShort
open Finset Rendezvous RendezvousPaths RendezvousSubmod RendezvousUncross Filter
noncomputable section
set_option linter.deprecated false

@[expose] def mask {n T} (x : Prefix n T) : Finset (Fin T) := univ.filter (fun i ↦ x i∈heavy x)

theorem mem_mask {n T} (x : Prefix n T) (i : Fin T) : i∈mask x ↔ x i∈heavy x := by simp [mask]

theorem mixed_mask {n T} (x y : Prefix n T) : RendezvousBins.mixed (n+2:ℕ) bitReal x y =
    mass (n+2:ℕ) (mask x∩(mask y)ᶜ) := by
  rw [mixed_count]; unfold mass; congr 2
  rw [show mask x∩(mask y)ᶜ=univ.filter (fun i ↦ x i∈heavy x ∧ y i∉heavy y) by ext i; simp [mem_mask]]
  rw [card_filter]

theorem light_size {n T} (x y : Prefix n T) :
    ((board x y).filter (fun z ↦ z.1∉heavy x ∧ z.2∉heavy y)).card≤((mask x)ᶜ∩(mask y)ᶜ).card := by
  apply (card_le_card (t:=((mask x)ᶜ∩(mask y)ᶜ).image (fun i ↦ (x i,y i))) ?_).trans card_image_le
  intro z hz
  obtain ⟨hb,hx,hy⟩ := mem_filter.1 hz
  obtain ⟨i,_,rfl⟩ := mem_image.1 hb
  exact mem_image.2 ⟨i,by simpa only [mem_inter,mem_compl,mem_mask] using And.intro hx hy,rfl⟩

private theorem cost_physical {n T} (x y : Prefix n T) (hT : T≤n+2) :
    cost (n+2:ℕ) ((T:ℝ)/(n+2:ℕ)) (mask x) (mask y) =
      Real.exp (-(((mask x)ᶜ∩(mask y)ᶜ).card:ℝ)/(n+2:ℕ))*kernel x y := by
  let N : ℝ := (n+2:ℕ)
  let X := mask x
  let Y := mask y
  have hN : 0<N := by dsimp [N]; positivity
  have full : mass N (univ : Finset (Fin T))=(T:ℝ)/N := by simp [mass]
  have one (A : Finset (Fin T)) : mass N A≤1 := by
    apply (mass_mono hN.le (subset_univ A)).trans; rw [full]
    exact (div_le_one hN).2 (by dsimp only [N]; exact_mod_cast hT)
  have hX := parts N X Y
  have hY := parts N Y X
  rw [inter_comm Y X] at hY
  have hC := parts N (univ : Finset (Fin T)) Y
  simp only [univ_inter,full] at hC
  have hD := parts N Yᶜ X
  rw [inter_comm Yᶜ X,inter_comm Yᶜ Xᶜ] at hD
  unfold kernel; rw [mixed_mask,mixed_mask]; unfold cost
  change (1-mass N Y+mass N (X∩Y))*(1-mass N X+mass N (X∩Y))*Real.exp (_) =
    Real.exp (-( ((Xᶜ∩Yᶜ).card:ℝ))/N)*(max 0 (1-mass N (X∩Yᶜ))*max 0 (1-mass N (Y∩Xᶜ)))
  rw [max_eq_right (sub_nonneg.mpr (one _)),max_eq_right (sub_nonneg.mpr (one _))]
  have hclock : mass N X+mass N Y-mass N (X∩Y)-(T:ℝ)/N = -(((Xᶜ∩Yᶜ).card:ℝ))/N := by
    rw [neg_div]; change _ = -mass N (Xᶜ∩Yᶜ)
    linarith only [hX,hC,hD]
  rw [hclock,show 1-mass N Y+mass N (X∩Y)=1-mass N (Y∩Xᶜ) by linarith only [hY],
    show 1-mass N X+mass N (X∩Y)=1-mass N (X∩Yᶜ) by linarith only [hX]]
  ring

@[expose] def project {n T} (S : Strategy n) (A : Finset (Fin T)) :=
  ∑ x : Prefix n T, if mask x=A then S.mass T x else 0

theorem project_sum {n T} (S : Strategy n) (f : Finset (Fin T)→ℝ) :
    mean (project S) f = ∑ x : Prefix n T,S.mass T x*f (mask x) := by
  classical
  unfold mean project
  simp_rw [sum_mul]; rw [sum_comm]
  apply sum_congr rfl; intro x _
  simp [ite_mul]

theorem project_law {n T} (S : Strategy n) : (project (T:=T) S)∈stdSimplex ℝ (Idx (Fin T)) := by
  constructor
  · intro A; exact sum_nonneg (fun x _ ↦ by split <;> first | exact S.nonneg T x | rfl)
  · simpa [mean,S.total] using project_sum (T:=T) S (fun _ ↦ 1)

theorem project_energy {n T} (S : Strategy n) (F : Idx (Fin T)→Idx (Fin T)→ℝ) :
    energy F (project S) (project S)=RendezvousBins.pairMean (S.mass T) (fun x y ↦ F (mask x) (mask y)) := by
  unfold energy; rw [project_sum]; simp_rw [project_sum,mul_sum]
  unfold RendezvousBins.pairMean; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _; ring

/-- All physical schedules obey the finite short-time envelope, up to the
uniform explicit path error. -/
theorem finite_short {n T L : ℕ} (S : Strategy n) (hT₀ : 0<T) (hT : T≤n+2)
    (hL : 16≤L) (hlo : L^3≤n+2) (hhi : n+2<(L+1)^3) :
    ∃ p∈Set.Icc (0:ℝ) 1, Q ((T:ℝ)/(n+2:ℕ)) p p-5000/(L:ℝ)≤survival S T := by
  let N : ℝ := (n+2:ℕ)
  let t := (T:ℝ)/N
  have hN : 0<N := by dsimp [N]; positivity
  have htp : 0<t := div_pos (Nat.cast_pos.2 hT₀) hN
  have ht : t≤1 := (div_le_one hN).2 (by dsimp only [N]; exact_mod_cast hT)
  obtain ⟨p,hp,hm⟩ := mask_lower hN.le htp ht (by simp [mass,t]) (project (T:=T) S) (project_law S)
  rw [project_energy] at hm
  have hpath (x y : Prefix n T) : -5000/(L:ℝ)+1*cost N t (mask x) (mask y)≤
      prob (fun π : Renaming n ↦ ∀ i, x i≠π (y i)) := by
    have h := path_lower_light x y (by omega) hL hlo hhi
      (show ((mask x)ᶜ∩(mask y)ᶜ).card≤T by simpa using card_le_univ ((mask x)ᶜ∩(mask y)ᶜ)) (light_size x y)
    change -5000/(L:ℝ)+1*cost (n+2:ℕ) ((T:ℝ)/(n+2:ℕ)) (mask x) (mask y)≤_
    rw [cost_physical x y hT]; simpa only [neg_div,one_mul,sub_eq_add_neg,add_comm] using h
  have hs := RendezvousBins.pair_le (S.mass T) (S.nonneg T) hpath
  rw [RendezvousBins.linearity _ _ _ _ (S.total T)] at hs
  refine ⟨p,hp,?_⟩
  change Q t p p-5000/(L:ℝ)≤RendezvousBins.pairMean (S.mass T) (fun x y ↦ prob (fun π : Renaming n ↦ ∀ i, x i≠π (y i)))
  rw [neg_div] at hs; linarith only [hs,hm]

/-- Independent proof of the short-time theorem in the precise form used by
the integration argument. Flooring the time strengthens the envelope. -/
theorem dani_short : DaniShort := by
  intro ε hε j hj
  obtain ⟨J,hJ⟩ := exists_nat_ge (5000/ε)
  let A := max 16 J
  filter_upwards [eventually_ge_atTop (max (A^3) 1024)] with n hn
  intro S
  let N := n+2
  let T := (j.val+1)*N/1024
  let s : ℝ := (T:ℝ)/N
  let t := timeAt j.val
  have hN : (0:ℝ)<N := by dsimp [N]; positivity
  have hfloor : s≤t := by
    have hf : ((T:ℕ):ℝ) ≤ (((j.val+1)*N:ℕ):ℝ)/1024 := Nat.cast_div_le
    change (T:ℝ)/(N:ℝ)≤t; rw [div_le_iff₀ hN]
    dsimp [t,timeAt]; push_cast at hf ⊢; linarith
  have hN₁ : 1024≤N := by dsimp [N]; omega
  have hT₀ : 0<T := by
    apply Nat.div_pos_iff.2; refine ⟨by decide,?_⟩
    have hm := Nat.mul_le_mul_right N (show 1≤j.val+1 by omega)
    omega
  have ht : t≤1 := by
    dsimp [t,timeAt]; rw [div_le_one (by norm_num : (0:ℝ)<1024)]
    exact_mod_cast (show j.val+1≤1024 by omega)
  have hT : T≤N := by exact_mod_cast (div_le_one hN).1 (hfloor.trans ht)
  obtain ⟨L,hlo,hhi⟩ := cube_shell N
  have hA : A≤L := by
    by_contra! hh
    have hp := Nat.pow_le_pow_left (show L+1≤A by omega) 3
    dsimp [N] at hhi; omega
  have hL : 16≤L := (le_max_left 16 J).trans hA
  have hjL : J≤L := (le_max_right 16 J).trans hA
  have herr : 5000/(L:ℝ)≤ε := by
    apply (div_le_iff₀ (show (0:ℝ)<L by exact_mod_cast (show 0<L by omega))).2
    have hh : 5000 ≤ (J:ℝ)*ε := (div_le_iff₀ hε).1 hJ
    have he := mul_le_mul_of_nonneg_right (show (J:ℝ)≤L by exact_mod_cast hjL) hε.le
    linarith
  obtain ⟨p,hp,hfinite⟩ := finite_short S hT₀ hT hL hlo hhi
  refine ⟨p,hp,?_⟩
  have hmix := mul_le_mul_of_nonneg_left (sub_le_sub_left hfloor 1)
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hp.1) (sub_nonneg.mpr hp.2))
  have hexp := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hfloor)) (sq_nonneg (1-p))
  rw [Q_formula] at hfinite
  change p*p+(p*(1-p)+(1-p)*p)*(1-s)+(1-p)*(1-p)*Real.exp (-s)-5000/(L:ℝ)≤survival S T at hfinite
  change p^2+2*p*(1-p)*(1-t)+(1-p)^2*Real.exp (-t)-ε ≤ survival S T
  nlinarith only [hmix,hexp,hfinite,herr]

/-- An unconditional lower bound for the true unrestricted symmetric
rendezvous value. The two previously external published inputs are proved. -/
theorem unrestricted_liminf :
    ENNReal.ofReal (69327992/102400000) ≤
      Filter.liminf (fun n : ℕ ↦ value n / ↑(n+2:ℕ)) atTop :=
  RendezvousPaths.liminf_from_short_only dani_short

end
end RendezvousShort

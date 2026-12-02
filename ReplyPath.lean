module

public import Deterministic
public import NonhomeTour

/-! Conditional tour survival with a heavy/light classification fixed for
the whole responding round. The very same classification works on every
prefix even when some frequently visited locations become heavy only later. -/
public section
namespace RendezvousReply
open Finset Rendezvous RendezvousPaths RendezvousBins
noncomputable section

@[expose] def marked {M T : ℕ} (x : Fin T→Fin M) (R : Finset (Fin M)) :=
    (univ.filter fun i ↦ x i∈R).card

private theorem mono_count {M T U : ℕ} (x : Fin U→Fin M) (f : Fin T↪Fin U) (r : Fin M) :
    count (x∘f) r≤count x r := by
  unfold count
  apply card_le_card_of_injOn (f:=f) _ (fun _ _ _ _ h ↦ f.injective h)
  intro i hi; exact mem_filter.2 ⟨mem_univ _,(mem_filter.1 hi).2⟩

theorem heavy_prefix {M T U : ℕ} (x : Fin U→Fin M) (f : Fin T↪Fin U) :
    heavy (x∘f) ⊆ heavy x := by
  intro r hr
  exact mem_filter.2 ⟨mem_univ _,((mem_filter.1 hr).2.trans_le (Nat.pow_le_pow_left (mono_count x f r) 3))⟩

private theorem clock_light {n T : ℕ} (f : Fin T↪Fin (n+2)) : heavy (f : Fin T→Fin (n+2))=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro r hr; have hbad := (mem_filter.1 hr).2
  have hcount : count (f : Fin T→Fin (n+2)) r≤1 := by
    apply card_le_one.mpr; intro a ha b hb
    exact f.injective (((mem_filter.1 ha).2).trans ((mem_filter.1 hb).2).symm)
  have hh := Nat.pow_le_pow_left hcount 3
  simp only [one_pow] at hh
  have hg := Nat.pow_le_pow_left (show 1≤n+2 by omega) 2
  omega

private theorem clocks_split {M T : ℕ} (x : Fin T→Fin M) (R : Finset (Fin M)) :
    marked x R+(univ.filter fun i ↦ x i∉R).card=T := by
  simpa [marked] using card_filter_add_card_filter_not (s:=univ) (fun i ↦ x i∈R)

private theorem light_board {n T : ℕ} (x y : Prefix n T) :
    ((board x y).filter (fun z ↦ z.1∉heavy x ∧ z.2∉heavy y)).card≤
      (univ.filter fun i ↦ x i∉heavy x).card := by
  apply (card_le_card (t:=(univ.filter (fun i ↦ x i∉heavy x)).image (fun i ↦ (x i,y i))) ?_).trans card_image_le
  intro z hz
  obtain ⟨hboard,hx,_⟩ := mem_filter.1 hz
  obtain ⟨i,_,rfl⟩ := mem_image.1 hboard
  exact mem_image.2 ⟨i,mem_filter.2 ⟨mem_univ _,hx⟩,rfl⟩

private theorem kernel_clock {n T : ℕ} (f : Fin T↪Fin (n+2)) (x : Prefix n T) (hT : T≤n+2) :
    kernel x (f : Fin T→Fin (n+2))=1-(marked x (heavy x):ℝ)/(n+2:ℕ) := by
  unfold kernel; rw [mixed_count,mixed_count,clock_light]
  have hM : (marked x (heavy x):ℝ)≤(n+2:ℕ) := by exact_mod_cast (card_le_univ _).trans (by simpa using hT)
  have hN : (0:ℝ)<(n+2:ℕ) := by positivity
  simp [marked]
  simpa [marked] using (div_le_one hN).2 hM

private theorem shift_marked {t w w' : ℝ} (hw : 0≤w) (hh : w≤w') (hmax : w'≤1) :
    Real.exp (-(t-w'))*(1-w')≤Real.exp (-(t-w))*(1-w) := by
  have he := Real.add_one_le_exp (-(w'-w))
  have hlin : 1-w'≤(1-w)*Real.exp (-(w'-w)) := by
    have hx := mul_le_mul_of_nonneg_left he (by linarith : 0≤1-w)
    nlinarith only [hx,mul_nonneg hw (sub_nonneg.mpr hh)]
  have hp := mul_le_mul_of_nonneg_left hlin (Real.exp_pos (-(t-w'))).le
  convert hp using 1
  rw [mul_comm (1-w),←mul_assoc,← Real.exp_add]
  congr 2; ring

/-- Prefix clock lower bound in the exact conditional uniform (nonhome)
tour model. R is allowed to be the heavy set of the full round. -/
theorem fixed_marks_conditional {n T L : ℕ} (x : Fin (n+2)→Fin (n+2)) (f : Fin T↪Fin (n+2))
    (j b : Fin (n+2)) (hj : j∉univ.image f) (R : Finset (Fin (n+2))) (hR : heavy (x∘f)⊆R)
    (hT : T≤n+2) (hL : 16≤L) (hlo : L^3≤n+2) (hhi : n+2<(L+1)^3) :
    let N : ℝ := (n+2:ℕ)
    let w : ℝ := (marked (x∘f) R:ℝ)/N
    Real.exp (-((T:ℝ)/N-w))*(1-w)-5000/(L:ℝ)-
        (T:ℝ)/((n+2:ℕ)*(n+1:ℕ):ℝ) ≤
      prob (fun σ : {σ : Equiv.Perm (Fin (n+2)) // σ j=b} ↦ ∀ i,x (f i)≠σ.val (f i)) := by
  let y := x∘f
  let J := (univ.filter fun i ↦ y i∉heavy y).card
  have hJ : J≤T := by simpa [J] using card_le_univ (univ.filter fun i ↦ y i∉heavy y)
  have h := path_lower_light y (f : Fin T→Fin (n+2)) (by omega) hL hlo hhi hJ (light_board y f)
  rw [kernel_clock f y hT] at h
  have splits : marked y (heavy y)+J=T := clocks_split y _
  have Npos : (0:ℝ)<(n+2:ℕ) := by positivity
  have exactexp : (J:ℝ)/(n+2:ℕ)=(T:ℝ)/(n+2:ℕ)-(marked y (heavy y):ℝ)/(n+2:ℕ) := by
    have hh : (marked y (heavy y):ℝ)+(J:ℝ)=(T:ℝ) := by exact_mod_cast splits
    rw [←sub_div]; congr 1; linarith only [hh]
  have wm : marked y (heavy y)≤marked y R := by
    apply card_le_card; intro i hi; exact mem_filter.2 ⟨mem_univ _,hR (mem_filter.1 hi).2⟩
  have wk : marked y R≤n+2 := (card_le_univ _).trans (by simpa using hT)
  have sh := shift_marked (t:=(T:ℝ)/(n+2:ℕ)) (w':=(marked y R:ℝ)/(n+2:ℕ)) (div_nonneg (Nat.cast_nonneg (marked y (heavy y))) Npos.le)
    (div_le_div_of_nonneg_right (by exact_mod_cast wm) Npos.le) ((div_le_one Npos).2 (by exact_mod_cast wk))
  have hphysical := conditional_tour_lower j b (univ.image f) hj x
  have hmap (σ : Equiv.Perm (Fin (n+2))) : (∀ c∈univ.image f,x c≠σ c) ↔ ∀ i,x (f i)≠σ (f i) := by simp
  simp_rw [hmap] at hphysical
  rw [card_image_of_injective _ f.injective,card_univ,Fintype.card_fin] at hphysical
  rw [exactexp] at h
  dsimp only
  change _≤prob (fun σ : {σ : Equiv.Perm (Fin (n+2)) // σ j=b} ↦ ∀ i,x (f i)≠σ.val (f i))
  change _≤prob (fun π : Renaming n ↦ ∀ i,x (f i)≠π (f i)) at h
  change Real.exp (-((T:ℝ)/(n+2:ℕ)-(marked y R:ℝ)/(n+2:ℕ)))*(1-(marked y R:ℝ)/(n+2:ℕ))-_-_≤_
  linarith only [sh,h,hphysical]

end
end RendezvousReply

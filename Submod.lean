module

public import Chain
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Tactic.Positivity

/-! Short-horizon survival on sets of waiting times is symmetric and
separately submodular. All cardinalities are normalized by the game order. -/
public section
namespace RendezvousSubmod
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[expose] def mass (N : ℝ) (A : Finset ι) : ℝ := A.card/N
@[expose] def cost (N t : ℝ) (A Y : Finset ι) : ℝ :=
  (1-mass N Y+mass N (A∩Y))*(1-mass N A+mass N (A∩Y))*
    Real.exp (mass N A+mass N Y-mass N (A∩Y)-t)

omit [Fintype ι] in
theorem cost_symm (N t : ℝ) (A Y : Finset ι) : cost N t A Y=cost N t Y A := by
  unfold cost; rw [inter_comm A Y,add_comm (mass N A) (mass N Y),mul_comm (1-_+_)]

omit [Fintype ι] [DecidableEq ι] in
theorem mass_nonneg {N : ℝ} (hN : 0≤N) (A : Finset ι) : 0≤mass N A := by unfold mass; positivity
omit [Fintype ι] [DecidableEq ι] in
theorem mass_mono {N : ℝ} (hN : 0≤N) {A B : Finset ι} (h : A⊆B) : mass N A≤mass N B :=
  div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card h) hN

omit [Fintype ι] in
theorem modular (N : ℝ) (A B : Finset ι) : mass N (A∩B)+mass N (A∪B)=mass N A+mass N B := by
  unfold mass; rw [← add_div,← add_div]; congr 1; exact_mod_cast ((Nat.add_comm ..).trans (card_union_add_card_inter A B))

theorem parts (N : ℝ) (A Y : Finset ι) : mass N (A∩Y)+mass N (A∩Yᶜ)=mass N A := by
  have hi : (A∩Y)∩(A∩Yᶜ)=∅ := by ext x; simp; aesop
  have hu : (A∩Y)∪(A∩Yᶜ)=A := by ext x; simp
  simpa only [hi,hu,mass,card_empty,Nat.cast_zero,zero_div,zero_add] using (modular N (A∩Y) (A∩Yᶜ)).symm

private def g (b : ℝ) := (1-b)*Real.exp b

private theorem as_product (N t : ℝ) (A Y : Finset ι) : cost N t A Y =
    (1-mass N Y+mass N (A∩Y))*g (mass N (A∩Yᶜ))*Real.exp (mass N Y-t) := by
  have h := parts N A Y
  have he : mass N A+mass N Y-mass N (A∩Y)-t = mass N (A∩Yᶜ)+(mass N Y-t) := by linarith only [h]
  unfold g cost; rw [he,Real.exp_add]
  rw [show 1-mass N A+mass N (A∩Y)=1-mass N (A∩Yᶜ) by linarith only [h]]
  ring

private theorem loss_eq (b q : ℝ) : g b-g (b+q)=Real.exp b*((1-(1-q)*Real.exp q)+b*(Real.exp q-1)) := by
  unfold g; rw [Real.exp_add]; ring

private theorem loss_pos {b q : ℝ} (hb : 0≤b) (hq : 0≤q) :
    0≤(1-(1-q)*Real.exp q)+b*(Real.exp q-1) := by
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-q)) (Real.exp_pos q).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hh
  nlinarith only [hh,mul_nonneg hb (sub_nonneg.mpr (Real.one_le_exp_iff.2 hq))]

private theorem decreasing {b q : ℝ} (hb : 0≤b) (hq : 0≤q) : g (b+q)≤g b := by
  have hh := mul_nonneg (Real.exp_pos b).le (loss_pos hb hq)
  linarith only [loss_eq b q,hh]

private theorem increments {b p q : ℝ} (hb : 0≤b) (hp : 0≤p) (hq : 0≤q) :
    g (b+p+q)+g b≤g (b+p)+g (b+q) := by
  have hle : b≤b+p := by linarith
  have hh := mul_le_mul (Real.exp_le_exp.mpr hle)
    (add_le_add_right (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr (Real.one_le_exp_iff.2 hq))) (1-(1-q)*Real.exp q))
    (loss_pos hb hq) (Real.exp_pos (b+p)).le
  linarith only [loss_eq b q,loss_eq (b+p) q,hh]

private theorem submod_scalar {h a a' b p q : ℝ} (hh : 0≤h) (ha : 0≤a) (ha' : 0≤a')
    (hb : 0≤b) (hp : 0≤p) (hq : 0≤q) :
    h*g b+(h+a+a')*g (b+p+q) ≤ (h+a)*g (b+p)+(h+a')*g (b+q) := by
  have h₁ := mul_le_mul_of_nonneg_left (increments hb hp hq) hh
  have h₂ := mul_le_mul_of_nonneg_left (decreasing (add_nonneg hb hp) hq) ha
  have h₃ := mul_le_mul_of_nonneg_left (decreasing (add_nonneg hb hq) hp) ha'
  rw [show b+q+p=b+p+q by ring] at h₃
  nlinarith only [h₁,h₂,h₃]

omit [Fintype ι] in
private theorem restriction (N : ℝ) (A B Y : Finset ι) :
    mass N ((A∩B)∩Y)+mass N ((A∪B)∩Y)=mass N (A∩Y)+mass N (B∩Y) := by
  have he : (A∩B)∩Y=(A∩Y)∩(B∩Y) := by ext z; simp
  have hu : (A∪B)∩Y=(A∩Y)∪(B∩Y) := by ext z; simp; aesop
  rw [he,hu]; exact modular N (A∩Y) (B∩Y)

theorem cost_submod {N t : ℝ} (hN : 0≤N) (hT : mass N (univ : Finset ι)≤1) (A B Y : Finset ι) :
    cost N t (A∩B) Y+cost N t (A∪B) Y≤cost N t A Y+cost N t B Y := by
  simp only [as_product,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  let I := A∩B
  let U := A∪B
  let m := fun X Z : Finset ι ↦ mass N (X∩Z)
  have mono (Z : Finset ι) : m I Z≤m A Z ∧ m I Z≤m B Z :=
    ⟨mass_mono hN (inter_subset_inter_right Finset.inter_subset_left),mass_mono hN (inter_subset_inter_right Finset.inter_subset_right)⟩
  have hY : mass N Y≤1 := (mass_mono hN (subset_univ Y)).trans hT
  have h := submod_scalar (h:=1-mass N Y+m I Y) (a:=m A Y-m I Y) (a':=m B Y-m I Y)
    (b:=m I Yᶜ) (p:=m A Yᶜ-m I Yᶜ) (q:=m B Yᶜ-m I Yᶜ)
    (by linarith [mass_nonneg hN (I∩Y)]) (sub_nonneg.mpr (mono Y).1) (sub_nonneg.mpr (mono Y).2)
    (mass_nonneg hN _) (sub_nonneg.mpr (mono _).1) (sub_nonneg.mpr (mono _).2)
  have mU (Z : Finset ι) : m U Z=m A Z+m B Z-m I Z := by linarith only [restriction N A B Z]
  change (1-mass N Y+m I Y)*g (m I Yᶜ)+(1-mass N Y+m U Y)*g (m U Yᶜ) ≤
    (1-mass N Y+m A Y)*g (m A Yᶜ)+(1-mass N Y+m B Y)*g (m B Yᶜ)
  simp_rw [mU]
  have hh'' (w x y : ℝ) : w+x+(y-x)=w+y := by ring
  simp only [hh'',add_sub_cancel] at h
  simpa only [sub_eq_add_neg,add_assoc] using h

end
end RendezvousSubmod

module
public import EpochFixedMarks
public import EpochEnergy
import all EpochAnchor
import all GridBridge

/-! Direct conversion from physical finite scripts and their uniform
relative numbering into a uniform quantitative renewal inequality. -/
public section
namespace RendezvousEpoch
open Finset RendezvousReply RendezvousUncross RendezvousSubmod
noncomputable section

abbrev Script (n : ℕ) := Fin (n+2)→Fin (n+2)
abbrev ScriptLaw (n : ℕ) := {w : Script n→ℝ // w∈stdSimplex ℝ (Script n)}

@[expose] def double {α : Type*} [Fintype α] (w : α→ℝ) (F : α→α→ℝ) :=∑ x,∑ y,w x*w y*F x y
@[expose] def area {n} (x y : Script n) :=∑ i : Fin (n+2),(1/(n+2:ℕ):ℝ)*within x y i.val
@[expose] def blockArea {n} (w : ScriptLaw n) := double w.val area
@[expose] def blockSurv {n} (w : ScriptLaw n) := double w.val (within · · (n+2))
@[expose] def projection {n} (w : ScriptLaw n) (A : Finset (Fin (n+2))) :=
  ∑ x : Script n,if waitSlots x=A then w.val x else 0

theorem project_mean {n} (w : ScriptLaw n) (f : Finset (Fin (n+2))→ℝ) :
    mean (projection w) f=∑ x,w.val x*f (waitSlots x) :=by
  classical
  unfold mean projection; simp_rw [sum_mul]; rw [sum_comm]
  apply sum_congr rfl; intro x _; simp [ite_mul]

theorem projected {n} (w : ScriptLaw n) : projection w∈stdSimplex ℝ (Idx (Fin (n+2))) :=by
  constructor
  · intro A; exact sum_nonneg (fun x _ ↦ by split <;> first | exact w.property.1 x | rfl)
  · simpa [mean,w.property.2] using project_mean w (fun _ ↦ 1)

theorem project_double {n} (w : ScriptLaw n) (F : Finset (Fin (n+2))→Finset (Fin (n+2))→ℝ) :
    energy F (projection w) (projection w)=double w.val (fun x y ↦ F (waitSlots x) (waitSlots y)) :=by
  unfold energy; rw [project_mean]; simp_rw [project_mean,mul_sum]
  unfold double; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _; ring

private theorem scalar_average {α : Type*} [Fintype α] (w : α→ℝ) (hw : ∑ x,w x=1) (r : ℝ) :
    double w (fun _ _ ↦ r)=r :=by
  unfold double; simp_rw [mul_assoc,←mul_sum]; simp [←sum_mul,hw]
private theorem average_le {α : Type*} [Fintype α] (w : α→ℝ) (hw : ∀x,0≤w x)
    {F G : α→α→ℝ} (h : ∀x y,F x y≤G x y) : double w F≤double w G :=by
  apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
  exact mul_le_mul_of_nonneg_left (h x y) (mul_nonneg (hw x) (hw y))
private theorem average_linear {α : Type*} [Fintype α] (w : α→ℝ) (F G : α→α→ℝ) (r : ℝ) :
    double w (fun x y ↦ F x y+r*G x y)=double w F+r*double w G :=by
  unfold double; simp only [mul_add,sum_add_distrib,mul_sum]
  congr 1; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _; ring

private theorem true_epoch {n L} (s : Parameters) (x y : Script n) (hL : 16≤L) (hlo : L^3≤n+2) (hhi : n+2<(L+1)^3) :
    epoch (n+2) s.c (waitSlots x) (waitSlots y)≤area x y+s.c*within x y (n+2)+(1+s.c)*(5000/(L:ℝ)) :=by
  let N:=n+2
  let E:ℝ:=5000/L
  let δ:ℝ:=1/(N:ℝ)
  have hδ : 0≤δ:=by dsimp [δ]; positivity
  have pt (i : Fin N) : δ*term i.val (waitSlots x) (waitSlots y)≤δ*within x y i.val+δ*E :=by
    have h:=mul_le_mul_of_nonneg_left (fixed_prefix x y i.isLt.le hL hlo hhi) hδ
    dsimp [E]; linarith only [h]
  have z:=sum_le_sum (s:=univ) (fun i _ ↦ pt i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,show (N:ℝ)*δ=1 by dsimp [δ,N]; field_simp,one_mul] at z
  have h:=mul_le_mul_of_nonneg_left (fixed_prefix x y (le_refl N) hL hlo hhi) (show 0≤s.c by linarith only [s.low])
  unfold epoch area; change _≤(∑ i : Fin N,δ*within x y i.val)+_+_
  dsimp [E,δ] at z; linarith only [h,z]

theorem physical_renewal {n L} (s : Parameters) (w : ScriptLaw n) (hL : 16≤L) (hlo : L^3≤n+2) (hhi : n+2<(L+1)^3) :
    s.c-1/(n+2:ℕ)-(1+s.c)*(5000/(L:ℝ))≤blockArea w+s.c*blockSurv w :=by
  let d:=(1+s.c)*(5000/(L:ℝ))
  let A (x y : Script n):=area x y+s.c*within x y (n+2)
  have low:=all_masks s (by omega : 0<n+2) (projection w) (projected w)
  rw [project_double] at low
  have hh:=average_le w.val w.property.1 (fun x y ↦ true_epoch s x y hL hlo hhi)
  change double w.val _≤double w.val (fun x y ↦ A x y+d) at hh
  have eq : double w.val (fun x y ↦ A x y+d)=double w.val A+d :=by
    simpa [scalar_average w.val w.property.2] using average_linear w.val A (fun _ _ ↦ d) 1
  rw [eq] at hh
  have e:=average_linear w.val area (within · · (n+2)) s.c
  change double w.val A=blockArea w+s.c*blockSurv w at e
  change s.c-1/(n+2:ℕ)-d≤_
  linarith only [low,hh,e]

theorem within_bounds {n} (x y : Script n) (j : ℕ) : within x y j∈Set.Icc (0:ℝ) 1 :=by
  unfold within Rendezvous.prob
  constructor
  · positivity
  · apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective

theorem surv_bounds {n} (w : ScriptLaw n) : blockSurv w∈Set.Icc (0:ℝ) 1 :=by
  constructor
  · rw [←scalar_average w.val w.property.2 0]; apply average_le w.val w.property.1; intro x y; exact (within_bounds x y _).1
  · rw [←scalar_average w.val w.property.2 1]; apply average_le w.val w.property.1; intro x y; exact (within_bounds x y _).2

private theorem prefix_linear {n j} (x y : Script n) (hj : j≤n+2) : 1-(j:ℝ)/(n+2:ℕ)≤within x y j :=by
  induction j with
  | zero => simp [within,prefixSlots,Rendezvous.prob,Nat.card_eq_fintype_card]
  | succ j ih =>
    let i : Fin (n+2):=⟨j,by omega⟩
    have h : within x y j≤within x y (j+1)+1/(n+2:ℕ):=by
      rw [←Rendezvous.chance_hit n (x i) (y i)]
      apply le_trans _ (Rendezvous.prob_union _ _)
      apply Rendezvous.prob_mono
      intro π good
      by_cases meet : x i=π (y i)
      · exact Or.inr meet
      · left; intro a ha
        have aj:= (mem_filter.1 ha).2
        by_cases ea : a=i
        · simpa [ea] using meet
        · apply good a; apply mem_filter.2; refine ⟨mem_univ _,?_⟩
          have hi : a.val≠j:=fun he ↦ ea (Fin.ext he)
          omega
    rw [Nat.cast_add_one,add_div]; linarith only [ih (by omega),h]

theorem area_floor {n} (w : ScriptLaw n) : 1/2≤blockArea w :=by
  rw [←scalar_average w.val w.property.2 (1/2)]
  apply average_le w.val w.property.1
  intro x y
  have h:=sum_le_sum (s:=univ) (fun i : Fin (n+2) ↦ fun _ ↦ mul_le_mul_of_nonneg_left (prefix_linear x y i.isLt.le) (show 0≤(1/(n+2:ℕ):ℝ) by positivity))
  rw [RendezvousEpoch.mixed_area (by omega)] at h
  change 1/2≤∑ i : Fin (n+2),(1/(n+2:ℕ):ℝ)*within x y i.val
  linarith only [h,show 0≤(1/(n+2:ℕ):ℝ) by positivity]

end
end RendezvousEpoch

module

public import GridBridge
public import Bins

/-! The complete quantitative lower bound, using the first and second time
windows together in the expectation of every actual prefix strategy. -/
public section
namespace Rendezvous
noncomputable section
open scoped ENNReal BigOperators
open Finset Filter RendezvousTail RendezvousBins

@[expose] def afterHeight (j : ℕ) : ℝ := (extraHeight (65+j):ℝ)/100000

theorem after_sum : ∑ j ∈ range 64, afterHeight j = 5930/100000 := by
  have h : (∑ j ∈ range 64, (extraHeight (65+j):ℝ)) = 5930 := by exact_mod_cast extra_area
  simp only [afterHeight,div_eq_mul_inv,← sum_mul,h]

theorem both_windows (n : ℕ) (ε : ℝ) (early : ∀ S : Strategy n, ∀ j < 2048,
    gridHeight j - ε ≤ survival S ((j+1)*(n+2)/1024))
    (late : ∀ S : Strategy n, ∀ j < 64,
    afterHeight j - ε ≤ survival S ((65+j)*(n+2)/32)) :
    ENNReal.ofReal (((n+2)/1024 : ℕ) * (69327992/100000 - 4096*ε)) ≤ value n := by
  unfold value; apply le_iInf; intro S
  let w := (n+2)/1024
  have e := grid_rectangles (survival_antitone S) w 2048
  have l := grid_rectangles (f := fun j ↦ survival S (2048*w+j))
    (fun a b h ↦ survival_antitone S (Nat.add_le_add_left h _)) (32*w) 64
  have he : w * (69138232/100000-2048*ε) ≤ ∑ j ∈ range (2048*w), survival S j := by
    apply le_trans _ e; apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg w)
    have hh : ∑ j ∈ range 2048, (gridHeight j-ε) = 69138232/100000-2048*ε := by
      rw [sum_sub_distrib,real_grid_sum]; simp
    rw [← hh]; apply sum_le_sum; intro j hj
    refine (early S j (mem_range.mp hj)).trans (survival_antitone S ?_)
    apply (Nat.le_div_iff_mul_le (by decide : 0<1024)).2
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have hl : (32*w:ℕ) * (5930/100000-64*ε) ≤
      ∑ j ∈ range (64*(32*w)), survival S (2048*w+j) := by
    apply le_trans _ l; apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hh : ∑ j ∈ range 64, (afterHeight j-ε) = 5930/100000-64*ε := by
      rw [sum_sub_distrib,after_sum]; simp
    rw [← hh]; apply sum_le_sum; intro j hj
    refine (late S j (mem_range.mp hj)).trans (survival_antitone S ?_)
    apply (Nat.le_div_iff_mul_le (by decide : 0<32)).2
    calc _ = (65+j)*(w*1024) := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  apply le_trans _ (ofReal_partial S (2048*w+64*(32*w)))
  apply ENNReal.ofReal_le_ofReal; rw [sum_range_add]
  push_cast at hl
  change (w:ℝ)*(69327992/100000-4096*ε) ≤ _
  linarith only [he,hl]

/-- At this interface each late grid point is an independently proved
lower bound on the actual survival function, before any expectation is averaged. -/
def LateGrid : Prop := ∀ ε : ℝ, 0<ε → ∀ j : Fin 64, ∀ᶠ n : ℕ in atTop,
  ∀ S : Strategy n, afterHeight j - ε ≤ survival S ((65+j.val)*(n+2)/32)

@[expose] def lateTime (j : Fin 64) : ℚ := (65+j.val:ℕ)/32

/-- The shape of the late survival estimate at a concrete time and bin count. -/
@[expose] def BinnedLate : Prop := ∀ ε : ℝ, 0<ε → ∀ j : Fin 64, ∀ L : Fin 33, 0<L.val →
  ∀ᶠ n : ℕ in atTop, ∀ S : Strategy n,
  let t := (lateTime j:ℝ)
  Real.exp (-t)/(L.val:ℝ)*max 0 ((1-t/4)^2-t^2/(4*(L.val:ℝ)^2))-ε ≤
    survival S ((65+j.val)*(n+2)/32)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem witness : ∀ j : Fin 64, extraHeight (65+j.val) ≤ 0 ∨
    ∃ L : Fin 33, 0<L.val ∧
    (extraHeight (65+j.val):ℚ)/100000 ≤
      rExp (lateTime j)/(L.val:ℚ)*max 0 ((1-lateTime j/4)^2-(lateTime j)^2/(4*(L.val:ℚ)^2)) := by
  decide +kernel

theorem late_from_binned (h : BinnedLate) : LateGrid := by
  intro ε hε j
  rcases witness j with hzero | ⟨L,hL,hw⟩
  · apply Filter.Eventually.of_forall; intro n S
    have hz : (extraHeight (65+j.val):ℝ) ≤ 0 := by exact_mod_cast hzero
    unfold afterHeight; linarith [survival_nonneg S ((65+j.val)*(n+2)/32)]
  · filter_upwards [h ε hε j L hL] with n hn
    intro S
    let t : ℝ := lateTime j
    have hnS := hn S
    change Real.exp (-t)/(L.val:ℝ)*max 0 ((1-t/4)^2-t^2/(4*(L.val:ℝ)^2))-ε ≤ _ at hnS
    have h0 : 0≤t := by dsimp [t,lateTime]; push_cast; positivity
    have hu : t < 16 := by
      have hj : (j.val:ℝ)<64 := by exact_mod_cast j.isLt
      dsimp [t,lateTime]; push_cast; linarith
    have hd : ((rExp (lateTime j):ℚ):ℝ) = expLower t := by simp [t,rExp,expLower]
    have hwr : afterHeight j ≤ ((rExp (lateTime j):ℚ):ℝ)/(L.val:ℝ)*
        max 0 ((1-t/4)^2-t^2/(4*(L.val:ℝ)^2)) := by
      dsimp only [afterHeight,t]; exact_mod_cast hw
    rw [hd] at hwr
    have hex := div_le_div_of_nonneg_right (expLower_valid_full h0 hu) (Nat.cast_nonneg L.val)
    have hk := mul_le_mul_of_nonneg_right hex (le_max_left 0 ((1-t/4)^2-t^2/(4*(L.val:ℝ)^2)))
    linarith only [hwr,hk,hnS]

theorem complete_lower_from_grids (hearly : GridTailInput) (hlate : LateGrid)
    (c : ℝ) (hc : c < 69327992/102400000) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c*(n+2:ℕ)) ≤ value n := by
  let C : ℝ := 69327992/102400000
  let ε : ℝ := min ((C-c)/16) (C/16)
  have hC : 0<C := by norm_num [C]
  have hε : 0<ε := lt_min (by dsimp [C]; linarith) (by positivity)
  have hε₁ : ε ≤ (C-c)/16 := min_le_left _ _
  have hε₂ : ε ≤ C/16 := min_le_right _ _
  change c < C at hc
  have hscale : ε*16 ≤ C-c := (le_div_iff₀ (by norm_num : (0:ℝ)<16)).1 hε₁
  have hgap : 0 < C-4*ε-c := by linarith only [hscale,hε]
  have coef : 0 ≤ 69327992/100000-4096*ε := by dsimp [C] at hε₂; linarith
  obtain ⟨k,hk⟩ := exists_nat_ge ((69327992/100000:ℝ)/(C-4*ε-c))
  have hbig := (div_le_iff₀ hgap).1 hk
  have hu := (eventually_all (ι := Fin 2048)).2 (hearly ε hε)
  have hv := (eventually_all (ι := Fin 64)).2 (hlate ε hε)
  filter_upwards [hu,hv,eventually_ge_atTop k] with n h₁ h₂ hn
  apply le_trans _ (both_windows n ε (fun S j hj ↦ h₁ ⟨j,hj⟩ S) (fun S j hj ↦ h₂ ⟨j,hj⟩ S))
  apply ENNReal.ofReal_le_ofReal
  have hwidth₀ := Nat.lt_mul_div_succ (n+2) (by decide : 0<1024)
  have hwidth : ((n+2:ℕ):ℝ) < 1024 * (((n+2)/1024:ℕ)+1:ℝ) := by exact_mod_cast hwidth₀
  have hn' : (k:ℝ) ≤ ((n+2:ℕ):ℝ) := by exact_mod_cast (show k≤n+2 by omega)
  have hw : ((n+2:ℕ):ℝ)/1024-1 ≤ (((n+2)/1024:ℕ):ℝ) := by linarith
  have harea := mul_le_mul_of_nonneg_right hw coef
  have hsize := mul_le_mul_of_nonneg_right hn' hgap.le
  dsimp [C] at hsize hbig
  nlinarith only [harea,hbig,hsize,hε]

/-- Both finite time windows now apply to the same unrestricted value. -/
theorem complete_lower_from_dani_and_bins (hd : DaniTailInputs) (hb : BinnedLate)
    (c : ℝ) (hc : c < 69327992/102400000) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c*(n+2:ℕ)) ≤ value n :=
  complete_lower_from_grids (bridge_inputs hd) (late_from_binned hb) c hc

end
end Rendezvous

module

public import Target
public import TailBound
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! From actual unrestricted prefix laws to a lower bound on the game value.
The only external input in the final transfer is a uniform lower tail estimate
at each of the finitely many deadlines. -/
public section
namespace Rendezvous
noncomputable section
open scoped ENNReal BigOperators
open Finset Filter

private theorem prob_mono {α : Type*} [Fintype α] {p q : α → Prop}
    (h : ∀ x, p x → q x) : prob p ≤ prob q := by
  classical
  unfold prob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Nat.card_le_card_of_injective
    (fun x : {x // p x} ↦ (⟨x.1,h x.1 x.2⟩ : {x // q x}))
    (fun _ _ hxy ↦ Subtype.ext (congrArg (fun z : {x // q x} ↦ z.val) hxy))

private theorem sum_extend (n k : ℕ) (f : Prefix n (k+1) → ℝ) :
    ∑ x, f x = ∑ x : Prefix n k, ∑ a : Location n, f (Fin.snoc x a) := by
  let e : (Prefix n k × Location n) ≃ Prefix n (k+1) :=
    (Equiv.prodComm ..).trans (Fin.snocEquiv (fun _ ↦ Location n))
  rw [← e.sum_comp f, Fintype.sum_prod_type]
  rfl

private def prefixProb {n k} (x y : Prefix n k) : ℝ :=
  prob (fun π : Renaming n ↦ ∀ i, x i ≠ π (y i))

private theorem extend_decreases {n k} (x y : Prefix n k) (a b : Location n) :
    prefixProb (Fin.snoc x a) (Fin.snoc y b) ≤ prefixProb x y := by
  apply prob_mono
  intro π h i
  simpa using h i.castSucc


private theorem prob_union {α : Type*} [Fintype α] (p q : α → Prop) :
    prob (fun x ↦ p x ∨ q x) ≤ prob p + prob q := by
  classical
  unfold prob
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [Nat.card_eq_fintype_card]
  exact_mod_cast Fintype.card_subtype_or p q

theorem chance_hit (n) (a b : Location n) :
    prob (fun π : Renaming n ↦ a = π b) = 1 / (n+2 : ℕ) := by
  classical
  let swap := Equiv.swap (0 : Location n) b
  let sh : Renaming n ≃ Renaming n :=
    { toFun := fun π ↦ swap.trans π
      invFun := fun π ↦ swap.symm.trans π
      left_inv := fun π ↦ Equiv.ext (fun i ↦ by simp)
      right_inv := fun π ↦ Equiv.ext (fun i ↦ by simp) }
  let e := sh.trans (Equiv.Perm.decomposeFin (n := n+1))
  have h : ∀ π : Renaming n, a = π b ↔ (e π).1 = a ∧ True := by
    intro π
    have h₁ : (sh π) 0 = (e π).1 := by
      let dec := Equiv.Perm.decomposeFin (n := n+1)
      calc (sh π) 0 = (dec.symm (dec (sh π))) 0 := by rw [dec.symm_apply_apply]
           _ = _ := Equiv.Perm.decomposeFin_symm_apply_zero _ _
    have h₂ : (sh π) 0 = π b := by simp [sh,swap]
    rw [← h₁,h₂]
    simp [eq_comm]
  rw [prob_congr e (q := fun x ↦ x.1 = a ∧ True) h,
      prob_prod (fun i : Location n ↦ i = a) (fun _ ↦ True)]
  simp [prob,Nat.card_eq_fintype_card]

private theorem project_prefix {n k} (S : Strategy n)
    (f : Prefix n k → Prefix n k → ℝ) :
    (∑ x : Prefix n (k+1), ∑ y : Prefix n (k+1),
      S.mass _ x * S.mass _ y * f (Fin.init x) (Fin.init y)) =
    ∑ x : Prefix n k, ∑ y, S.mass _ x * S.mass _ y * f x y := by
  rw [sum_extend n k]
  apply sum_congr rfl; intro x _
  simp_rw [sum_extend n k (f := fun y ↦ S.mass _ _ * S.mass _ y * f _ (Fin.init y))]
  rw [sum_comm]
  apply sum_congr rfl; intro y _
  simp_rw [Fin.init_snoc, mul_assoc, ← mul_sum, ← sum_mul, S.consistent]

private theorem prefix_step_loss {n k} (x y : Prefix n (k+1)) :
    prefixProb (Fin.init x) (Fin.init y) ≤ prefixProb x y + 1/(n+2 : ℕ) := by
  let a := x (Fin.last k)
  let b := y (Fin.last k)
  rw [← chance_hit n a b]
  apply le_trans _ (prob_union _ _)
  apply prob_mono
  intro π h
  by_cases hab : a = π b
  · exact Or.inr hab
  · apply Or.inl
    intro i
    exact Fin.lastCases hab (fun j ↦ h j) i

theorem survival_step_loss {n} (S : Strategy n) (k) :
    survival S k ≤ survival S (k+1) + 1/(n+2 : ℕ) := by
  change (∑ x : Prefix n k, ∑ y, S.mass k x * S.mass k y * prefixProb x y) ≤ _
  rw [← project_prefix S]
  calc
    _ ≤ ∑ x : Prefix n (k+1), ∑ y, S.mass _ x * S.mass _ y *
       (prefixProb x y + 1/(n+2 : ℕ)) := by
      apply sum_le_sum; intro x _
      apply sum_le_sum; intro y _
      apply mul_le_mul_of_nonneg_left (prefix_step_loss x y)
      exact mul_nonneg (S.nonneg ..) (S.nonneg ..)
    _ = _ := by
      simp only [mul_add, sum_add_distrib, mul_assoc, ← mul_sum, ← sum_mul,S.total, one_mul]
      simp [survival,prefixProb,Finset.mul_sum,mul_assoc]

theorem survival_later_loss {n} (S : Strategy n) (k d : ℕ) :
    survival S k ≤ survival S (k+d) + d/(n+2 : ℕ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hs := survival_step_loss S (k+d)
    rw [Nat.add_succ, Nat.cast_succ, add_div]
    linarith only [ih,hs]

theorem survival_nonneg {n} (S : Strategy n) (k) : 0 ≤ survival S k := by
  apply sum_nonneg; intro x _
  apply sum_nonneg; intro y _
  exact mul_nonneg (mul_nonneg (S.nonneg k x) (S.nonneg k y))
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem survival_antitone {n} (S : Strategy n) : Antitone (survival S) := by
  apply antitone_nat_of_succ_le
  intro k
  change (∑ x, ∑ y, S.mass _ x * S.mass _ y * prefixProb x y) ≤
    ∑ x : Prefix n k, ∑ y, S.mass k x * S.mass k y * prefixProb x y
  rw [sum_extend n (k := k)]
  apply sum_le_sum; intro x _
  simp_rw [sum_extend n (k := k) (f := fun y ↦ S.mass (k+1) _ * S.mass _ y * prefixProb _ y)]
  rw [sum_comm]
  apply sum_le_sum; intro y _
  calc
    _ ≤ ∑ a : Location n, ∑ b : Location n,
          S.mass (k+1) (Fin.snoc x a) * S.mass (k+1) (Fin.snoc y b) * prefixProb x y := by
        apply sum_le_sum; intro a _
        apply sum_le_sum; intro b _
        exact mul_le_mul_of_nonneg_left (extend_decreases x y a b)
          (mul_nonneg (S.nonneg ..) (S.nonneg ..))
    _ = _ := by
        simp_rw [mul_assoc, ← mul_sum, ← sum_mul, S.consistent]

theorem grid_rectangles {f : ℕ → ℝ} (hf : Antitone f) (width count : ℕ) :
    width * (∑ j ∈ range count, f ((j+1)*width)) ≤ ∑ j ∈ range (count*width), f j := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [sum_range_succ, Nat.succ_mul, sum_range_add f (count*width) width, mul_add]
    apply add_le_add ih
    calc
      _ = ∑ _j ∈ range width, f ((count+1)*width) := by simp [Nat.add_mul]
      _ ≤ _ := by
        apply sum_le_sum; intro j hj
        apply hf
        rw [Nat.succ_mul]
        exact Nat.add_le_add_left (mem_range.mp hj).le _

theorem ofReal_partial {n} (S : Strategy n) (m : ℕ) :
    ENNReal.ofReal (∑ j ∈ range m, survival S j) ≤ expected S := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ survival_nonneg S j)]
  exact sum_le_tsum _

open RendezvousTail

def gridHeight (j : ℕ) : ℝ := (height (j+1) : ℝ)/100000

theorem real_grid_sum : ∑ j ∈ range 2048, gridHeight j = 69138232/100000 := by
  have h : (∑ j ∈ range 2048, (height (j+1):ℝ)) = 69138232 := by
    exact_mod_cast integer_area
  unfold gridHeight
  simp only [div_eq_mul_inv, ← sum_mul, h]

/-- In this formula the division calculating width is natural number division. -/
theorem finite_grid_transfer (n : ℕ) (ε : ℝ)
    (h : ∀ S : Strategy n, ∀ j < 2048,
       gridHeight j - ε ≤ survival S ((j+1)*(n+2)/1024)) :
    ENNReal.ofReal (((n+2)/1024 : ℕ) * (69138232/100000 - 2048*ε)) ≤ value n := by
  unfold value
  apply le_iInf
  intro S
  let width := (n+2)/1024
  have hr := grid_rectangles (survival_antitone S) width 2048
  apply le_trans _ (ofReal_partial S (2048*width))
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ hr
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg width)
  rw [← real_grid_sum]
  have hsum : ∑ j ∈ range 2048, (gridHeight j - ε) =
      (∑ j ∈ range 2048, gridHeight j) - 2048*ε := by simp [sum_sub_distrib]
  rw [← hsum]
  apply sum_le_sum
  intro j hj
  refine (h S j (mem_range.mp hj)).trans (survival_antitone S ?_)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 1024)).2
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

/-- Explicit finite-time interface for the cited asymptotic probability bounds.
The quantifier over unbounded-memory strategies is inside the eventual quantifier. -/
@[expose] def GridTailInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ j : Fin 2048, ∀ᶠ n : ℕ in atTop,
    ∀ S : Strategy n, gridHeight j - ε ≤ survival S (((j:ℕ)+1)*(n+2)/1024)

@[expose] def timeAt (j : ℕ) : ℝ := (j+1:ℕ)/1024

/-- The two published probability inputs. The first is Dani et al.'s optimum for
0<t≤1 (equations 9–11); the second is their Lemma 4, equation (6), for 1<t≤2.
We only need their specializations to this fixed grid. -/
structure DaniTailInputs : Prop where
  short : ∀ ε : ℝ, 0 < ε → ∀ j : Fin 2048, (j:ℕ)<1024 → ∀ᶠ n : ℕ in atTop,
    ∀ S : Strategy n, ∃ p : ℝ, p ∈ Set.Icc (0:ℝ) 1 ∧
      p^2 + 2*p*(1-p)*(1-timeAt j) + (1-p)^2 * Real.exp (-timeAt j) - ε ≤
        survival S (((j:ℕ)+1)*(n+2)/1024)
  long : ∀ ε : ℝ, 0 < ε → ∀ j : Fin 2048, 1024≤(j:ℕ) → ∀ᶠ n : ℕ in atTop,
    ∀ S : Strategy n, Real.exp (-timeAt j)*(1-timeAt j/2)-ε ≤
      survival S (((j:ℕ)+1)*(n+2)/1024)

private theorem timing (j : Fin 2048) : 0 < timeAt j ∧ timeAt j ≤ 2 := by
  unfold timeAt
  have := j.isLt
  constructor
  · positivity
  · norm_cast
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<1024)]
    exact_mod_cast (show j.val+1 ≤ 2*1024 by omega)

private theorem denoms : ∀ j : Fin 1024,
    let t : ℚ := (j.val+1:ℕ)/1024
    0 < 2*t-1+rExp t := by decide +kernel

private theorem real_d (q : ℚ) : ((rExp q : ℚ) : ℝ) = expLower (q:ℝ) := by
  simp [rExp,expLower]

private theorem rounded (j : ℕ) : gridHeight j ≤ ((endpoint (j+1):ℚ):ℝ) := by
  unfold gridHeight height
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<100000)).2
  have h := Rat.floor_le (100000 * endpoint (j+1))
  exact_mod_cast (by simpa [mul_comm] using h :
    ((100000 * endpoint (j+1)).floor : ℚ) ≤ endpoint (j+1) * 100000)

private theorem short_height (j : Fin 2048) (hj : (j:ℕ)<1024) (p : ℝ) :
    gridHeight j ≤ p^2+2*p*(1-p)*(1-timeAt j)+(1-p)^2*Real.exp (-timeAt j) := by
  let t : ℚ := (j.val+1:ℕ)/1024
  have he : endpoint (j+1) = (rExp t-(1-t)^2)/(2*t-1+rExp t) := by
    simp [endpoint,t,show j.val+1≤1024 by omega]
  have hd := denoms ⟨j.val,hj⟩
  change 0 < 2*t-1+rExp t at hd
  have hd' : (0:ℝ) < 2*(t:ℝ)-1+(rExp t:ℝ) := by exact_mod_cast hd
  have ht : (t:ℝ) = timeAt j := by simp [t,timeAt]
  apply le_trans (rounded j)
  rw [he]
  push_cast
  rw [← ht]
  exact first_envelope _ _ _ ((real_d t).le.trans (expLower_valid (ht ▸ (timing j).1.le) (ht ▸ (timing j).2))) hd'

private theorem one_bias : (rExp 1/(1+rExp 1) : ℚ) = endpoint 1024 := by decide +kernel

private theorem final_height (j : Fin 2048) (hj : 1024≤(j:ℕ)) :
    gridHeight j ≤ max 0 (max (1+((endpoint 1024 : ℚ):ℝ)-timeAt j)
      (expLower (timeAt j)*(1-timeAt j/2))) := by
  apply le_trans (rounded j)
  let t : ℚ := (j.val+1:ℕ)/1024
  have he : endpoint (j+1) = max 0 (max (1+rExp 1/(1+rExp 1)-t) (rExp t*(1-t/2))) := by
    simp [endpoint,t,show ¬j.val+1≤1024 by omega]
  rw [he, one_bias]
  push_cast
  simp [t,real_d,timeAt]

private theorem boundary_height (p : ℝ) :
    ((endpoint 1024:ℚ):ℝ) ≤ p^2+(1-p)^2*Real.exp (-1) := by
  have he : endpoint 1024 = (rExp 1-(1-1)^2)/(2*1-1+rExp 1) := by decide +kernel
  rw [he]; push_cast
  simpa using first_envelope 1 (rExp 1 : ℚ) p
    ((real_d 1).le.trans (by simpa using expLower_valid (t:=1) (by norm_num) (by norm_num)))
    (by have : (0:ℝ) < ((rExp 1 : ℚ):ℝ) := by exact_mod_cast (by decide +kernel : 0 < rExp 1)
        linarith)

theorem bridge_inputs (hd : DaniTailInputs) : GridTailInput := by
  intro ε hε j
  by_cases hj : (j:ℕ)<1024
  · filter_upwards [hd.short ε hε j hj] with n hn
    intro S
    obtain ⟨p,_,hp⟩ := hn S
    linarith only [hp,short_height j hj p]
  · have hge : 1024 ≤ (j:ℕ) := by omega
    let last : Fin 2048 := ⟨1023,by decide⟩
    filter_upwards [hd.long ε hε j hge,hd.short ε hε last (by decide)] with n hn hb
    intro S
    obtain ⟨p,_,hp⟩ := hb S
    have htime1 : timeAt last = 1 := by norm_num [timeAt,last]
    have hboundary : ((endpoint 1024 : ℚ):ℝ)-ε ≤ survival S (n+2) := by
      have hclock : (last.val+1)*(n+2)/1024 = n+2 := by simp [last]
      rw [htime1,hclock] at hp; simp at hp
      linarith only [hp,boundary_height p]
    let N := n+2
    let deadline := (j.val+1)*N/1024
    have hN : 0 < N := by dsimp [N]; omega
    have hav : N≤deadline := (Nat.le_div_iff_mul_le (by decide)).2
      (by nlinarith only [hge, Nat.zero_le N, Nat.mul_le_mul_right N hge])
    have hlen : (deadline:ℝ) ≤ timeAt j*(N:ℝ) := by
      unfold deadline timeAt
      have hh : (((j.val+1)*N/1024:ℕ):ℝ) ≤ (((j.val+1)*N:ℕ):ℝ)/1024 := Nat.cast_div_le
      push_cast at hh ⊢
      linarith only [hh]
    have after := survival_later_loss S N (deadline-N)
    rw [Nat.add_sub_of_le hav, Nat.cast_sub hav] at after
    have loss : ((deadline:ℝ)-N)/(n+2:ℕ) ≤ timeAt j - 1 := by
      rw [div_le_iff₀ (by positivity)]
      change (deadline:ℝ)-N ≤ (timeAt j-1)*(N:ℝ)
      linarith only [hlen]
    have near : 1+((endpoint 1024 : ℚ):ℝ)-timeAt j ≤ survival S deadline+ε := by
      change ((endpoint 1024 : ℚ):ℝ)-ε ≤ survival S N at hboundary
      linarith only [hboundary,after,loss]
    have hz := survival_nonneg S deadline
    have hl := hn S
    have ht := timing j
    have hfar := mul_le_mul_of_nonneg_right (expLower_valid ht.1.le ht.2) (show 0≤1-timeAt j/2 by linarith)
    have lmax : max 0 (max (1+((endpoint 1024 : ℚ):ℝ)-timeAt j)
      (expLower (timeAt j)*(1-timeAt j/2))) ≤ survival S deadline+ε := by
      refine max_le (by linarith only [hz,hε]) (max_le near ?_)
      change Real.exp (-timeAt j)*(1-timeAt j/2)-ε ≤ survival S deadline at hl
      linarith only [hfar,hl]
    have hfinal := (final_height j hge).trans lmax
    exact sub_le_iff_le_add.mpr hfinal


theorem unrestricted_lower_from_grid (hin : GridTailInput) (c : ℝ)
    (hc : c < 69138232/102400000) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c*(n+2:ℕ)) ≤ value n := by
  let C : ℝ := 69138232/102400000
  let ε : ℝ := min ((C-c)/8) (C/8)
  have hC : 0 < C := by norm_num [C]
  have he : 0 < ε := lt_min (by dsimp [C]; linarith) (by positivity)
  have he₁ : ε ≤ (C-c)/8 := min_le_left _ _
  have he₂ : ε ≤ C/8 := min_le_right _ _
  change c < C at hc
  have h1 : ε*8 ≤ C-c := (le_div_iff₀ (by norm_num : (0:ℝ) < 8)).1 he₁
  have gap : 0 < C-2*ε-c := by linarith only [h1,he]
  have coef : 0 ≤ 69138232/100000 - 2048*ε := by change ε ≤ _ at he₂; dsimp [C] at he₂; linarith
  obtain ⟨k,hk⟩ := exists_nat_ge ((69138232/100000 : ℝ)/(C-2*ε-c))
  have hbig : (69138232/100000 : ℝ) ≤ k*(C-2*ε-c) := (div_le_iff₀ gap).1 hk
  have hu := (eventually_all (ι := Fin 2048)).2 (hin ε he)
  filter_upwards [hu,eventually_ge_atTop k] with n hgrid hn
  apply le_trans _ (finite_grid_transfer n ε (fun S j hj ↦ hgrid ⟨j,hj⟩ S))
  apply ENNReal.ofReal_le_ofReal
  have hwidth₀ := Nat.lt_mul_div_succ (n+2) (by decide : 0 < 1024)
  have hwidth : ((n+2:ℕ):ℝ) < 1024 * (((n+2)/1024:ℕ)+1:ℝ) := by exact_mod_cast hwidth₀
  have hn' : (k:ℝ) ≤ ((n+2:ℕ):ℝ) := by exact_mod_cast (show k ≤ n+2 by omega)
  have hw : ((n+2:ℕ):ℝ)/1024 - 1 ≤ (((n+2)/1024:ℕ):ℝ) := by linarith
  have harea := mul_le_mul_of_nonneg_right hw coef
  have hsize := mul_le_mul_of_nonneg_right hn' gap.le
  have hcst : (69138232/100000:ℝ)=1024*C := by norm_num [C]
  dsimp [C] at hsize hbig
  nlinarith only [harea, hbig, hsize, he]

theorem unrestricted_lower_from_dani (hd : DaniTailInputs) (c : ℝ)
    (hc : c < 69138232/102400000) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c*(n+2:ℕ)) ≤ value n :=
  unrestricted_lower_from_grid (bridge_inputs hd) c hc

end
end Rendezvous

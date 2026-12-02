module

public import HeavyBoard
public import PhysicalBins

/-! The forbidden board and all heavy/light parameters built from actual
schedules, including the same waiting indicator used by the main theorem. -/
public section
namespace RendezvousPaths
open Finset Rendezvous RendezvousSparse RendezvousHeavy RendezvousBins

@[expose] def count {M T : ℕ} (x : Fin T → Fin M) (r : Fin M) := (univ.filter fun i ↦ x i=r).card
@[expose] def heavy {M T : ℕ} (x : Fin T → Fin M) := univ.filter fun r ↦ M^2 < (count x r)^3
@[expose] def board {M T : ℕ} (x y : Fin T → Fin M) := univ.image fun i ↦ (x i,y i)

theorem board_card {M T : ℕ} (x y : Fin T → Fin M) : (board x y).card≤T :=
  (card_image_le).trans_eq (by simp)

theorem row_card {M T : ℕ} (x y : Fin T → Fin M) (r : Fin M) :
    ((board x y).filter (fun e ↦ e.1=r)).card ≤ count x r := by
  let s := univ.filter (fun i ↦ x i=r)
  apply (card_le_card (t := s.image (fun i ↦ (x i,y i))) ?_).trans card_image_le
  intro e he; obtain ⟨hb,hr⟩ := mem_filter.1 he
  obtain ⟨i,_,rfl⟩ := mem_image.1 hb
  exact mem_image.2 ⟨i,mem_filter.2 ⟨mem_univ _,hr⟩,rfl⟩

theorem column_card {M T : ℕ} (x y : Fin T → Fin M) (c : Fin M) :
    ((board x y).filter (fun e ↦ e.2=c)).card ≤ count y c := by
  let s := univ.filter (fun i ↦ y i=c)
  apply (card_le_card (t := s.image (fun i ↦ (x i,y i))) ?_).trans card_image_le
  intro e he; obtain ⟨hb,hc⟩ := mem_filter.1 he
  obtain ⟨i,_,rfl⟩ := mem_image.1 hb
  exact mem_image.2 ⟨i,mem_filter.2 ⟨mem_univ _,hc⟩,rfl⟩

private theorem star_rows_one {M T : ℕ} (x y : Fin T → Fin M) (C : Finset (Fin M)) (r : Fin M) :
    (rowStars (board x y) C r).card ≤ (univ.filter fun i ↦ x i=r ∧ y i∉C).card := by
  apply (card_le_card (t := (univ.filter fun i ↦ x i=r ∧ y i∉C).image y) ?_).trans card_image_le
  intro c hc; obtain ⟨hb,hc⟩ := (mem_filter.1 hc).2
  obtain ⟨i,_,hi⟩ := mem_image.1 hb
  obtain ⟨hx,hy⟩ := Prod.mk.inj hi
  exact mem_image.2 ⟨i,mem_filter.2 ⟨mem_univ _,hx,hy ▸ hc⟩,hy⟩

private theorem star_cols_one {M T : ℕ} (x y : Fin T → Fin M) (R : Finset (Fin M)) (c : Fin M) :
    (colStars (board x y) R c).card ≤ (univ.filter fun i ↦ y i=c ∧ x i∉R).card := by
  apply (card_le_card (t := (univ.filter fun i ↦ y i=c ∧ x i∉R).image x) ?_).trans card_image_le
  intro r hr; obtain ⟨hb,hr⟩ := (mem_filter.1 hr).2
  obtain ⟨i,_,hi⟩ := mem_image.1 hb
  obtain ⟨hx,hy⟩ := Prod.mk.inj hi
  exact mem_image.2 ⟨i,mem_filter.2 ⟨mem_univ _,hy,hx ▸ hr⟩,hx⟩

private theorem count_directions {M T : ℕ} (x y : Fin T → Fin M) (R C : Finset (Fin M)) :
    (∑ r : R, (univ.filter fun i ↦ x i=r.val ∧ y i∉C).card) =
      ∑ i, if x i∈R ∧ y i∉C then 1 else 0 := by
  simp_rw [card_filter]; rw [sum_comm]; apply sum_congr rfl; intro i _
  by_cases hC : y i∈C
  · simp [hC]
  · by_cases hR : x i∈R
    · let r₀ : R := ⟨x i,hR⟩
      have he (r : R) : x i=r.val ↔ r₀=r := by simp [r₀,Subtype.ext_iff]
      simp [hR,hC,he]
    · have he (r : R) : x i≠r.val := fun hh ↦ hR (hh ▸ r.property)
      simp [hR,hC,he]

private theorem bit_as_heavy {n T} (x : Prefix n T) (i : Fin T) :
    bitReal i x = if x i∈heavy x then (1:ℝ) else 0 := by
  have he : x i∈heavy x ↔ (n+2)^2<((univ.filter (fun j ↦ x j=x i)).card)^3 := by
    exact ⟨fun h ↦ (mem_filter.1 h).2,fun h ↦ mem_filter.2 ⟨mem_univ _,h⟩⟩
  unfold bitReal waitBit
  by_cases h : x i∈heavy x
  · simp [h,he.mp h]
  · simp [h]; exact Nat.le_of_not_gt (fun hh ↦ h (he.mpr hh))

theorem mixed_count {n T : ℕ} (x y : Prefix n T) :
    mixed (n+2:ℕ) bitReal x y =
      ((∑ i, if x i∈heavy x ∧ y i∉heavy y then 1 else 0 : ℕ):ℝ)/(n+2:ℕ) := by
  unfold mixed; congr 1; push_cast; apply sum_congr rfl; intro i _
  rw [bit_as_heavy,bit_as_heavy]
  by_cases hx : x i∈heavy x <;> by_cases hy : y i∈heavy y <;> simp [hx,hy]

theorem kernel_unit {n T : ℕ} (x y : Prefix n T) : 0≤kernel x y ∧ kernel x y≤1 := by
  unfold kernel; rw [mixed_count,mixed_count]
  constructor
  · exact mul_nonneg (le_max_left ..) (le_max_left ..)
  · have bound (a : ℕ) : max 0 (1-(a:ℝ)/(n+2:ℕ)) ≤ 1 := by
      apply max_le (by norm_num); linarith [div_nonneg (Nat.cast_nonneg (α:=ℝ) a) (show (0:ℝ)≤(n+2:ℕ) by positivity)]
    exact (mul_le_mul (bound _) (bound _) (le_max_left ..) (by norm_num)).trans_eq (one_mul _)

theorem actual_star {n T : ℕ} (x y : Prefix n T) :
    kernel x y ≤
      max 0 (1-(∑ r : heavy x,(rowStars (board x y) (heavy y) r.val).card:ℕ)/((n+2:ℕ):ℝ))*
      max 0 (1-(∑ c : heavy y,(colStars (board x y) (heavy x) c.val).card:ℕ)/((n+2:ℕ):ℝ)) := by
  have h₁ := (sum_le_sum (s := (univ:Finset (heavy x))) (fun r _ ↦ star_rows_one x y (heavy y) r.val)).trans_eq
    (count_directions x y (heavy x) (heavy y))
  have h₂ := (sum_le_sum (s := (univ:Finset (heavy y))) (fun c _ ↦ star_cols_one x y (heavy x) c.val)).trans_eq
    (count_directions y x (heavy y) (heavy x))
  unfold kernel; rw [mixed_count,mixed_count]
  apply mul_le_mul (max_le_max_left _ (sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast h₁) (by positivity)) _))
    (max_le_max_left _ (sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast h₂) (by positivity)) _))
    (le_max_left ..) (le_max_left ..)

/-- Every prefix has just T visits in total. -/
theorem sum_counts {M T : ℕ} (x : Fin T → Fin M) : ∑ r,count x r=T := by
  simp only [count,card_filter]; rw [sum_comm]; simp

/-- An elementary cube shell avoids importing any real fractional power. -/
theorem cube_shell (M : ℕ) : ∃ L, L^3≤M ∧ M<(L+1)^3 := by
  induction M with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ M ih =>
    obtain ⟨L, hlo, hhi⟩ := ih
    by_cases h : M+1<(L+1)^3
    · exact ⟨L,by omega,h⟩
    · exact ⟨L+1,by omega,by have hh : (L+1)^3<(L+1+1)^3 := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide); omega⟩

/-- An unmarked label is visited fewer than (L+1)² times; a marked label
uses at least L² visits. -/
theorem degree_shell {M T L : ℕ} (x : Fin T → Fin M) (hlo : L^3≤M) (hhi : M<(L+1)^3) :
    (∀ r∉heavy x, count x r ≤ (L+1)^2) ∧ (heavy x).card*L^2 ≤ T := by
  constructor
  · intro r hr
    have hc : (count x r)^3 ≤ M^2 := Nat.le_of_not_gt (fun hh ↦ hr (mem_filter.2 ⟨mem_univ _,hh⟩))
    have ht : M^2<((L+1)^2)^3 := by
      simpa [← pow_mul] using Nat.pow_lt_pow_left hhi (by decide : 2≠0)
    by_contra! hn
    have hh := Nat.pow_le_pow_left hn.le 3
    omega
  · have hh (r : Fin M) (hr : r∈heavy x) : L^2≤count x r := by
      have h₁ : (L^2)^3≤M^2 := by simpa [← pow_mul] using Nat.pow_le_pow_left hlo 2
      by_contra! hn
      have hh := Nat.pow_le_pow_left hn.le 3
      have hc : M^2 < (count x r)^3 := (mem_filter.1 hr).2
      omega
    calc _ = ∑ _r ∈ heavy x,L^2 := by simp
         _ ≤ ∑ r∈heavy x,count x r := sum_le_sum hh
         _ ≤ ∑ r,count x r := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
         _ = _ := sum_counts x

end RendezvousPaths

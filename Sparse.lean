module

public import Rendezvous
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Finite, explicit bounds on ordered r-rook placements in a forbidden board.
Each recursion chooses the next edge and removes its two occupied lines. -/
public section
namespace RendezvousSparse
open Finset
abbrev Edge (N : ℕ) := Fin N × Fin N

def safe {N} (S : Finset (Edge N)) (x : Edge N) : Finset (Edge N) :=
  S.filter (fun e ↦ e.1 ≠ x.1 ∧ e.2 ≠ x.2)

@[expose] def bounded {N} (S : Finset (Edge N)) (D : ℕ) : Prop :=
  (∀ i, (S.filter (fun e ↦ e.1 = i)).card ≤ D) ∧
  (∀ j, (S.filter (fun e ↦ e.2 = j)).card ≤ D)

private theorem bounded_sub {N D} {S U : Finset (Edge N)} (hu : U ⊆ S)
    (h : bounded S D) : bounded U D :=
  ⟨fun i ↦ (card_le_card (filter_subset_filter _ hu)).trans (h.1 i),
   fun j ↦ (card_le_card (filter_subset_filter _ hu)).trans (h.2 j)⟩

theorem delete_two_lines {N D} (S : Finset (Edge N)) (h : bounded S D) (x : Edge N) :
    S.card - 2*D ≤ (safe S x).card := by
  let bad := fun e : Edge N ↦ e.1 = x.1 ∨ e.2 = x.2
  have hu : S.filter bad ⊆ S.filter (fun e ↦ e.1 = x.1) ∪
      S.filter (fun e ↦ e.2 = x.2) := by
    intro e he
    rcases mem_filter.1 he with ⟨hS, hbad⟩
    rcases hbad with h1 | h2
    · exact mem_union_left _ (mem_filter.mpr ⟨hS,h1⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hS,h2⟩)
  have hb := (card_le_card hu).trans (card_union_le _ _)
  have hc := card_filter_add_card_filter_not (s := S) (p := bad)
  have hg : S.filter (fun e ↦ ¬bad e) = safe S x := by
    ext e; simp [bad,safe]
  rw [hg] at hc
  have h1 := h.1 x.1
  have h2 := h.2 x.2
  omega

def ordered {N : ℕ} : ℕ → Finset (Edge N) → ℕ
  | 0, _ => 1
  | r+1, S => ∑ x ∈ S, ordered r (safe S x)

def lowerProduct : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | r+1, m, maxLoss => m * lowerProduct r (m-maxLoss) maxLoss

private theorem lower_mono (r m M C : ℕ) (hm : m≤M) :
    lowerProduct r m C ≤ lowerProduct r M C := by
  induction r generalizing m M with
  | zero => simp [lowerProduct]
  | succ r ih =>
    exact Nat.mul_le_mul hm (ih _ _ (Nat.sub_le_sub_right hm C))

theorem finite_rook_bounds {N D} (S : Finset (Edge N)) (h : bounded S D) (r : ℕ) :
    lowerProduct r S.card (2*D) ≤ ordered r S ∧ ordered r S ≤ S.card^r := by
  induction r generalizing S with
  | zero => simp [ordered,lowerProduct]
  | succ r ih =>
    change S.card * lowerProduct r (S.card-2*D) (2*D) ≤ ∑ x ∈ S, ordered r (safe S x) ∧
      ∑ x ∈ S, ordered r (safe S x) ≤ S.card ^ (r+1)
    constructor
    · calc
        _ = ∑ _x ∈ S, lowerProduct r (S.card-2*D) (2*D) := by simp
        _ ≤ _ := by
          apply sum_le_sum; intro x _
          exact (lower_mono r _ _ _ (delete_two_lines S h x)).trans
            (ih _ (bounded_sub (filter_subset _ _) h)).1
    · calc
        _ ≤ ∑ _x ∈ S, S.card^r := by
          apply sum_le_sum; intro x _
          exact (ih _ (bounded_sub (filter_subset _ _) h)).2.trans
            (Nat.pow_le_pow_left (card_le_card (filter_subset _ _)) _)
        _ = _ := by simp [pow_succ,Nat.mul_comm]

/-- The alternating sums are integer counts, normalized only after summing
over the N! equally likely renamings. -/
def trunc (hits : ℕ) : ℕ → ℤ
  | 0 => 1
  | d+1 => trunc hits d + (-1:ℤ)^(d+1) * hits.choose (d+1)

private theorem alternating_nonempty (h d : ℕ) :
    trunc (h+1) d = (-1:ℤ)^d * h.choose d := by
  induction d with
  | zero => simp [trunc]
  | succ d ih =>
    rw [trunc,ih,Nat.choose_succ_succ]
    push_cast
    ring

private theorem alternating_empty (d : ℕ) : trunc 0 d = 1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [trunc,ih]

private theorem single_bonferroni (h k : ℕ) :
    trunc h (2*k+1) ≤ (if h=0 then 1 else 0) ∧
      (if h=0 then 1 else 0) ≤ trunc h (2*k) := by
  cases h with
  | zero => simp [alternating_empty]
  | succ h =>
    simp only [alternating_nonempty,Nat.succ_ne_zero,ite_false,pow_succ,pow_mul]
    norm_num

@[expose] def hits {N} (S : Finset (Edge N)) (π : Equiv.Perm (Fin N)) : ℕ :=
  (S.filter (fun e ↦ e.1 = π e.2)).card

def avoidCount {N} (S : Finset (Edge N)) : ℤ :=
  ∑ π : Equiv.Perm (Fin N), if hits S π=0 then 1 else 0

theorem board_bonferroni {N} (S : Finset (Edge N)) (k : ℕ) :
    (∑ π : Equiv.Perm (Fin N), trunc (hits S π) (2*k+1)) ≤ avoidCount S ∧
      avoidCount S ≤ ∑ π : Equiv.Perm (Fin N), trunc (hits S π) (2*k) :=
  ⟨sum_le_sum (fun π _ ↦ (single_bonferroni (hits S π) k).1),
   sum_le_sum (fun π _ ↦ (single_bonferroni (hits S π) k).2)⟩

@[expose] def agrees {N} (U : Finset (Edge N)) (π : Equiv.Perm (Fin N)) : Prop := ∀ e ∈ U, e.1=π e.2

instance {N} (U : Finset (Edge N)) (π : Equiv.Perm (Fin N)) : Decidable (agrees U π) :=
  inferInstanceAs (Decidable (∀ e ∈ U, e.1=π e.2))

/-- Double counting a permutation and an unordered r-subset of its hits. -/
theorem coefficient_double_count {N} (S : Finset (Edge N)) (r : ℕ) :
    (∑ π : Equiv.Perm (Fin N), (hits S π).choose r) =
      ∑ U ∈ S.powersetCard r, ∑ π : Equiv.Perm (Fin N), (if agrees U π then 1 else 0) := by
  classical
  rw [sum_comm]
  apply sum_congr rfl; intro π _
  have hh : (S.filter (fun e ↦ e.1=π e.2)).powersetCard r =
      (S.powersetCard r).filter (fun U ↦ agrees U π) := by
    ext U; simp only [mem_powersetCard,mem_filter]
    constructor
    · rintro ⟨hu,hr⟩
      exact ⟨⟨hu.trans (filter_subset _ _), hr⟩, fun e he ↦ (mem_filter.1 (hu he)).2⟩
    · rintro ⟨⟨hu,hr⟩,ha⟩
      exact ⟨fun e he ↦ mem_filter.2 ⟨hu he,ha _ he⟩,hr⟩
  rw [hits,← card_powersetCard,hh]
  simp

/-- The completion count of a compatible set of prescribed permutation values. -/
theorem completion_count {N} (U : Finset (Edge N)) (π₀ : Equiv.Perm (Fin N))
    (known : agrees U π₀) : (∑ π : Equiv.Perm (Fin N), if agrees U π then 1 else 0) =
      (N-U.card).factorial := by
  classical
  let C := U.image Prod.snd
  let e : Equiv.Perm (Fin N) ≃ Equiv.Perm (Fin N) :=
    { toFun := fun π ↦ π.trans π₀
      invFun := fun π ↦ π.trans π₀.symm
      left_inv := fun π ↦ Equiv.ext (fun x ↦ by simp)
      right_inv := fun π ↦ Equiv.ext (fun x ↦ by simp) }
  have hc : C.card = U.card := by
    apply card_image_of_injOn; intro a ha b hb hab
    exact Prod.ext ((known _ ha).trans ((congrArg π₀ hab).trans (known _ hb).symm)) hab
  have he (π : Equiv.Perm (Fin N)) : agrees U (e π) ↔ π∈permsOfFinset Cᶜ := by
    rw [mem_perms_of_finset_iff]
    constructor
    · intro ha x hx
      apply mem_compl.2; intro hmem
      obtain ⟨z,hz,heq⟩ := mem_image.1 hmem
      subst x
      exact hx (π₀.injective ((ha _ hz).symm.trans (known _ hz)))
    · intro hh z hz
      have hfix : π z.2 = z.2 := by
        by_contra hn
        exact mem_compl.1 (hh hn) (mem_image_of_mem _ hz)
      change z.1 = π₀ (π z.2); rw [hfix]; exact known _ hz
  rw [← e.sum_comp (fun π ↦ if agrees U π then 1 else 0)]
  simp_rw [he]
  simp [card_perms_of_finset,card_compl,hc]

noncomputable def matchingSets {N} (S : Finset (Edge N)) (r : ℕ) :=
  (S.powersetCard r).filter (fun U ↦ ∃ π : Equiv.Perm (Fin N), agrees U π)

/-- Exact rook coefficient of a real forbidden board, before dividing by N!. -/
theorem factorial_coefficient {N} (S : Finset (Edge N)) (r : ℕ) :
    (∑ π : Equiv.Perm (Fin N), (hits S π).choose r) =
      (matchingSets S r).card * (N-r).factorial := by
  classical
  rw [coefficient_double_count]
  calc _ = ∑ U ∈ S.powersetCard r,
            if ∃ π : Equiv.Perm (Fin N), agrees U π then (N-r).factorial else 0 := by
            apply sum_congr rfl; intro U hU
            by_cases h : ∃ π : Equiv.Perm (Fin N), agrees U π
            · obtain ⟨π,hπ⟩ := h
              simp only [show ∃ q : Equiv.Perm (Fin N), agrees U q from ⟨π,hπ⟩, ite_true]
              rw [← (mem_powersetCard.1 hU).2]
              exact completion_count U π hπ
            · have hn : ∀ π : Equiv.Perm (Fin N), ¬agrees U π := fun π hp ↦ h ⟨π,hp⟩
              simp [hn]
       _ = _ := by rw [← sum_filter]; simp [matchingSets]

/-- The forbidden board of two concrete equal-length schedules. -/
def pathBoard {T N : ℕ} (x y : Fin T → Fin N) := univ.image (fun i ↦ (x i,y i))

theorem path_miss_iff {T N : ℕ} (x y : Fin T → Fin N) (π : Equiv.Perm (Fin N)) :
    (∀ i, x i≠π (y i)) ↔ hits (pathBoard x y) π=0 := by
  simp [hits,pathBoard,filter_eq_empty_iff]

theorem path_avoid_probability {T N : ℕ} (x y : Fin T → Fin N) :
    Rendezvous.prob (fun π : Equiv.Perm (Fin N) ↦ ∀ i, x i≠π (y i)) =
      (avoidCount (pathBoard x y):ℝ)/(N.factorial:ℝ) := by
  classical
  simp_rw [path_miss_iff]
  simp [Rendezvous.prob,Nat.card_eq_fintype_card,Fintype.card_subtype,avoidCount,Fintype.card_perm]

/-- Bonferroni bounds for actual schedule pairs on N physical locations. -/
theorem path_bonferroni {T N : ℕ} (x y : Fin T → Fin N) (k : ℕ) :
  ((∑ π : Equiv.Perm (Fin N), trunc (hits (pathBoard x y) π) (2*k+1):ℤ):ℝ)/N.factorial ≤
      Rendezvous.prob (fun π : Equiv.Perm (Fin N) ↦ ∀ i, x i≠π (y i)) ∧
  Rendezvous.prob (fun π : Equiv.Perm (Fin N) ↦ ∀ i, x i≠π (y i)) ≤
      ((∑ π : Equiv.Perm (Fin N), trunc (hits (pathBoard x y) π) (2*k):ℤ):ℝ)/N.factorial := by
  rw [path_avoid_probability]
  have hh := board_bonferroni (pathBoard x y) k
  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hh.1) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right (by exact_mod_cast hh.2) (Nat.cast_nonneg _)⟩

end RendezvousSparse

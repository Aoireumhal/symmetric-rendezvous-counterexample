module
public import EpochEmbed
import all EpochEmbed

/-! Independent finite campaigns of arbitrary length in the single-label
rendezvous game; the number of locations and the campaign duration may differ. -/
public section
namespace RendezvousCampaign
open Finset Rendezvous
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

@[expose] def readCampaignPrefix {n length m k : ℕ} {A : Type*} (route : A → Prefix n (length+2))
    (hk : k ≤ m * (length + 2)) (z : Fin m → A) : Prefix n k :=
  fun i ↦ route (z ⟨i.val / (length + 2), (Nat.div_lt_iff_lt_mul (by omega)).mpr
    (i.isLt.trans_le hk)⟩) ⟨i.val % (length + 2), Nat.mod_lt _ (by omega)⟩

private def prefixMass {n length m k : ℕ} {A : Type*} [Fintype A]
    (route : A → Prefix n (length+2)) (w : ℕ → A → ℝ) (hk : k ≤ m * (length + 2))
    (x : Prefix n k) : ℝ := by
  classical
  exact ∑ z : Fin m → A, if readCampaignPrefix route hk z = x then RendezvousEpoch.drawsMass w z else 0

private theorem prefixMass_nonneg {n length m k : ℕ} {A : Type*} [Fintype A]
    (route : A → Prefix n (length+2)) (w : ℕ → A → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (hk : k ≤ m * (length + 2)) (x : Prefix n k) :
    0 ≤ prefixMass route w hk x := by
  classical
  unfold prefixMass
  apply sum_nonneg
  intro z _
  split
  · exact prod_nonneg (fun i _ ↦ hw _ _)
  · exact le_rfl

private theorem prefixMass_eval {n length m k : ℕ} {A : Type*} [Fintype A]
    (route : A → Prefix n (length+2)) (w : ℕ → A → ℝ) (hk : k ≤ m * (length + 2))
    (F : Prefix n k → ℝ) :
    ∑ x, prefixMass route w hk x * F x =
      ∑ z : Fin m → A, RendezvousEpoch.drawsMass w z * F (readCampaignPrefix route hk z) := by
  classical
  unfold prefixMass
  simp only [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

private theorem prefixMass_total {n length m k : ℕ} {A : Type*} [Fintype A]
    (route : A → Prefix n (length+2)) (w : ℕ → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (hk : k ≤ m * (length + 2)) : ∑ x, prefixMass route w hk x = 1 := by
  classical
  have h := prefixMass_eval route w hk (fun _ ↦ 1)
  simp only [mul_one, RendezvousEpoch.drawsMass, ← Fintype.prod_sum, hw, prod_const_one] at h
  exact h

private theorem prefixMass_extra {n length m k : ℕ} {A : Type*} [Fintype A]
    (route : A → Prefix n (length+2)) (w : ℕ → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (hk : k ≤ m * (length + 2)) (hk' : k ≤ (m + 1) * (length + 2)) (x : Prefix n k) :
    prefixMass route w hk' x = prefixMass route w hk x := by
  classical
  let e := Fin.snocEquiv (fun _ : Fin (m + 1) ↦ A)
  unfold prefixMass
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have h (z : Fin m → A) (a : A) :
      readCampaignPrefix route hk' (e (a, z)) = readCampaignPrefix route hk z := by
    funext i
    let j : Fin m := ⟨i.val / (length + 2),
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (i.isLt.trans_le hk)⟩
    change route (Fin.snoc (α := fun _ : Fin (m + 1) ↦ A) z a j.castSucc) _ = route (z j) _
    rw [Fin.snoc_castSucc]
  simp_rw [h]
  have wt (z : Fin m → A) (a : A) :
      RendezvousEpoch.drawsMass w (e (a, z)) = RendezvousEpoch.drawsMass w z * w m a := by
    unfold RendezvousEpoch.drawsMass
    rw [Fin.prod_univ_castSucc]
    change (∏ i : Fin m, w i.val (Fin.snoc (α := fun _ : Fin (m + 1) ↦ A) z a i.castSucc)) *
      w m (Fin.snoc (α := fun _ : Fin (m + 1) ↦ A) z a (Fin.last m)) = _
    simp
  simp_rw [wt]
  have factor (z : Fin m → A) (a : A) :
      (if readCampaignPrefix route hk z = x then RendezvousEpoch.drawsMass w z * w m a else 0) =
        (if readCampaignPrefix route hk z = x then RendezvousEpoch.drawsMass w z else 0) * w m a := by
    split <;> simp
  simp_rw [factor]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← mul_sum, hw, mul_one]

private theorem prefixMass_snoc {n length m k : ℕ} {A : Type*} [Fintype A]
    (route : A → Prefix n (length+2)) (w : ℕ → A → ℝ)
    (hk : k ≤ m * (length + 2)) (hk' : k + 1 ≤ m * (length + 2)) (x : Prefix n k) :
    ∑ a, prefixMass route w hk' (Fin.snoc x a) = prefixMass route w hk x := by
  classical
  unfold prefixMass
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  let r := readCampaignPrefix route hk z
  let a₀ := readCampaignPrefix route hk' z (Fin.last k)
  have hread : readCampaignPrefix route hk' z = Fin.snoc r a₀ :=
    (Fin.snoc_init_self _).symm
  change (∑ a, if readCampaignPrefix route hk' z = Fin.snoc x a then _ else 0) =
    if r = x then RendezvousEpoch.drawsMass w z else 0
  rw [hread]
  simp only [Fin.snoc_inj]
  by_cases h : r = x
  · simp [h, eq_comm]
  · simp [h]

private theorem prefixMass_adjacent {n length m m' k : ℕ} {A : Type*} [Fintype A]
    (route : A → Prefix n (length+2)) (w : ℕ → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (hk : k ≤ m * (length + 2)) (hk' : k ≤ m' * (length + 2))
    (h : m' = m ∨ m' = m + 1) (x : Prefix n k) :
    prefixMass route w hk' x = prefixMass route w hk x := by
  rcases h with he | he
  · subst m'
    rfl
  · subst m'
    exact prefixMass_extra route w hw _ _ _

/-- Draw one independent private token per epoch. Both players can use this
same prefix law with a single unknown relative labeling throughout the game. -/
def independentCampaigns {n length : ℕ} {A : Type*} [Fintype A]
    (route : A → Prefix n (length+2)) (w : ℕ → A → ℝ)
    (hw₀ : ∀ i a, 0 ≤ w i a) (hw₁ : ∀ i, ∑ a, w i a = 1) : Strategy n where
  mass k := prefixMass route w (RendezvousEpoch.in_blockCount length k)
  nonneg k := prefixMass_nonneg route w hw₀ (RendezvousEpoch.in_blockCount length k)
  total k := prefixMass_total route w hw₁ (RendezvousEpoch.in_blockCount length k)
  consistent k x := by
    rw [prefixMass_snoc route w (hk := (Nat.le_succ k).trans (RendezvousEpoch.in_blockCount length (k + 1)))]
    exact prefixMass_adjacent route w hw₁ _ _ (RendezvousEpoch.blockCount_succ length k) x


/-- One epoch's miss probability conditional on the actual global labeling. -/
@[expose] def conditionalMiss {n length : ℕ} {A : Type*} [Fintype A] (route : A → Prefix n (length+2))
    (w : A → ℝ) (π : Renaming n) (h : ℕ) : ℝ := by
  classical
  exact ∑ a, ∑ b, w a * w b *
    if ∀ i : Fin (length + 2), i.val < h → route a i ≠ π (route b i) then 1 else 0

private theorem miss_by_epochs {n length m h : ℕ} {A : Type*} (route : A → Prefix n (length+2))
    (hk : m * (length + 2) + h ≤ (m + 1) * (length + 2))
    (x y : Fin (m + 1) → A) (π : Renaming n) :
    (∀ t, readCampaignPrefix route hk x t ≠ π (readCampaignPrefix route hk y t)) ↔
      ∀ i : Fin (m + 1), ∀ s : Fin (length + 2), s.val < RendezvousEpoch.epochLength length m h i →
        route (x i) s ≠ π (route (y i) s) := by
  let N := length + 2
  have hp : 0 < N := by omega
  constructor
  · intro H i s hs
    have ht : i.val * N + s.val < m * N + h := by
      by_cases hi : i.val < m
      · have hu : (i.val + 1) * N ≤ m * N := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at hu
        have hs' : s.val < N := s.isLt
        omega
      · have ie : i.val = m := by have := i.isLt; omega
        change s.val < (if i.val < m then N else h) at hs
        rw [ite_eq_right hi] at hs
        simpa [ie] using Nat.add_lt_add_left hs (m * N)
    let t : Fin (m * N + h) := ⟨i.val * N + s.val, ht⟩
    have hd : t.val / N = i.val := by
      change (i.val * N + s.val) / N = i.val
      rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt s.isLt, add_zero]
    have hr : t.val % N = s.val := by
      change (i.val * N + s.val) % N = s.val
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]
    have er (z : Fin (m + 1) → A) : readCampaignPrefix route hk z t = route (z i) s := by
      unfold readCampaignPrefix
      rw [show (⟨t.val / N, _⟩ : Fin (m + 1)) = i from Fin.ext hd,
        show (⟨t.val % N, _⟩ : Fin N) = s from Fin.ext hr]
    simpa only [er] using H t
  · intro H t
    let i : Fin (m + 1) := ⟨t.val / N, (Nat.div_lt_iff_lt_mul hp).mpr (t.isLt.trans_le hk)⟩
    let s : Fin N := ⟨t.val % N, Nat.mod_lt _ hp⟩
    apply H i s
    by_cases hi : i.val < m
    · simp [RendezvousEpoch.epochLength, hi]
    · have ie : i.val = m := by have := i.isLt; omega
      have eqn : N * i.val + s.val = t.val := Nat.div_add_mod _ _
      rw [ie, Nat.mul_comm N m] at eqn
      have kt : t.val < m * N + h := t.isLt
      simpa [RendezvousEpoch.epochLength, hi] using (show s.val < h by omega)

/-- Given a single fixed labeling, survival factors over independent private
epochs. Averaging the one labeling happens outside the epoch product. -/
theorem independentCampaigns_survival {n length m h : ℕ} {A : Type*} [Fintype A]
    (route : A → Prefix n (length+2)) (w : ℕ → A → ℝ)
    (hw₀ : ∀ i a, 0 ≤ w i a) (hw₁ : ∀ i, ∑ a, w i a = 1) (hh : h < length + 2) :
    survival (independentCampaigns route w hw₀ hw₁) (m * (length + 2) + h) =
      (∑ π : Renaming n, (∏ i : Fin m, conditionalMiss route (w i.val) π (length + 2)) *
        conditionalMiss route (w m) π h) / (Fintype.card (Renaming n) : ℝ) := by
  let N := length + 2
  let k := m * N + h
  have hk : k ≤ (m + 1) * N := by
    dsimp only [k]; rw [Nat.add_mul, one_mul]; exact Nat.add_le_add_left hh.le _
  have hm : RendezvousEpoch.blockCount length k = m + 1 := by
    unfold RendezvousEpoch.blockCount
    change k / N + 1 = _
    dsimp only [k]
    rw [Nat.mul_comm m N, Nat.mul_add_div (by omega : 0 < N), Nat.div_eq_of_lt hh, add_zero]
  have hprefix (x : Prefix n k) :
      (independentCampaigns route w hw₀ hw₁).mass k x = prefixMass route w hk x := by
    unfold independentCampaigns
    exact prefixMass_adjacent route w hw₁ hk (RendezvousEpoch.in_blockCount length k) (Or.inl hm) x
  change survival (independentCampaigns route w hw₀ hw₁) k = _
  unfold survival
  simp_rw [hprefix, mul_assoc, ← mul_sum]
  rw [prefixMass_eval]
  simp_rw [prefixMass_eval, mul_sum, ← mul_assoc]
  rw [RendezvousEpoch.finite_average]
  congr 1
  apply sum_congr rfl
  intro π _
  have form : (∑ x : Fin (m + 1) → A, ∑ y : Fin (m + 1) → A,
      RendezvousEpoch.drawsMass w x * RendezvousEpoch.drawsMass w y *
      RendezvousEpoch.indicator (∀ i, readCampaignPrefix route hk x i ≠ π (readCampaignPrefix route hk y i))) =
        ∏ i : Fin (m + 1), conditionalMiss route (w i.val) π (RendezvousEpoch.epochLength length m h i) := by
    have he (x y : Fin (m + 1) → A) :
        RendezvousEpoch.indicator (∀ i, readCampaignPrefix route hk x i ≠ π (readCampaignPrefix route hk y i)) =
          ∏ i : Fin (m + 1), RendezvousEpoch.indicator (∀ s : Fin N, s.val < RendezvousEpoch.epochLength length m h i →
            route (x i) s ≠ π (route (y i) s)) := by
      exact (congrArg RendezvousEpoch.indicator (propext (miss_by_epochs route hk x y π))).trans
        (RendezvousEpoch.indicator_product _)
    simp_rw [he, RendezvousEpoch.drawsMass, ← prod_mul_distrib]
    refine (RendezvousEpoch.distribute_draws (I := Fin (m + 1)) (A := A)
      (fun i a b ↦ w i.val a * w i.val b *
        RendezvousEpoch.indicator (∀ s : Fin N, s.val < RendezvousEpoch.epochLength length m h i → route a s ≠ π (route b s)))).trans ?_
    apply prod_congr rfl
    intro i _
    unfold conditionalMiss
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    unfold RendezvousEpoch.indicator
    by_cases H : ∀ s : Fin N, s.val < RendezvousEpoch.epochLength length m h i → route a s ≠ π (route b s) <;>
      simp [H, N]
  rw [form, Fin.prod_univ_castSucc]
  have ei (i : Fin m) : RendezvousEpoch.epochLength length m h i.castSucc = N := by simp [RendezvousEpoch.epochLength, i.isLt, N]
  have el : RendezvousEpoch.epochLength length m h (Fin.last m) = h := by simp [RendezvousEpoch.epochLength]
  simp only [ei, el, Fin.val_castSucc, Fin.val_last, N]

end
end RendezvousCampaign

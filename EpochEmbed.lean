module

public import EpochRenewal

/-! Independent private epoch draws expressed as consistent finite prefixes
in the single-relative-permutation game. -/

public section
namespace RendezvousEpoch

open Finset Rendezvous
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

@[expose] def readEpochPrefix {n m k : ℕ} {A : Type*} (route : A → Script n)
    (hk : k ≤ m * (n + 2)) (z : Fin m → A) : Prefix n k :=
  fun i ↦ route (z ⟨i.val / (n + 2), (Nat.div_lt_iff_lt_mul (by omega)).mpr
    (i.isLt.trans_le hk)⟩) ⟨i.val % (n + 2), Nat.mod_lt _ (by omega)⟩

private def drawsMass {m : ℕ} {A : Type*} (w : ℕ → A → ℝ) (z : Fin m → A) : ℝ :=
  ∏ i : Fin m, w i.val (z i)

private def prefixMass {n m k : ℕ} {A : Type*} [Fintype A]
    (route : A → Script n) (w : ℕ → A → ℝ) (hk : k ≤ m * (n + 2))
    (x : Prefix n k) : ℝ := by
  classical
  exact ∑ z : Fin m → A, if readEpochPrefix route hk z = x then drawsMass w z else 0

private theorem prefixMass_nonneg {n m k : ℕ} {A : Type*} [Fintype A]
    (route : A → Script n) (w : ℕ → A → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (hk : k ≤ m * (n + 2)) (x : Prefix n k) :
    0 ≤ prefixMass route w hk x := by
  classical
  unfold prefixMass
  apply sum_nonneg
  intro z _
  split
  · exact prod_nonneg (fun i _ ↦ hw _ _)
  · exact le_rfl

private theorem prefixMass_eval {n m k : ℕ} {A : Type*} [Fintype A]
    (route : A → Script n) (w : ℕ → A → ℝ) (hk : k ≤ m * (n + 2))
    (F : Prefix n k → ℝ) :
    ∑ x, prefixMass route w hk x * F x =
      ∑ z : Fin m → A, drawsMass w z * F (readEpochPrefix route hk z) := by
  classical
  unfold prefixMass
  simp only [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

private theorem prefixMass_total {n m k : ℕ} {A : Type*} [Fintype A]
    (route : A → Script n) (w : ℕ → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (hk : k ≤ m * (n + 2)) : ∑ x, prefixMass route w hk x = 1 := by
  classical
  have h := prefixMass_eval route w hk (fun _ ↦ 1)
  simp only [mul_one, drawsMass, ← Fintype.prod_sum, hw, prod_const_one] at h
  exact h

private theorem prefixMass_extra {n m k : ℕ} {A : Type*} [Fintype A]
    (route : A → Script n) (w : ℕ → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (hk : k ≤ m * (n + 2)) (hk' : k ≤ (m + 1) * (n + 2)) (x : Prefix n k) :
    prefixMass route w hk' x = prefixMass route w hk x := by
  classical
  let e := Fin.snocEquiv (fun _ : Fin (m + 1) ↦ A)
  unfold prefixMass
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have h (z : Fin m → A) (a : A) :
      readEpochPrefix route hk' (e (a, z)) = readEpochPrefix route hk z := by
    funext i
    let j : Fin m := ⟨i.val / (n + 2),
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (i.isLt.trans_le hk)⟩
    change route (Fin.snoc (α := fun _ : Fin (m + 1) ↦ A) z a j.castSucc) _ = route (z j) _
    rw [Fin.snoc_castSucc]
  simp_rw [h]
  have wt (z : Fin m → A) (a : A) :
      drawsMass w (e (a, z)) = drawsMass w z * w m a := by
    unfold drawsMass
    rw [Fin.prod_univ_castSucc]
    change (∏ i : Fin m, w i.val (Fin.snoc (α := fun _ : Fin (m + 1) ↦ A) z a i.castSucc)) *
      w m (Fin.snoc (α := fun _ : Fin (m + 1) ↦ A) z a (Fin.last m)) = _
    simp
  simp_rw [wt]
  have factor (z : Fin m → A) (a : A) :
      (if readEpochPrefix route hk z = x then drawsMass w z * w m a else 0) =
        (if readEpochPrefix route hk z = x then drawsMass w z else 0) * w m a := by
    split <;> simp
  simp_rw [factor]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← mul_sum, hw, mul_one]

private theorem prefixMass_snoc {n m k : ℕ} {A : Type*} [Fintype A]
    (route : A → Script n) (w : ℕ → A → ℝ)
    (hk : k ≤ m * (n + 2)) (hk' : k + 1 ≤ m * (n + 2)) (x : Prefix n k) :
    ∑ a, prefixMass route w hk' (Fin.snoc x a) = prefixMass route w hk x := by
  classical
  unfold prefixMass
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  let r := readEpochPrefix route hk z
  let a₀ := readEpochPrefix route hk' z (Fin.last k)
  have hread : readEpochPrefix route hk' z = Fin.snoc r a₀ :=
    (Fin.snoc_init_self _).symm
  change (∑ a, if readEpochPrefix route hk' z = Fin.snoc x a then _ else 0) =
    if r = x then drawsMass w z else 0
  rw [hread]
  simp only [Fin.snoc_inj]
  by_cases h : r = x
  · simp [h, eq_comm]
  · simp [h]

private def blockCount (n k : ℕ) : ℕ := k / (n + 2) + 1

private theorem in_blockCount (n k : ℕ) : k ≤ blockCount n k * (n + 2) :=
  ((Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)).le

private theorem blockCount_succ (n k : ℕ) :
    blockCount n (k + 1) = blockCount n k ∨
      blockCount n (k + 1) = blockCount n k + 1 := by
  unfold blockCount
  rw [Nat.succ_div]
  split <;> omega

private theorem prefixMass_adjacent {n m m' k : ℕ} {A : Type*} [Fintype A]
    (route : A → Script n) (w : ℕ → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (hk : k ≤ m * (n + 2)) (hk' : k ≤ m' * (n + 2))
    (h : m' = m ∨ m' = m + 1) (x : Prefix n k) :
    prefixMass route w hk' x = prefixMass route w hk x := by
  rcases h with he | he
  · subst m'
    rfl
  · subst m'
    exact prefixMass_extra route w hw _ _ _

/-- Draw one independent private token per epoch. Both players can use this
same prefix law with a single unknown relative labeling throughout the game. -/
def independentEpochs {n : ℕ} {A : Type*} [Fintype A]
    (route : A → Script n) (w : ℕ → A → ℝ)
    (hw₀ : ∀ i a, 0 ≤ w i a) (hw₁ : ∀ i, ∑ a, w i a = 1) : Strategy n where
  mass k := prefixMass route w (in_blockCount n k)
  nonneg k := prefixMass_nonneg route w hw₀ (in_blockCount n k)
  total k := prefixMass_total route w hw₁ (in_blockCount n k)
  consistent k x := by
    rw [prefixMass_snoc route w (hk := (Nat.le_succ k).trans (in_blockCount n (k + 1)))]
    exact prefixMass_adjacent route w hw₁ _ _ (blockCount_succ n k) x


/-- Evaluate any score on a finite prefix by averaging over exactly its
independent per-epoch private draws. -/
theorem independentEpochs_mean {n m k h : ℕ} {A : Type*} [Fintype A]
    (route : A → Script n) (w : ℕ → A → ℝ)
    (hw₀ : ∀ i a, 0 ≤ w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (hk : k = m * (n + 2) + h) (hh : h < n + 2) (hcap : k ≤ (m + 1) * (n + 2))
    (F : Prefix n k → ℝ) :
    (∑ x, (independentEpochs route w hw₀ hw₁).mass k x * F x) =
      ∑ z : Fin (m + 1) → A, (∏ i : Fin (m + 1), w i.val (z i)) *
        F (readEpochPrefix route hcap z) := by
  have hm : blockCount n k = m + 1 := by
    unfold blockCount
    rw [hk, Nat.mul_comm m (n + 2), Nat.mul_add_div (by omega : 0 < n + 2),
      Nat.div_eq_of_lt hh, add_zero]
  have hprefix (x : Prefix n k) :
      (independentEpochs route w hw₀ hw₁).mass k x = prefixMass route w hcap x := by
    unfold independentEpochs
    exact prefixMass_adjacent route w hw₁ hcap (in_blockCount n k) (Or.inl hm) x
  simp_rw [hprefix]
  exact prefixMass_eval route w hcap F

private def indicator (p : Prop) : ℝ := if p then 1 else 0

/-- One epoch's miss probability conditional on the actual global labeling. -/
@[expose] def conditionalMiss {n : ℕ} {A : Type*} [Fintype A] (route : A → Script n)
    (w : A → ℝ) (π : Renaming n) (h : ℕ) : ℝ := by
  classical
  exact ∑ a, ∑ b, w a * w b *
    if ∀ i : Fin (n + 2), i.val < h → route a i ≠ π (route b i) then 1 else 0

private def epochLength (n m h : ℕ) (i : Fin (m + 1)) : ℕ :=
  if i.val < m then n + 2 else h

private theorem miss_by_epochs {n m h : ℕ} {A : Type*} (route : A → Script n)
    (hk : m * (n + 2) + h ≤ (m + 1) * (n + 2))
    (x y : Fin (m + 1) → A) (π : Renaming n) :
    (∀ t, readEpochPrefix route hk x t ≠ π (readEpochPrefix route hk y t)) ↔
      ∀ i : Fin (m + 1), ∀ s : Fin (n + 2), s.val < epochLength n m h i →
        route (x i) s ≠ π (route (y i) s) := by
  let N := n + 2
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
    have er (z : Fin (m + 1) → A) : readEpochPrefix route hk z t = route (z i) s := by
      unfold readEpochPrefix
      rw [show (⟨t.val / N, _⟩ : Fin (m + 1)) = i from Fin.ext hd,
        show (⟨t.val % N, _⟩ : Fin N) = s from Fin.ext hr]
    simpa only [er] using H t
  · intro H t
    let i : Fin (m + 1) := ⟨t.val / N, (Nat.div_lt_iff_lt_mul hp).mpr (t.isLt.trans_le hk)⟩
    let s : Fin N := ⟨t.val % N, Nat.mod_lt _ hp⟩
    apply H i s
    by_cases hi : i.val < m
    · simp [epochLength, hi]
    · have ie : i.val = m := by have := i.isLt; omega
      have eqn : N * i.val + s.val = t.val := Nat.div_add_mod _ _
      rw [ie, Nat.mul_comm N m] at eqn
      have kt : t.val < m * N + h := t.isLt
      simpa [epochLength, hi] using (show s.val < h by omega)

private theorem indicator_product {I : Type*} [Fintype I] (P : I → Prop) :
    indicator (∀ i, P i) = ∏ i, indicator (P i) := by
  unfold indicator
  by_cases h : ∀ i, P i
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [ite_eq_right h]
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

private theorem finite_average {A B Φ : Type*} [Fintype A] [Fintype B] [Fintype Φ]
    (u : A → ℝ) (v : B → ℝ) (E : A → B → Φ → Prop) :
    (∑ a, ∑ b, u a * v b * Rendezvous.prob (E a b)) =
      (∑ π, ∑ a, ∑ b, u a * v b * indicator (E a b π)) / (Fintype.card Φ : ℝ) := by
  have he (a b) : Rendezvous.prob (E a b) =
      (∑ π, indicator (E a b π)) / (Fintype.card Φ : ℝ) := RendezvousStars.prob_as_sum _
  simp_rw [he, ← mul_div_assoc, mul_sum]
  simp only [div_eq_mul_inv, ← sum_mul]
  have swap (a : A) :
      (∑ b, ∑ π, u a * v b * indicator (E a b π)) =
        ∑ π, ∑ b, u a * v b * indicator (E a b π) := sum_comm
  simp_rw [swap]
  rw [sum_comm (s := (univ : Finset A)) (t := (univ : Finset Φ))]

private theorem distribute_draws {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I]
    (W : I → A → A → ℝ) :
    (∑ x : I → A, ∑ y : I → A, ∏ i, W i (x i) (y i)) =
      ∏ i, ∑ a, ∑ b, W i a b := by
  classical
  let e : ((I → A) × (I → A)) ≃ (I → A × A) :=
    { toFun := fun z i ↦ (z.1 i, z.2 i)
      invFun := fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  calc
    _ = ∑ z : (I → A) × (I → A), ∏ i, W i (z.1 i) (z.2 i) :=
      (Fintype.sum_prod_type (fun z : (I → A) × (I → A) ↦ ∏ i, W i (z.1 i) (z.2 i))).symm
    _ = ∑ z : I → A × A, ∏ i, W i (z i).1 (z i).2 := Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    _ = ∏ i, ∑ ab : A × A, W i ab.1 ab.2 :=
      (Fintype.prod_sum (fun i (z : A × A) ↦ W i z.1 z.2)).symm
    _ = _ := prod_congr rfl (fun i _ ↦ Fintype.sum_prod_type _)

/-- Given a single fixed labeling, survival factors over independent private
epochs. Averaging the one labeling happens outside the epoch product. -/
theorem independentEpochs_survival {n m h : ℕ} {A : Type*} [Fintype A]
    (route : A → Script n) (w : ℕ → A → ℝ)
    (hw₀ : ∀ i a, 0 ≤ w i a) (hw₁ : ∀ i, ∑ a, w i a = 1) (hh : h < n + 2) :
    survival (independentEpochs route w hw₀ hw₁) (m * (n + 2) + h) =
      (∑ π : Renaming n, (∏ i : Fin m, conditionalMiss route (w i.val) π (n + 2)) *
        conditionalMiss route (w m) π h) / (Fintype.card (Renaming n) : ℝ) := by
  let N := n + 2
  let k := m * N + h
  have hk : k ≤ (m + 1) * N := by
    dsimp only [k]; rw [Nat.add_mul, one_mul]; exact Nat.add_le_add_left hh.le _
  have hm : blockCount n k = m + 1 := by
    unfold blockCount
    change k / N + 1 = _
    dsimp only [k]
    rw [Nat.mul_comm m N, Nat.mul_add_div (by omega : 0 < N), Nat.div_eq_of_lt hh, add_zero]
  have hprefix (x : Prefix n k) :
      (independentEpochs route w hw₀ hw₁).mass k x = prefixMass route w hk x := by
    unfold independentEpochs
    exact prefixMass_adjacent route w hw₁ hk (in_blockCount n k) (Or.inl hm) x
  change survival (independentEpochs route w hw₀ hw₁) k = _
  unfold survival
  simp_rw [hprefix, mul_assoc, ← mul_sum]
  rw [prefixMass_eval]
  simp_rw [prefixMass_eval, mul_sum, ← mul_assoc]
  rw [finite_average]
  congr 1
  apply sum_congr rfl
  intro π _
  have form : (∑ x : Fin (m + 1) → A, ∑ y : Fin (m + 1) → A,
      drawsMass w x * drawsMass w y *
      indicator (∀ i, readEpochPrefix route hk x i ≠ π (readEpochPrefix route hk y i))) =
        ∏ i : Fin (m + 1), conditionalMiss route (w i.val) π (epochLength n m h i) := by
    have he (x y : Fin (m + 1) → A) :
        indicator (∀ i, readEpochPrefix route hk x i ≠ π (readEpochPrefix route hk y i)) =
          ∏ i : Fin (m + 1), indicator (∀ s : Fin N, s.val < epochLength n m h i →
            route (x i) s ≠ π (route (y i) s)) := by
      exact (congrArg indicator (propext (miss_by_epochs route hk x y π))).trans
        (indicator_product _)
    simp_rw [he, drawsMass, ← prod_mul_distrib]
    refine (distribute_draws (I := Fin (m + 1)) (A := A)
      (fun i a b ↦ w i.val a * w i.val b *
        indicator (∀ s : Fin N, s.val < epochLength n m h i → route a s ≠ π (route b s)))).trans ?_
    apply prod_congr rfl
    intro i _
    unfold conditionalMiss
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    unfold indicator
    by_cases H : ∀ s : Fin N, s.val < epochLength n m h i → route a s ≠ π (route b s) <;>
      simp [H, N]
  rw [form, Fin.prod_univ_castSucc]
  have ei (i : Fin m) : epochLength n m h i.castSucc = N := by simp [epochLength, i.isLt, N]
  have el : epochLength n m h (Fin.last m) = h := by simp [epochLength]
  simp only [ei, el, Fin.val_castSucc, Fin.val_last, N]

end
end RendezvousEpoch

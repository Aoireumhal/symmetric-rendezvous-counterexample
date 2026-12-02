module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Synchronized blocks of N moves. Each player's role word has an arbitrary law.
Both players sample independently from that same law. Permutations of the locations
are uniformly and independently refreshed each block. -/
public section
namespace Rendezvous
noncomputable section
open scoped BigOperators
local instance (p : Prop) : Decidable p := Classical.propDecidable p

abbrev Location (n : ℕ) := Fin (n + 2)
abbrev Renaming (n : ℕ) := Equiv.Perm (Location n)
abbrev Word := Bool × Bool

def visit (n : ℕ) (tour : Bool) (step : Location n) : Location n :=
  if tour then step else 0

def miss (n : ℕ) (a b : Bool) (π : Renaming n) : Prop :=
  ∀ i, visit n a i ≠ π (visit n b i)

/-- With independent uniform private labels σ and τ, comparison in σ's frame
uses the relative permutation σ⁻¹τ. The change of variables is bijective. -/
def relativeEquiv (n : ℕ) : Renaming n × Renaming n ≃ Renaming n × Renaming n where
  toFun p := (p.1, p.2.trans p.1.symm)
  invFun p := (p.1, p.2.trans p.1)
  left_inv := by
    rintro ⟨s,t⟩
    exact congrArg (Prod.mk s) (Equiv.ext (fun i ↦ s.apply_symm_apply (t i)))
  right_inv := by
    rintro ⟨s,t⟩
    exact congrArg (Prod.mk s) (Equiv.ext (fun i ↦ s.symm_apply_apply (t i)))

theorem physical_miss (n) (a b : Bool) (s t : Renaming n) :
    (∀ i, s (visit n a i) ≠ t (visit n b i)) ↔
      miss n a b ((relativeEquiv n (s,t)).2) := by
  simp [miss,relativeEquiv, Equiv.eq_symm_apply]

@[expose] def prob {α : Type*} [Fintype α] (p : α → Prop) : ℝ :=
  (Nat.card {x // p x} : ℝ) / Nat.card α

theorem prob_prod {α β : Type*} [Fintype α] [Fintype β] (p : α → Prop) (q : β → Prop) :
    prob (fun x : α × β ↦ p x.1 ∧ q x.2) = prob p * prob q := by
  unfold prob
  rw [Nat.card_congr (Equiv.subtypeProdEquivProd (p := p) (q := q))]
  simp only [Nat.card_prod, Nat.cast_mul]
  ring

theorem prob_congr {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    {p : α → Prop} {q : β → Prop} (h : ∀ x, p x ↔ q (e x)) :
    prob p = prob q := by
  unfold prob
  rw [Nat.card_congr (e.subtypeEquiv h), Nat.card_congr e]

def waitFailure (n : ℕ) : ℝ := (n + 1 : ℕ) / (n + 2 : ℕ)
def tourFailure (n : ℕ) : ℝ := prob (fun π : Renaming n ↦ ∀ i, i ≠ π i)

theorem wait_failure (n : ℕ) : prob (miss n false false) = waitFailure n := by
  let e := Equiv.Perm.decomposeFin (n := n+1)
  have h : ∀ π : Renaming n, miss n false false π ↔ (e π).1 ≠ 0 ∧ True := by
    intro π
    have he : π 0 = (e π).1 := by
      calc π 0 = (e.symm (e π)) 0 := by rw [e.symm_apply_apply]
           _ = _ := Equiv.Perm.decomposeFin_symm_apply_zero _ _
    simp [miss, visit, he, ne_comm]
  rw [prob_congr e (q := fun x ↦ x.1 ≠ 0 ∧ True) h, prob_prod (fun i : Location n ↦ i ≠ 0) (fun _ ↦ True)]
  unfold prob waitFailure
  rw [← Nat.card_congr (finSuccAboveEquiv (0 : Location n))]
  simp [Nat.card_eq_fintype_card]

theorem mixed_failure (n : ℕ) : prob (miss n false true) = 0 ∧ prob (miss n true false) = 0 := by
  have h₁ : ∀ π : Renaming n, ¬miss n false true π := by
    intro π h
    exact h (π.symm 0) (by simp [visit])
  have h₂ : ∀ π : Renaming n, ¬miss n true false π := by
    intro π h
    exact h (π 0) (by simp [visit])
  constructor
  · unfold prob
    let : IsEmpty {x // miss n false true x} := ⟨fun x ↦ h₁ x.val x.property⟩
    simp [Nat.card_eq_fintype_card]
  · unfold prob
    let : IsEmpty {x // miss n true false x} := ⟨fun x ↦ h₂ x.val x.property⟩
    simp [Nat.card_eq_fintype_card]

def rate (n : ℕ) (role : Bool) : ℝ := if role then tourFailure n else waitFailure n

theorem one_block (n) (a b : Bool) :
    prob (miss n a b) = if a = b then rate n a else 0 := by
  cases a <;> cases b
  · simpa [rate] using wait_failure n
  · simpa using (mixed_failure n).1
  · simpa using (mixed_failure n).2
  · rfl

def twoMiss (n : ℕ) (u v : Word) (π : Renaming n × Renaming n) : Prop :=
  miss n u.1 v.1 π.1 ∧ miss n u.2 v.2 π.2

def diagonal (n : ℕ) (u : Word) : ℝ := rate n u.1 * rate n u.2

theorem two_block_kernel (n) (u v : Word) :
    prob (twoMiss n u v) = if u = v then diagonal n u else 0 := by
  unfold twoMiss
  rw [prob_prod, one_block, one_block]
  obtain ⟨a,b⟩ := u
  obtain ⟨c,d⟩ := v
  cases a <;> cases b <;> cases c <;> cases d <;> simp [diagonal]

structure RoleLaw where
  mass : Word → ℝ
  nonneg : ∀ u, 0 ≤ mass u
  total : ∑ u, mass u = 1

def fails (n : ℕ) (P : RoleLaw) : ℝ :=
  ∑ u, ∑ v, P.mass u * P.mass v * prob (twoMiss n u v)

theorem fails_diagonal (n) (P : RoleLaw) :
    fails n P = ∑ u, P.mass u ^ 2 * diagonal n u := by
  classical
  simp [fails, two_block_kernel, mul_ite, sq]

theorem rate_pos (n) (r : Bool) : 0 < rate n r := by
  cases r
  · dsimp [rate,waitFailure]
    positivity
  · have hrot : ∀ i : Location n, i ≠ finRotate (n+2) i := by
      intro i h
      by_cases hl : i = Fin.last (n+1)
      · subst i
        rw [finRotate_last] at h
        exact (by simpa using congrArg Fin.val h : False)
      · exact (lt_finRotate_iff_ne_last i |>.mpr hl).ne h
    let : Nonempty {π : Renaming n // ∀ i, i ≠ π i} := ⟨⟨_,hrot⟩⟩
    dsimp [rate,tourFailure,prob]
    simp only [Nat.card_eq_fintype_card]
    positivity

def invTotal (n : ℕ) : ℝ := ∑ u, (diagonal n u)⁻¹

private theorem diag_pos (n) (u : Word) : 0 < diagonal n u :=
  mul_pos (rate_pos ..) (rate_pos ..)

private theorem total_pos (n) : 0 < invTotal n := by
  apply Finset.sum_pos
  · intro u _
    exact inv_pos.mpr (diag_pos n u)
  · simp

def bestLaw (n : ℕ) : RoleLaw where
  mass u := (diagonal n u)⁻¹ / invTotal n
  nonneg u := (div_pos (inv_pos.mpr (diag_pos n u)) (total_pos n)).le
  total := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (total_pos n).ne'

theorem two_block_optimum (n) (P : RoleLaw) :
    (invTotal n)⁻¹ ≤ fails n P ∧ fails n (bestLaw n) = (invTotal n)⁻¹ := by
  constructor
  · have h := Finset.sq_sum_div_le_sum_sq_div Finset.univ P.mass
        (g := fun u ↦ (diagonal n u)⁻¹) (fun u _ ↦ inv_pos.mpr (diag_pos n u))
    simpa [P.total, invTotal, fails_diagonal, div_eq_mul_inv] using h
  · rw [fails_diagonal]
    calc
      _ = ∑ u, (diagonal n u)⁻¹ / (invTotal n)^2 := by
        apply Finset.sum_congr rfl
        intro u _
        dsimp [bestLaw]
        field_simp [(diag_pos n u).ne', (total_pos n).ne']
      _ = (invTotal n)⁻¹ := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
        change invTotal n * ((invTotal n)^2)⁻¹ = (invTotal n)⁻¹
        field_simp [(total_pos n).ne']

theorem closed_value (n) :
    (invTotal n)⁻¹ = (waitFailure n * tourFailure n / (waitFailure n + tourFailure n)) ^ 2 := by
  have hw : 0 < waitFailure n := rate_pos n false
  have hd : 0 < tourFailure n := rate_pos n true
  unfold invTotal
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, diagonal, rate, Bool.false_eq_true,
    ite_true, ite_false]
  field_simp [hw.ne', hd.ne', (add_pos hw hd).ne']

theorem physical_one_block_probability (n) (u v : Bool) :
    prob (fun x : Renaming n × Renaming n ↦ ∀ i, x.1 (visit n u i) ≠ x.2 (visit n v i)) =
      prob (miss n u v) := by
  rw [prob_congr (relativeEquiv n) (q := fun x ↦ True ∧ miss n u v x.2)
    (fun x ↦ by simpa using (physical_miss n u v x.1 x.2))]
  rw [prob_prod (fun _ : Renaming n ↦ True) (miss n u v)]
  have h : prob (fun _ : Renaming n ↦ True) = 1 := by
    simp [prob,Nat.card_eq_fintype_card]
  rw [h,one_mul]

/-- Four independent private permutations supply the actual locations of two agents
in two blocks, even for a fixed initial permutation of the private naming systems. -/
def physicalTwo (n) (u v : Word) (L : (Renaming n × Renaming n) × (Renaming n × Renaming n)) : Prop :=
  (∀ i, L.1.1 (visit n u.1 i) ≠ L.1.2 (visit n v.1 i)) ∧
  (∀ i, L.2.1 (visit n u.2 i) ≠ L.2.2 (visit n v.2 i))

theorem physical_two_probability (n) (u v : Word) :
    prob (physicalTwo n u v) = prob (twoMiss n u v) := by
  unfold physicalTwo twoMiss
  rw [prob_prod (fun p : Renaming n × Renaming n ↦ ∀ i, p.1 (visit n u.1 i) ≠ p.2 (visit n v.1 i))
    (fun p : Renaming n × Renaming n ↦ ∀ i, p.1 (visit n u.2 i) ≠ p.2 (visit n v.2 i)),
    prob_prod, physical_one_block_probability, physical_one_block_probability]

def physicalFails (n : ℕ) (P : RoleLaw) : ℝ :=
  ∑ u, ∑ v, P.mass u * P.mass v * prob (physicalTwo n u v)

theorem physical_exact_optimum (n) (P : RoleLaw) :
    (waitFailure n * tourFailure n / (waitFailure n + tourFailure n)) ^ 2 ≤ physicalFails n P ∧
    physicalFails n (bestLaw n) = (waitFailure n * tourFailure n / (waitFailure n + tourFailure n)) ^ 2 := by
  simpa only [physicalFails,physical_two_probability, fails, closed_value] using two_block_optimum n P

/-- The minimizing joint role law factorizes. Thus correlating just the two
roles cannot improve the two-block deadline in this family. -/
theorem bestLaw_product (n : ℕ) (u : Word) :
    (bestLaw n).mass u =
      (if u.1 then waitFailure n else tourFailure n) / (waitFailure n + tourFailure n) *
      ((if u.2 then waitFailure n else tourFailure n) / (waitFailure n + tourFailure n)) := by
  have hw : 0 < waitFailure n := rate_pos n false
  have hd : 0 < tourFailure n := rate_pos n true
  change (diagonal n u)⁻¹ * (invTotal n)⁻¹ = _
  rw [closed_value]
  obtain ⟨a,b⟩ := u
  cases a <;> cases b <;> simp [diagonal,rate] <;> field_simp [hw.ne',hd.ne',(add_pos hw hd).ne']

end
end Rendezvous

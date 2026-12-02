module

public import Sparse
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.CardEmbedding

/-! Revealing all partners of a chosen set of rows and columns of a uniform
permutation. The conditional law is a uniform smaller permutation. -/
public section
namespace RendezvousExposure
open Finset RendezvousSparse

abbrev Observation {M : ℕ} (R C : Finset (Fin M)) := (R → Fin M) × (C → Fin M)

@[expose] def readout {M} (R C : Finset (Fin M)) (π : Equiv.Perm (Fin M)) : Observation R C :=
  (fun r ↦ π.symm r.val,fun c ↦ π c.val)

@[expose] def good {M} {R C : Finset (Fin M)} (q : Observation R C) : Prop :=
  Function.Injective q.1 ∧ Function.Injective q.2 ∧
  (∀ r, q.1 r ∉ C) ∧ (∀ c, q.2 c ∉ R)

noncomputable instance {M} {R C : Finset (Fin M)} (q : Observation R C) : Decidable (good q) :=
  Classical.propDecidable _

private def edge {M} {R C : Finset (Fin M)} (q : Observation R C) : R ⊕ C → Edge M :=
  Sum.elim (fun r ↦ (r.val,q.1 r)) (fun c ↦ (q.2 c,c.val))

def exposedBoard {M} {R C : Finset (Fin M)} (q : Observation R C) := univ.image (edge q)

theorem row_mem {M} {R C : Finset (Fin M)} (q : Observation R C) (r : R) :
    (r.val,q.1 r) ∈ exposedBoard q := mem_image_of_mem (edge q) (mem_univ (Sum.inl r))

theorem column_mem {M} {R C : Finset (Fin M)} (q : Observation R C) (c : C) :
    (q.2 c,c.val) ∈ exposedBoard q := mem_image_of_mem (edge q) (mem_univ (Sum.inr c))

theorem exposed_cases {M} {R C : Finset (Fin M)} (q : Observation R C) {z : Edge M}
    (hz : z∈exposedBoard q) : (∃ r : R, (r.val,q.1 r)=z) ∨ (∃ c : C, (q.2 c,c.val)=z) := by
  obtain ⟨v,_,rfl⟩ := mem_image.1 hz
  cases v with
  | inl r => exact Or.inl ⟨r,rfl⟩
  | inr c => exact Or.inr ⟨c,rfl⟩

private theorem row_inj {M} {R C : Finset (Fin M)} (q : Observation R C) (hq : good q) :
    Function.Injective (fun y ↦ (edge q y).1) := by
  rintro (r|c) (s|d) hh
  · exact congrArg Sum.inl (Subtype.ext hh)
  · change r.val=q.2 d at hh
    exact False.elim (hq.2.2.2 d (hh ▸ r.property))
  · change q.2 c=s.val at hh
    exact False.elim (hq.2.2.2 c (hh.symm ▸ s.property))
  · exact congrArg Sum.inr (hq.2.1 hh)

private theorem col_inj {M} {R C : Finset (Fin M)} (q : Observation R C) (hq : good q) :
    Function.Injective (fun y ↦ (edge q y).2) := by
  rintro (r|c) (s|d) hh
  · exact congrArg Sum.inl (hq.1 hh)
  · change q.1 r=d.val at hh
    exact False.elim (hq.2.2.1 r (hh.symm ▸ d.property))
  · change c.val=q.1 s at hh
    exact False.elim (hq.2.2.1 s (hh ▸ c.property))
  · exact congrArg Sum.inr (Subtype.ext hh)

theorem exposed_card {M} {R C : Finset (Fin M)} (q : Observation R C) (hq : good q) :
    (exposedBoard q).card=R.card+C.card := by
  unfold exposedBoard
  rw [card_image_of_injective _ (fun a b h ↦ row_inj q hq (congrArg Prod.fst h))]
  simp

theorem observation_agrees {M} {R C : Finset (Fin M)} (q : Observation R C)
    (π : Equiv.Perm (Fin M)) : readout R C π=q ↔ agrees (exposedBoard q) π := by
  constructor
  · intro he z hz; obtain ⟨r,_,rfl⟩ := mem_image.1 hz
    cases r with
    | inl r =>
      have hr : π.symm r.val=q.1 r := congrFun (congrArg Prod.fst he) r
      exact π.symm_apply_eq.1 hr
    | inr c =>
      exact (congrFun (congrArg Prod.snd he) c).symm
  · intro ha; apply Prod.ext <;> funext z
    · apply π.symm_apply_eq.mpr; exact ha _ (mem_image_of_mem (edge q) (mem_univ (Sum.inl z)))
    · exact (ha _ (mem_image_of_mem (edge q) (mem_univ (Sum.inr z)))).symm

/-- Every good visible configuration has exactly the same number of completions. -/
theorem observation_fiber {M} {R C : Finset (Fin M)} (q : Observation R C) (hq : good q) :
    Fintype.card {π : Equiv.Perm (Fin M) // readout R C π=q} = (M-(R.card+C.card)).factorial := by
  classical
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair
    (fun y ↦ (edge q y).2) (fun y ↦ (edge q y).1) (col_inj q hq) (row_inj q hq)
  have ha : agrees (exposedBoard q) π := by
    intro z hz; obtain ⟨y,_,rfl⟩ := mem_image.1 hz; exact (hπ y).symm
  have hc := completion_count _ π ha
  rw [exposed_card q hq] at hc
  simp only [← observation_agrees] at hc
  simpa [Fintype.card_subtype] using hc

/-- Compose with one fixed compatible permutation to identify all completions
with the uniform permutation of the remaining source columns. -/
@[expose] noncomputable def residualEquiv {M} (U : Finset (Edge M)) (σ : Equiv.Perm (Fin M))
    (hσ : agrees U σ) : Equiv.Perm {c // c∉U.image Prod.snd} ≃ {π : Equiv.Perm (Fin M) // agrees U π} := by
  classical
  let C := U.image Prod.snd
  let fixed := {f : Equiv.Perm (Fin M) // ∀ c, ¬c∉C → f c=c}
  let base : Equiv.Perm {c // c∉C} ≃ fixed := Equiv.Perm.subtypeEquivSubtypePerm _
  refine base.trans { toFun := fun f ↦ ⟨f.val.trans σ, ?_⟩,
                      invFun := fun π ↦ ⟨π.val.trans σ.symm, ?_⟩,
                      left_inv := ?_, right_inv := ?_ }
  · intro e he
    have hc : e.2∈C := mem_image_of_mem _ he
    change e.1=σ (f.val e.2)
    rw [f.property _ (not_not_intro hc)]; exact hσ _ he
  · intro c hc
    obtain ⟨e,he,rfl⟩ := mem_image.1 (Classical.not_not.mp hc)
    change σ.symm (π.val e.2)=e.2
    rw [← π.property e he,hσ e he]; simp
  · intro f; apply Subtype.ext; apply Equiv.ext; intro c; simp
  · intro π; apply Subtype.ext; apply Equiv.ext; intro c; simp

theorem residual_at {M} (U : Finset (Edge M)) (σ : Equiv.Perm (Fin M)) (hσ : agrees U σ)
    (τ : Equiv.Perm {c // c∉U.image Prod.snd}) (c : Fin M) :
    (residualEquiv U σ hσ τ).val c = σ (τ.ofSubtype c) := rfl

/-- Exact conditional avoidance after prescribing an arbitrary compatible set of pairs.
The right side is computed by a uniformly random permutation of only the unused columns. -/
theorem conditional_avoid {M} (U B : Finset (Edge M)) (σ : Equiv.Perm (Fin M))
    (hσ : agrees U σ) (knownSafe : ∀ e∈B, e.2∈U.image Prod.snd → e.1≠σ e.2) :
    Rendezvous.prob (fun π : {π : Equiv.Perm (Fin M) // agrees U π} ↦
        ∀ e∈B, e.1≠π.val e.2) =
    Rendezvous.prob (fun τ : Equiv.Perm {c // c∉U.image Prod.snd} ↦
        ∀ a b : {c // c∉U.image Prod.snd}, (σ a.val,b.val)∈B → a≠τ b) := by
  classical
  symm; apply Rendezvous.prob_congr (residualEquiv U σ hσ)
  intro τ; constructor
  · intro hr e he heq
    rw [residual_at] at heq
    by_cases hc : e.2∈U.image Prod.snd
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ (not_not_intro hc)] at heq
      exact knownSafe _ he hc heq
    · let b : {c // c∉U.image Prod.snd} := ⟨e.2,hc⟩
      have hh : e.1=σ (τ b).val := by simpa [b,Equiv.Perm.ofSubtype_apply_of_mem τ hc] using heq
      have hb : (σ (τ b).val,b.val)∈B := by rw [← hh]; exact he
      exact hr (τ b) b hb rfl
  · intro ha a b hb hab
    have heq := ha (σ a.val,b.val) hb
    apply heq
    rw [residual_at,Equiv.Perm.ofSubtype_apply_of_mem τ b.property]
    exact congrArg (fun z ↦ σ z.val) hab

/-- Independent coordinates with no repetitions and no forbidden crossings
are precisely a pair of embeddings into the opposite complements. -/
noncomputable def goodEquiv {M} (R C : Finset (Fin M)) :
    {q : Observation R C // good q} ≃ (R ↪ {c // c∉C}) × (C ↪ {r // r∉R}) where
  toFun q := (⟨fun r ↦ ⟨q.val.1 r,q.property.2.2.1 r⟩,
                 fun _ _ h ↦ q.property.1 (congrArg Subtype.val h)⟩,
               ⟨fun c ↦ ⟨q.val.2 c,q.property.2.2.2 c⟩,
                 fun _ _ h ↦ q.property.2.1 (congrArg Subtype.val h)⟩)
  invFun t := ⟨(fun r ↦ (t.1 r).val,fun c ↦ (t.2 c).val),
    fun _ _ h ↦ t.1.injective (Subtype.ext h),fun _ _ h ↦ t.2.injective (Subtype.ext h),
    fun r ↦ (t.1 r).property,fun c ↦ (t.2 c).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact count of good independent samples before dividing by M^(|R|+|C|). -/
theorem count_good {M} (R C : Finset (Fin M)) :
    Fintype.card {q : Observation R C // good q} =
    (M-C.card).descFactorial R.card * (M-R.card).descFactorial C.card := by
  classical
  rw [Fintype.card_congr (goodEquiv R C)]
  simp [Fintype.card_subtype_compl]

/-- A good observation is at least as likely under a uniform permutation as
under independent unrestricted choices of all its visible coordinates. -/
theorem atom_domination {M} (hM : 0<M) {R C : Finset (Fin M)} (q : Observation R C) (hq : good q) :
    1 / ((M:ℝ)^(R.card+C.card)) ≤
    (Fintype.card {π : Equiv.Perm (Fin M) // readout R C π=q}:ℝ)/(M.factorial:ℝ) := by
  classical
  let s := R.card+C.card
  have hsize : s≤M := by
    have h := Fintype.card_le_of_injective _ (row_inj q hq)
    simpa [s] using h
  rw [observation_fiber q hq]
  apply (div_le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hM) _) (by positivity)).2
  rw [one_mul]
  exact_mod_cast (show M.factorial ≤ (M-s).factorial*M^s from
    (Nat.factorial_mul_descFactorial hsize).symm.trans_le
      (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow M s)))

/-- The true distribution dominates independent sampling on every good atom,
even when the reward is an arbitrary nonnegative function of all revealed labels. -/
theorem payoff_domination {M} (hM : 0<M) (R C : Finset (Fin M))
    (reward : Observation R C → ℝ) (hpos : ∀ q, 0≤reward q) :
    (∑ q : Observation R C, if good q then reward q else 0) / ((M:ℝ)^(R.card+C.card)) ≤
    (∑ π : Equiv.Perm (Fin M), reward (readout R C π))/(M.factorial:ℝ) := by
  classical
  rw [← Fintype.sum_fiberwise (readout R C) (fun π ↦ reward (readout R C π))]
  simp_rw [div_eq_mul_inv,sum_mul]
  apply sum_le_sum; intro q _
  have fix (π : {π : Equiv.Perm (Fin M) // readout R C π=q}) : reward (readout R C π.val)=reward q :=
    congrArg reward π.property
  simp_rw [fix]; simp only [sum_const,nsmul_eq_mul,card_univ]
  by_cases hq : good q
  · simp only [hq,ite_true]
    have h := mul_le_mul_of_nonneg_right (atom_domination hM q hq) (hpos q)
    simpa [div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm] using h
  · simp only [hq,ite_false,zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hpos q) (inv_nonneg.mpr (Nat.cast_nonneg _)))

end RendezvousExposure

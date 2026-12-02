module

public import ExchangeError
public import Exposure

/-! A conditional Poisson lower bound for a forbidden board after exposing
some matched pairs. All probabilities are counts under finite permutations. -/
public section
namespace RendezvousResidual
open Finset RendezvousSparse RendezvousExchange RendezvousExposure

private theorem avoidance {M} (B : Finset (Edge M)) :
    Rendezvous.prob (fun π : Equiv.Perm (Fin M) ↦ ∀ e∈B, e.1 ≠ π e.2) =
      (∑ π : Equiv.Perm (Fin M), if hits B π=0 then (1:ℝ) else 0)/(M.factorial:ℝ) := by
  classical
  have hh (π : Equiv.Perm (Fin M)) : (∀ e∈B, e.1≠π e.2) ↔ hits B π=0 := by
    simp [hits,filter_eq_empty_iff]
  simp_rw [hh]
  simp [Rendezvous.prob,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_subtype]

abbrev Unused {M : ℕ} (U : Finset (Edge M)) := {c // c∉U.image Prod.snd}

private def entry {M K} {U : Finset (Edge M)} (σ : Equiv.Perm (Fin M))
    (e : Fin K ≃ Unused U) (x : Edge K) : Edge M := (σ (e x.1).val,(e x.2).val)

private theorem entry_inj {M K} {U : Finset (Edge M)} (σ : Equiv.Perm (Fin M))
    (e : Fin K ≃ Unused U) : Function.Injective (entry σ e) := by
  intro a b h
  have hh := Prod.mk.inj (show (σ (e a.1).val,(e a.2).val)=(σ (e b.1).val,(e b.2).val) from h)
  exact Prod.ext (e.injective (Subtype.ext (σ.injective hh.1))) (e.injective (Subtype.ext hh.2))

def remaining {M K} {U : Finset (Edge M)} (B : Finset (Edge M)) (σ : Equiv.Perm (Fin M))
    (e : Fin K ≃ Unused U) := univ.filter fun x : Edge K ↦ entry σ e x ∈ B

theorem remaining_card {M K} {U : Finset (Edge M)} (B : Finset (Edge M))
    (σ : Equiv.Perm (Fin M)) (e : Fin K ≃ Unused U) : (remaining B σ e).card ≤ B.card := by
  apply card_le_card_of_injOn (entry σ e) (fun _ hx ↦ (mem_filter.1 hx).2) (entry_inj σ e).injOn

/-- Only edges with two unused endpoints can enter the residual board. -/
theorem remaining_card_light {M K} {U : Finset (Edge M)} (B : Finset (Edge M))
    (R C : Finset (Fin M)) (σ : Equiv.Perm (Fin M)) (e : Fin K ≃ Unused U)
    (hr : ∀ c : Unused U,σ c.val∉R) (hc : ∀ c : Unused U,c.val∉C) :
    (remaining B σ e).card≤(B.filter (fun x ↦ x.1∉R ∧ x.2∉C)).card := by
  apply card_le_card_of_injOn (entry σ e) _ (entry_inj σ e).injOn
  intro x hx
  exact mem_filter.2 ⟨(mem_filter.1 hx).2,hr (e x.1),hc (e x.2)⟩

theorem remaining_degree {M K D} {U : Finset (Edge M)} (B : Finset (Edge M))
    (σ : Equiv.Perm (Fin M)) (e : Fin K ≃ Unused U)
    (hr : ∀ c : Unused U, (B.filter (fun x ↦ x.1=σ c.val)).card ≤ D)
    (hc : ∀ c : Unused U, (B.filter (fun x ↦ x.2=c.val)).card ≤ D) : bounded (remaining B σ e) D := by
  constructor
  · intro i; apply le_trans _ (hr (e i))
    apply card_le_card_of_injOn (entry σ e) _ (entry_inj σ e).injOn
    intro x hx; obtain ⟨h₁,h₂⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨(mem_filter.1 h₁).2,congrArg (fun a ↦ σ (e a).val) h₂⟩
  · intro j; apply le_trans _ (hc (e j))
    apply card_le_card_of_injOn (entry σ e) _ (entry_inj σ e).injOn
    intro x hx; obtain ⟨h₁,h₂⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨(mem_filter.1 h₁).2,congrArg (fun a ↦ (e a).val) h₂⟩

theorem conditional_remaining {M K} (U B : Finset (Edge M)) (σ : Equiv.Perm (Fin M))
    (hσ : agrees U σ) (hB : Disjoint U B) (e : Fin K ≃ Unused U) :
    Rendezvous.prob (fun π : {π : Equiv.Perm (Fin M) // agrees U π} ↦ ∀ x∈B, x.1≠π.val x.2) =
    Rendezvous.prob (fun π : Equiv.Perm (Fin K) ↦ ∀ x∈remaining B σ e, x.1≠π x.2) := by
  have hs (x : Edge M) (hx : x∈B) (hy : x.2∈U.image Prod.snd) : x.1≠σ x.2 := by
    obtain ⟨u,hu,hc⟩ := mem_image.1 hy
    intro heq
    have eq : u=x := Prod.ext ((hσ _ hu).trans ((congrArg σ hc).trans heq.symm)) hc
    exact disjoint_left.1 hB hu (eq ▸ hx)
  rw [conditional_avoid U B σ hσ hs]; symm
  apply Rendezvous.prob_congr e.permCongr
  intro π; constructor
  · intro h a b he hab
    obtain ⟨i,rfl⟩ := e.surjective a
    obtain ⟨j,rfl⟩ := e.surjective b
    apply h (i,j) (mem_filter.2 ⟨mem_univ _,he⟩)
    apply e.injective
    simpa [Equiv.permCongr_apply] using hab
  · intro h x hx heq
    apply h (e x.1) (e x.2) (mem_filter.1 hx).2
    simpa [Equiv.permCongr_apply] using congrArg e heq

/-- A conditional bound in terms of original board size, remaining order,
and the maximal degree at still unused rows and columns. -/
theorem conditional_sparse_bound {M K D J} (U B : Finset (Edge M)) (σ : Equiv.Perm (Fin M))
    (hσ : agrees U σ) (hsafe : Disjoint U B) (e : Fin K ≃ Unused U) (hK : 2≤K)
    (hr : ∀ c : Unused U, (B.filter (fun x ↦ x.1=σ c.val)).card≤D)
    (hc : ∀ c : Unused U, (B.filter (fun x ↦ x.2=c.val)).card≤D)
    (hm : (remaining B σ e).card≤J) :
    Real.exp (-(J:ℝ)/K)-((1+2*(D:ℝ))/K+J/((K:ℝ)*(K-1:ℕ))) ≤
    Rendezvous.prob (fun π : {π : Equiv.Perm (Fin M) // agrees U π} ↦ ∀ x∈B, x.1≠π.val x.2) := by
  let V := remaining B σ e
  have hb := sparse_poisson hK V (remaining_degree B σ e hr hc)
  have h₁ := (abs_le.mp hb).1
  have hz : (V.card:ℝ) ≤ J := by exact_mod_cast hm
  have he := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hz) (Nat.cast_nonneg K))
  have hw := div_le_div_of_nonneg_right hz (show 0≤(K:ℝ)*(K-1:ℕ) by positivity)
  rw [conditional_remaining U B σ hσ hsafe e, avoidance]
  change _ ≤ (∑ π, if hits V π=0 then (1:ℝ) else 0)/(K.factorial:ℝ)
  linarith only [h₁,he,hw]

theorem conditional_sparse {M K D} (U B : Finset (Edge M)) (σ : Equiv.Perm (Fin M))
    (hσ : agrees U σ) (hsafe : Disjoint U B) (e : Fin K ≃ Unused U) (hK : 2≤K)
    (hr : ∀ c : Unused U, (B.filter (fun x ↦ x.1=σ c.val)).card≤D)
    (hc : ∀ c : Unused U, (B.filter (fun x ↦ x.2=c.val)).card≤D) :
    Real.exp (-(B.card:ℝ)/K)-((1+2*(D:ℝ))/K+B.card/((K:ℝ)*(K-1:ℕ))) ≤
    Rendezvous.prob (fun π : {π : Equiv.Perm (Fin M) // agrees U π} ↦ ∀ x∈B, x.1≠π.val x.2) :=
  conditional_sparse_bound U B σ hσ hsafe e hK hr hc (remaining_card B σ e)

end RendezvousResidual

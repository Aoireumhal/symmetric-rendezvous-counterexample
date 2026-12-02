module

public import ResidualBoard
public import Stars

/-! Uniform finite avoidance bound for a board with both heavy rows and heavy
columns. No estimate is assumed for their degrees. -/
public section
namespace RendezvousHeavy
open Finset RendezvousSparse RendezvousExposure RendezvousResidual RendezvousStars

@[expose] def rowStars {M} (B : Finset (Edge M)) (C : Finset (Fin M)) (r : Fin M) :=
  univ.filter (fun c ↦ (r,c)∈B ∧ c∉C)

@[expose] def colStars {M} (B : Finset (Edge M)) (R : Finset (Fin M)) (c : Fin M) :=
  univ.filter (fun r ↦ (r,c)∈B ∧ r∉R)

@[expose] def gate {M} (B : Finset (Edge M)) (R C : Finset (Fin M)) (q : Observation R C) : Prop :=
  good q ∧ (∀ r, q.1 r∉rowStars B C r.val) ∧ (∀ c,q.2 c∉colStars B R c.val)

private theorem disjoint_gate {M} (B : Finset (Edge M)) (R C : Finset (Fin M)) (q : Observation R C)
    (hg : gate B R C q) : Disjoint (exposedBoard q) B := by
  apply disjoint_left.mpr; intro z hz hb
  rcases exposed_cases q hz with ⟨r,rfl⟩|⟨c,rfl⟩
  · exact hg.2.1 r (mem_filter.2 ⟨mem_univ _,hb,hg.1.2.2.1 r⟩)
  · exact hg.2.2 c (mem_filter.2 ⟨mem_univ _,hb,hg.1.2.2.2 c⟩)

private theorem unused_card {M} (U : Finset (Edge M)) (σ : Equiv.Perm (Fin M)) (hσ : agrees U σ) :
    Fintype.card (Unused U)=M-U.card := by
  have hc : (U.image Prod.snd).card=U.card := by
    apply card_image_of_injOn; intro a ha b hb h
    exact Prod.ext ((hσ _ ha).trans ((congrArg σ h).trans (hσ _ hb).symm)) h
  rw [show Fintype.card (Unused U)=_ from Fintype.card_subtype_compl (fun c ↦ c∈U.image Prod.snd)]
  simp only [Fintype.card_fin,Fintype.card_coe,hc]

private theorem gate_survival {M D J : ℕ} (B : Finset (Edge M)) (R C : Finset (Fin M))
    (hr : ∀ r∉R, (B.filter (fun e ↦ e.1=r)).card≤D)
    (hc : ∀ c∉C, (B.filter (fun e ↦ e.2=c)).card≤D) (hK : 2≤M-(R.card+C.card))
    (hm : (B.filter (fun z ↦ z.1∉R ∧ z.2∉C)).card≤J)
    (q : Observation R C) (hg : gate B R C q) :
    let K:=M-(R.card+C.card)
    max 0 (Real.exp (-(J:ℝ)/K)-((1+2*(D:ℝ))/K+J/((K:ℝ)*(K-1:ℕ)))) ≤
    Rendezvous.prob (fun π : {π : Equiv.Perm (Fin M) // readout R C π=q} ↦ ∀ z∈B, z.1≠π.val z.2) := by
  classical
  let U := exposedBoard q
  let K := M-(R.card+C.card)
  have hnon : 0<Fintype.card {π : Equiv.Perm (Fin M) // readout R C π=q} := by
    rw [observation_fiber q hg.1]; exact Nat.factorial_pos _
  obtain ⟨⟨σ,hq⟩⟩ := Fintype.card_pos_iff.mp hnon
  have hσ := (observation_agrees q σ).1 hq
  have hu : Fintype.card (Unused U)=K := (unused_card U σ hσ).trans (by rw [exposed_card q hg.1])
  let e : Fin K ≃ Unused U := (finCongr hu.symm).trans (Fintype.equivFin _).symm
  have row (c : Unused U) : σ c.val∉R := by
    intro hmem; let r : R := ⟨σ c.val,hmem⟩
    have hr := row_mem q r
    have hv : σ c.val=σ (q.1 r) := hσ _ hr
    exact c.property (σ.injective hv ▸ mem_image_of_mem Prod.snd hr)
  have col (c : Unused U) : c.val∉C := by
    intro hmem; let j : C := ⟨c.val,hmem⟩
    exact c.property (mem_image_of_mem _ (column_mem q j))
  have hv := conditional_sparse_bound U B σ hσ (disjoint_gate B R C q hg) e hK
    (fun c ↦ hr _ (row c)) (fun c ↦ hc _ (col c)) ((remaining_card_light B R C σ e row col).trans hm)
  let eqv : {π : Equiv.Perm (Fin M) // readout R C π=q} ≃ {π : Equiv.Perm (Fin M) // agrees U π} :=
    { toFun := fun π ↦ ⟨π.val,(observation_agrees q π.val).1 π.property⟩
      invFun := fun π ↦ ⟨π.val,(observation_agrees q π.val).2 π.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have he := Rendezvous.prob_congr eqv
    (p := fun π ↦ ∀ z∈B, z.1≠π.val z.2) (q := fun π ↦ ∀ z∈B, z.1≠π.val z.2) (fun _ ↦ Iff.rfl)
  rw [he]; exact max_le (by unfold Rendezvous.prob; positivity) hv

private theorem true_gate {M : ℕ} (hM : 0<M) (B : Finset (Edge M)) (R C : Finset (Fin M)) (hs : R.card+C.card≤M) :
    max 0 (1-(∑ r : R,(rowStars B C r.val).card:ℕ)/(M:ℝ))*
      max 0 (1-(∑ c : C,(colStars B R c.val).card:ℕ)/(M:ℝ))-((R.card+C.card:ℕ):ℝ)^2/M ≤
      Rendezvous.prob (fun π : Equiv.Perm (Fin M) ↦ gate B R C (readout R C π)) := by
  classical
  let g := gate B R C
  let reward := fun q : Observation R C ↦ if g q then (1:ℝ) else 0
  have h₁ := independent_gate hM R C hs (fun r ↦ rowStars B C r.val) (fun c ↦ colStars B R c.val)
  have h₂ := payoff_domination hM R C reward (fun q ↦ by dsimp [reward]; split <;> norm_num)
  have hw (q : Observation R C) : (if good q then reward q else 0)=reward q := by
    by_cases hq : good q
    · simp [hq]
    · have hn : ¬g q := fun h ↦ hq h.1
      simp [hq,reward,hn]
  simp_rw [hw] at h₂
  have hβ : Fintype.card (Observation R C)=M^(R.card+C.card) := by simp [Observation,pow_add]
  rw [prob_as_sum] at h₁ ⊢
  rw [hβ,Nat.cast_pow] at h₁
  simp only [Fintype.card_perm,Fintype.card_fin] at ⊢
  apply h₁.trans
  convert h₂ using 1
  · congr 1; apply sum_congr rfl; intro q _
    dsimp only [reward,g,gate]
    split <;> rename_i he
    · exact (ite_eq_left he).symm
    · exact (ite_eq_right he).symm

/-- Finite mixed heavy/light board theorem. The error terms use only the
number of designated rows and columns and the degree at unmarked endpoints. -/
theorem board_lower_light {M D J : ℕ} (B : Finset (Edge M)) (R C : Finset (Fin M))
    (hr : ∀ r∉R, (B.filter (fun e ↦ e.1=r)).card≤D)
    (hc : ∀ c∉C, (B.filter (fun e ↦ e.2=c)).card≤D) (hK : 2≤M-(R.card+C.card))
    (hm : (B.filter (fun z ↦ z.1∉R ∧ z.2∉C)).card≤J) :
    let s:=R.card+C.card
    let K:=M-s
    max 0 (Real.exp (-(J:ℝ)/K)-((1+2*(D:ℝ))/K+J/((K:ℝ)*(K-1:ℕ)))) *
    (max 0 (1-(∑ r : R,(rowStars B C r.val).card:ℕ)/(M:ℝ))*
      max 0 (1-(∑ c : C,(colStars B R c.val).card:ℕ)/(M:ℝ))-(s:ℝ)^2/M) ≤
      Rendezvous.prob (fun π : Equiv.Perm (Fin M) ↦ ∀ z∈B,z.1≠π z.2) := by
  have h := true_gate (by omega : 0<M) B R C (by omega)
  exact (mul_le_mul_of_nonneg_left h (le_max_left ..)).trans
    (conditioned_gate (readout R C) (gate B R C) (fun π ↦ ∀ z∈B,z.1≠π z.2) _
      (gate_survival B R C hr hc hK hm))

theorem board_lower {M D : ℕ} (B : Finset (Edge M)) (R C : Finset (Fin M))
    (hr : ∀ r∉R, (B.filter (fun e ↦ e.1=r)).card≤D)
    (hc : ∀ c∉C, (B.filter (fun e ↦ e.2=c)).card≤D) (hK : 2≤M-(R.card+C.card)) :
    let s:=R.card+C.card
    let K:=M-s
    max 0 (Real.exp (-(B.card:ℝ)/K)-((1+2*(D:ℝ))/K+B.card/((K:ℝ)*(K-1:ℕ)))) *
    (max 0 (1-(∑ r : R,(rowStars B C r.val).card:ℕ)/(M:ℝ))*
      max 0 (1-(∑ c : C,(colStars B R c.val).card:ℕ)/(M:ℝ))-(s:ℝ)^2/M) ≤
      Rendezvous.prob (fun π : Equiv.Perm (Fin M) ↦ ∀ z∈B,z.1≠π z.2) :=
  board_lower_light B R C hr hc hK (card_filter_le ..)

end RendezvousHeavy

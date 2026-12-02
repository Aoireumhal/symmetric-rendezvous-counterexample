module

public import HeavyBoard
import all ResidualBoard
import all HeavyBoard
import all GridBridge

/-! Upper bounds for avoiding sparse forbidden pairs after exposing the
partners of the two waiting locations. -/
@[expose] public section
namespace RendezvousGrouped
open Finset Rendezvous RendezvousSparse RendezvousExposure RendezvousResidual RendezvousExchange
noncomputable section

private theorem removed_rows_count {N D : ℕ} (S : Finset (Edge N)) (h : bounded S D)
    (R : Finset (Fin N)) :
    (S.filter fun x => x.1 ∈ R).card ≤ R.card*D := by
  have inc : (S.filter fun x => x.1 ∈ R) ⊆
      R.biUnion (fun r => S.filter fun x => x.1=r) := by
    intro x hx
    obtain ⟨mem,hit⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨x.1,hit,mem_filter.mpr ⟨mem,rfl⟩⟩
  apply (card_le_card inc).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _r ∈ R, D := sum_le_sum (fun r _ => h.1 r)
    _ = _ := by simp

private theorem removed_cols_count {N D : ℕ} (S : Finset (Edge N)) (h : bounded S D)
    (C : Finset (Fin N)) :
    (S.filter fun x => x.2 ∈ C).card ≤ C.card*D := by
  have inc : (S.filter fun x => x.2 ∈ C) ⊆
      C.biUnion (fun c => S.filter fun x => x.2=c) := by
    intro x hx
    obtain ⟨mem,hit⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨x.2,hit,mem_filter.mpr ⟨mem,rfl⟩⟩
  apply (card_le_card inc).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _c ∈ C, D := sum_le_sum (fun c _ => h.2 c)
    _ = _ := by simp

private theorem remaining_card_lower {N K D : ℕ} (U B : Finset (Edge N))
    (σ : Equiv.Perm (Fin N)) (hσ : agrees U σ) (e : Fin K ≃ Unused U) (h : bounded B D) :
    B.card ≤ (remaining B σ e).card+2*U.card*D := by
  let R := U.image Prod.fst
  let C := U.image Prod.snd
  let off (x : Edge N) := x.1∈R ∨ x.2∈C
  have count := card_filter_add_card_filter_not (s:=B) off
  have lost : (B.filter off).card ≤ R.card*D+C.card*D := by
    have inc : B.filter off ⊆ (B.filter fun x => x.1∈R) ∪ (B.filter fun x => x.2∈C) := by
      intro x hx
      obtain ⟨mem,hr | hc⟩ := mem_filter.mp hx
      · exact mem_union_left _ (mem_filter.mpr ⟨mem,hr⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem,hc⟩)
    exact (card_le_card inc).trans ((card_union_le _ _).trans
      (Nat.add_le_add (removed_rows_count B h R) (removed_cols_count B h C)))
  have kept : (B.filter fun x => ¬off x).card ≤ (remaining B σ e).card := by
    have inc : B.filter (fun x => ¬off x) ⊆ (remaining B σ e).image (entry σ e) := by
      intro x hx
      obtain ⟨mem,away⟩ := mem_filter.mp hx
      have hcol : x.2 ∉ C := fun z => away (Or.inr z)
      have hrow : σ.symm x.1 ∉ C := by
        intro z
        obtain ⟨u,hu,he⟩ := mem_image.mp z
        have h₁ : u.1=x.1 := by
          change u.2=σ.symm x.1 at he
          rw [hσ u hu,he,σ.apply_symm_apply]
        exact away (Or.inl (h₁ ▸ mem_image_of_mem Prod.fst hu))
      let a : Unused U := ⟨σ.symm x.1,hrow⟩
      let b : Unused U := ⟨x.2,hcol⟩
      have er : entry σ e (e.symm a,e.symm b)=x := by
        simp only [entry,Equiv.apply_symm_apply,a,b]
      exact mem_image.mpr ⟨(e.symm a,e.symm b),mem_filter.mpr ⟨mem_univ _,er ▸ mem⟩,er⟩
    exact (card_le_card inc).trans card_image_le
  have r : R.card*D ≤ U.card*D := Nat.mul_le_mul_right D card_image_le
  have c : C.card*D ≤ U.card*D := Nat.mul_le_mul_right D card_image_le
  rw [Nat.mul_assoc,two_mul]
  omega

/-- Upper Poisson estimate retaining a lower bound on the size of the
residual board after revealing a compatible set of edges. -/
theorem conditional_sparse_upper {N K D : ℕ} (U B : Finset (Edge N))
    (σ : Equiv.Perm (Fin N)) (hσ : agrees U σ)
    (e : Fin K ≃ Unused U) (hK : 2≤K) (h : bounded B D) :
    prob (fun π : {π : Equiv.Perm (Fin N) // agrees U π} => ∀ x∈B, x.1≠π.val x.2) ≤
      Real.exp (-((B.card-2*U.card*D:ℕ):ℝ)/K)+
        ((1+2*(D:ℝ))/K+(B.card:ℝ)/((K:ℝ)*(K-1:ℕ))) := by
  by_cases disj : Disjoint U B
  · let V := remaining B σ e
    have hb := sparse_poisson hK V (remaining_degree B σ e (fun c => h.1 (σ c.val))
      (fun c => h.2 c.val))
    have h₁ := (abs_le.mp hb).2
    have lower : ((B.card-2*U.card*D:ℕ):ℝ) ≤ V.card := by
      exact_mod_cast (Nat.sub_le_iff_le_add.mpr (remaining_card_lower U B σ hσ e h))
    have upper : (V.card:ℝ) ≤ B.card := by exact_mod_cast remaining_card B σ e
    have exp := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg lower) (Nat.cast_nonneg K))
    have frac := div_le_div_of_nonneg_right upper (show 0≤(K:ℝ)*(K-1:ℕ) by positivity)
    rw [conditional_remaining U B σ hσ disj e,RendezvousResidual.avoidance]
    change (∑ π, if hits V π=0 then (1:ℝ) else 0)/(K.factorial:ℝ)≤_
    linarith only [h₁,exp,frac]
  · obtain ⟨x,hx,hb⟩ := not_disjoint_iff.mp disj
    have no (π : {π : Equiv.Perm (Fin N) // agrees U π}) :
        ¬(∀ x∈B,x.1≠π.val x.2) := fun miss => miss x hb (π.property x hx)
    classical
    rw [RendezvousStars.prob_as_sum]
    simp only [no,ite_false,sum_const_zero,zero_div]
    positivity


private theorem conditioned_gate_upper {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (accept : β → Prop) (event : α → Prop) (a : ℝ)
    (hcond : ∀ q, accept q → prob (fun x : {x // f x=q} => event x.val) ≤ a) :
    prob (fun x => accept (f x) ∧ event x) ≤ a*prob (fun x => accept (f x)) := by
  classical
  simp only [RendezvousStars.prob_as_sum]
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Fintype.sum_fiberwise f (fun x => if accept (f x) then (1:ℝ) else 0),
    ← Fintype.sum_fiberwise f (fun x => if accept (f x) ∧ event x then (1:ℝ) else 0),mul_sum]
  apply sum_le_sum
  intro q _
  have he (x : {x // f x=q}) : f x.val=q := x.property
  simp_rw [he]
  by_cases hq : accept q
  · simp only [hq,true_and,ite_true,sum_const,nsmul_eq_mul,mul_one,card_univ]
    let F := {x // f x=q}
    have hf := hcond q hq
    rw [RendezvousStars.prob_as_sum] at hf
    by_cases hempty : Fintype.card F=0
    · let _ : IsEmpty F := Fintype.card_eq_zero_iff.mp hempty
      simp
    · exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hempty))).1 hf
  · simp [hq]

private theorem singleton_subtype_unique {N : ℕ} (r : Fin N)
    (x : ({r} : Finset (Fin N))) : x = ⟨r,mem_singleton_self r⟩ :=
  Subtype.ext (mem_singleton.mp x.property)

private theorem singleton_good {N : ℕ} (r c : Fin N)
    (q : Observation ({r} : Finset (Fin N)) ({c} : Finset (Fin N))) :
    good q ↔ q.1 ⟨r,mem_singleton_self r⟩ ≠ c ∧ q.2 ⟨c,mem_singleton_self c⟩ ≠ r := by
  constructor
  · intro h
    simpa only [mem_singleton] using
      And.intro (h.2.2.1 ⟨r,mem_singleton_self r⟩) (h.2.2.2 ⟨c,mem_singleton_self c⟩)
  · rintro ⟨u,v⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro x y _
      exact (singleton_subtype_unique r x).trans (singleton_subtype_unique r y).symm
    · intro x y _
      exact (singleton_subtype_unique c x).trans (singleton_subtype_unique c y).symm
    · intro x
      simpa only [singleton_subtype_unique r x,mem_singleton] using u
    · intro x
      simpa only [singleton_subtype_unique c x,mem_singleton] using v

private theorem exceptional_home_probability {n : ℕ} (r c : Location n) :
    prob (fun π : Renaming n => ¬good (readout ({r} : Finset (Location n)) {c} π)) =
      1/(n+2:ℕ) := by
  rw [← chance_hit n r c]
  apply prob_congr (Equiv.refl _)
  intro π
  rw [singleton_good]
  change ¬(π.symm r ≠ c ∧ π c ≠ r) ↔ r=π c
  constructor
  · intro bad
    by_contra neq
    exact bad ⟨fun eq => neq (π.symm_apply_eq.mp eq),Ne.symm neq⟩
  · intro eq no
    exact no.2 eq.symm

def lightPairs {N : ℕ} (B : Finset (Edge N)) (r c : Fin N) :=
  B.filter (fun e => e.1≠r ∧ e.2≠c)

/-- Exact conditioning on the two home matches, followed by the sparse
upper estimate on the light subboard. The first term accounts for home
coincidence, regardless of whether the board contains a simultaneous wait. -/
theorem two_home_board_upper {n D : ℕ} (B : Finset (Edge (n+2))) (r c : Location n)
    (hn : 4≤n+2) (h : bounded (lightPairs B r c) D) :
    prob (fun π : Renaming n => ∀ x∈B,x.1≠π x.2) ≤
      1/(n+2:ℕ) +
      (Real.exp (-(((lightPairs B r c).card-4*D:ℕ):ℝ)/n)+
        ((1+2*(D:ℝ))/n+((lightPairs B r c).card:ℝ)/((n:ℝ)*(n-1:ℕ))))*
      prob (fun π : Renaming n => RendezvousHeavy.gate B {r} {c} (readout {r} {c} π)) := by
  classical
  let R : Finset (Location n) := {r}
  let C : Finset (Location n) := {c}
  let V := lightPairs B r c
  let g := RendezvousHeavy.gate B R C
  let f := readout R C
  let E (π : Renaming n) := ∀ x∈V,x.1≠π x.2
  let a := Real.exp (-((V.card-4*D:ℕ):ℝ)/n)+
        ((1+2*(D:ℝ))/n+(V.card:ℝ)/((n:ℝ)*(n-1:ℕ)))
  have inc (π : Renaming n) (miss : ∀ x∈B,x.1≠π x.2) :
      ¬good (f π) ∨ (g (f π) ∧ E π) := by
    by_cases hg : good (f π)
    · right
      refine ⟨⟨hg, ?_, ?_⟩,fun x hx => miss x (mem_filter.mp hx).1⟩
      · intro i bad
        exact miss (i.val,π.symm i.val) (mem_filter.mp bad).2.1 (π.apply_symm_apply _).symm
      · intro j bad
        exact miss (π j.val,j.val) (mem_filter.mp bad).2.1 rfl
    · exact Or.inl hg
  have each (q) (hq : g q) :
      prob (fun π : {π : Renaming n // f π=q} => E π.val) ≤ a := by
    let U := exposedBoard q
    have hnon : 0<Fintype.card {π : Renaming n // f π=q} := by
      rw [observation_fiber q hq.1]
      exact Nat.factorial_pos _
    obtain ⟨⟨σ,hs⟩⟩ := Fintype.card_pos_iff.mp hnon
    have hσ : agrees U σ := (observation_agrees q σ).mp hs
    have hc : U.card=2 := by rw [exposed_card q hq.1]; simp [R,C]
    have hu : Fintype.card (Unused U)=n := by rw [RendezvousHeavy.unused_card U σ hσ,hc]; omega
    let e : Fin n ≃ Unused U := (finCongr hu.symm).trans (Fintype.equivFin _).symm
    let equiv : {π : Renaming n // f π=q} ≃ {π : Renaming n // agrees U π} :=
      { toFun := fun π => ⟨π.val,(observation_agrees q π.val).mp π.property⟩
        invFun := fun π => ⟨π.val,(observation_agrees q π.val).mpr π.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have transfer := prob_congr equiv
      (p := fun π => E π.val) (q := fun π => E π.val) (fun _ => Iff.rfl)
    rw [transfer]
    simpa [a,hc,E] using conditional_sparse_upper U V σ hσ e (by omega) h
  have ag := conditioned_gate_upper f g E a each
  exact (Rendezvous.prob_mono inc).trans
    ((Rendezvous.prob_union (fun π => ¬good (f π)) (fun π => g (f π) ∧ E π)).trans (by
      rw [exceptional_home_probability r c]
      exact add_le_add_right ag _))

private theorem singleton_gate_iff {N : ℕ} (B : Finset (Edge N)) (r c : Fin N)
    (q : Observation ({r} : Finset (Fin N)) ({c} : Finset (Fin N))) :
    RendezvousHeavy.gate B {r} {c} q ↔
      q.1 ⟨r,mem_singleton_self r⟩ ∉ insert c (RendezvousHeavy.rowStars B {c} r) ∧
      q.2 ⟨c,mem_singleton_self c⟩ ∉ insert r (RendezvousHeavy.colStars B {r} c) := by
  rw [RendezvousHeavy.gate,singleton_good]
  simp only [mem_insert,not_or]
  constructor
  · rintro ⟨⟨a,b⟩,v,w⟩
    exact ⟨⟨a,v _⟩,⟨b,w _⟩⟩
  · rintro ⟨⟨a,v⟩,⟨b,w⟩⟩
    refine ⟨⟨a,b⟩,?_,?_⟩
    · intro x
      simpa only [singleton_subtype_unique r x] using v
    · intro x
      simpa only [singleton_subtype_unique c x] using w

/-- The accepted two-home exposure has an exactly factorized mass. -/
theorem two_home_gate_probability {N : ℕ} (B : Finset (Edge N)) (r c : Fin N) :
    prob (fun π : Equiv.Perm (Fin N) => RendezvousHeavy.gate B {r} {c} (readout {r} {c} π)) =
      ((N-1-(RendezvousHeavy.rowStars B {c} r).card:ℕ):ℝ) *
      ((N-1-(RendezvousHeavy.colStars B {r} c).card:ℕ):ℝ) *
      ((N-2).factorial:ℝ)/(N.factorial:ℝ) := by
  classical
  let R : Finset (Fin N) := {r}
  let C : Finset (Fin N) := {c}
  let G := RendezvousHeavy.gate B R C
  let F := readout R C
  let A := insert c (RendezvousHeavy.rowStars B C r)
  let Z := insert r (RendezvousHeavy.colStars B R c)
  let C0 := {x : Fin N // x ∉ A}
  let R0 := {x : Fin N // x ∉ Z}
  let e : {q : Observation R C // G q} ≃ C0 × R0 :=
    { toFun := fun q =>
        let h := (singleton_gate_iff B r c q.val).mp q.property
        (⟨q.val.1 ⟨r,mem_singleton_self r⟩,h.1⟩,⟨q.val.2 ⟨c,mem_singleton_self c⟩,h.2⟩)
      invFun := fun z =>
        ⟨(fun _ => z.1.val,fun _ => z.2.val),(singleton_gate_iff B r c _).mpr ⟨z.1.2,z.2.2⟩⟩
      left_inv := fun q => by
        apply Subtype.ext
        apply Prod.ext <;> funext i
        · change q.val.1 ⟨r,mem_singleton_self r⟩ = q.val.1 i
          rw [singleton_subtype_unique r i]
        · change q.val.2 ⟨c,mem_singleton_self c⟩ = q.val.2 i
          rw [singleton_subtype_unique c i]
      right_inv := fun _ => rfl }
  have ca : Fintype.card C0 = N-1-(RendezvousHeavy.rowStars B C r).card := by
    have nc : c ∉ RendezvousHeavy.rowStars B C r := by simp [RendezvousHeavy.rowStars,C]
    simp only [C0,Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe,A,
      card_insert_of_notMem nc,Nat.sub_sub]
    rw [Nat.add_comm]
  have cz : Fintype.card R0 = N-1-(RendezvousHeavy.colStars B R c).card := by
    have nr : r ∉ RendezvousHeavy.colStars B R c := by simp [RendezvousHeavy.colStars,R]
    simp only [R0,Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe,Z,
      card_insert_of_notMem nr,Nat.sub_sub]
    rw [Nat.add_comm]
  change prob (fun π => G (F π)) = _
  rw [RendezvousStars.prob_as_sum, ← Fintype.sum_fiberwise F (fun π => if G (F π) then (1:ℝ) else 0)]
  have fiber (q : Observation R C) : (∑ π : {π // F π=q}, if G (F π.val) then (1:ℝ) else 0) =
      (if G q then 1 else 0)*((N-2).factorial:ℝ) := by
    have agree (π : {π // F π=q}) : F π.val=q := π.property
    simp_rw [agree]
    by_cases hg : G q
    · have hf := observation_fiber q hg.1
      change Fintype.card {π // F π=q} = (N-2).factorial at hf
      simp [hg,hf]
    · simp [hg]
  simp_rw [fiber]
  rw [← sum_mul]
  have gate_count : (∑ q : Observation R C, if G q then (1:ℝ) else 0) =
      (Fintype.card {q : Observation R C // G q}:ℝ) := by
    simp [Fintype.card_subtype]
  rw [gate_count,Fintype.card_congr e,Fintype.card_prod,ca,cz]
  simp [Fintype.card_perm,R,C]

end
end RendezvousGrouped

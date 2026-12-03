module

public import LongPhysical
import all GridBridge

/-! Quantify the loss of distinct forbidden pairs from repeating the same
coarse group in different slots. Orders are private and independent. -/
@[expose] public section
namespace RendezvousLong
open Finset Rendezvous RendezvousSparse
noncomputable section

abbrev CellMap (T L N : ℕ) := Fin T → (Fin L ↪ Fin N)

def doubleEdge {T L N : ℕ} (A B : CellMap T L N) (X : Orders T L × Orders T L)
    (p : Moment T L) : Edge N :=
  (A p.1 (X.1 p.1 p.2), B p.1 (X.2 p.1 p.2))

theorem doubleEdges_bounded {T L N : ℕ} (A B : CellMap T L N) (X : Orders T L × Orders T L)
    (I : Finset (Moment T L)) : bounded (I.image (doubleEdge A B X)) T := by
  classical
  let E := doubleEdge A B X
  let choose (z : I.image E) : Moment T L := (mem_image.mp z.property).choose
  have chooseProps (z : I.image E) : choose z ∈ I ∧ E (choose z)=z.val :=
    (mem_image.mp z.property).choose_spec
  constructor
  · intro r
    let get (z : {z // z ∈ (I.image E).filter (fun e => e.1=r)}) : I.image E :=
      ⟨z.val,(mem_filter.mp z.property).1⟩
    have hj : Function.Injective (fun z => (choose (get z)).1) := by
      intro z y eq
      change (choose (get z)).1=(choose (get y)).1 at eq
      have zrow := (mem_filter.mp z.property).2
      have yrow := (mem_filter.mp y.property).2
      have equal : (E (choose (get z))).1 = (E (choose (get y))).1 := by
        rw [(chooseProps (get z)).2,(chooseProps (get y)).2,zrow,yrow]
      have s : (choose (get z)).2 = (choose (get y)).2 := by
        change A (choose (get z)).1 (X.1 (choose (get z)).1 (choose (get z)).2) =
          A (choose (get y)).1 (X.1 (choose (get y)).1 (choose (get y)).2) at equal
        rw [eq] at equal
        exact (X.1 _).injective ((A _).injective equal)
      exact Subtype.ext (by rw [← (chooseProps (get z)).2,← (chooseProps (get y)).2,Prod.ext eq s])
    have card := Fintype.card_le_of_injective _ hj
    change Fintype.card ↥((I.image E).filter fun e => e.1=r) ≤ Fintype.card (Fin T) at card
    simpa only [Fintype.card_coe,Fintype.card_fin,E] using card
  · intro c
    let get (z : {z // z ∈ (I.image E).filter (fun e => e.2=c)}) : I.image E :=
      ⟨z.val,(mem_filter.mp z.property).1⟩
    have hj : Function.Injective (fun z => (choose (get z)).1) := by
      intro z y eq
      change (choose (get z)).1=(choose (get y)).1 at eq
      have zcol := (mem_filter.mp z.property).2
      have ycol := (mem_filter.mp y.property).2
      have equal : (E (choose (get z))).2 = (E (choose (get y))).2 := by
        rw [(chooseProps (get z)).2,(chooseProps (get y)).2,zcol,ycol]
      have s : (choose (get z)).2 = (choose (get y)).2 := by
        change B (choose (get z)).1 (X.2 (choose (get z)).1 (choose (get z)).2) =
          B (choose (get y)).1 (X.2 (choose (get y)).1 (choose (get y)).2) at equal
        rw [eq] at equal
        exact (X.2 _).injective ((B _).injective equal)
      exact Subtype.ext (by rw [← (chooseProps (get z)).2,← (chooseProps (get y)).2,Prod.ext eq s])
    have card := Fintype.card_le_of_injective _ hj
    change Fintype.card ↥((I.image E).filter fun e => e.2=c) ≤ Fintype.card (Fin T) at card
    simpa only [Fintype.card_coe,Fintype.card_fin,E] using card

private theorem prob_average {α β : Type*} [Fintype α] [Fintype β] (p : α → β → Prop) :
    prob (fun z : α × β => p z.1 z.2) =
      (∑ b, prob (fun a => p a b))/(Fintype.card β:ℝ) := by
  classical
  simp only [RendezvousStars.prob_as_sum,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul, mul_inv_rev]
  simp only [mul_assoc,mul_comm ((Fintype.card β:ℝ)⁻¹) ((Fintype.card α:ℝ)⁻¹)]

set_option maxHeartbeats 1500000 in
private theorem single_overlap {T L N : ℕ} (hL : 0<L) (A : CellMap T L N)
    (p q : Moment T L) (sep : p.1≠q.1) :
    prob (fun X : Orders T L => A p.1 (X p.1 p.2) = A q.1 (X q.1 q.2)) ≤ 1/(L:ℝ) := by
  classical
  by_cases small : L=1
  · subst L
    norm_num
    rw [RendezvousStars.prob_as_sum]
    have h : (0:ℝ)<Fintype.card (Orders T 1) := by positivity
    rw [div_le_iff₀ h,one_mul]
    have le := sum_le_sum (s:=(univ : Finset (Orders T 1))) (fun X _ =>
      show (if A p.1 (X p.1 p.2) = A q.1 (X q.1 q.2) then (1:ℝ) else 0) ≤ 1 by split <;> norm_num)
    simpa using le
  let E := Equiv.piSplitAt q.1 (fun _ : Fin T => Equiv.Perm (Fin L))
  let Q (z : Equiv.Perm (Fin L) × ({s : Fin T // s≠q.1} → Equiv.Perm (Fin L))) :=
    A p.1 (z.2 ⟨p.1,sep⟩ p.2) = A q.1 (z.1 q.2)
  have eq : prob (fun X : Orders T L => A p.1 (X p.1 p.2) = A q.1 (X q.1 q.2))=prob Q :=
    prob_congr E (q:=Q) (fun _ => Iff.rfl)
  rw [eq]
  let α := {s : Fin T // s≠q.1} → Equiv.Perm (Fin L)
  have er : prob Q = (∑ b : α, prob (fun a => Q (a,b)))/(Fintype.card α:ℝ) :=
    prob_average (fun a b => Q (a,b))
  rw [er]
  have hh (u : Fin N) : prob (fun σ : Equiv.Perm (Fin L) => u=A q.1 (σ q.2)) ≤ 1/(L:ℝ) := by
    by_cases has : ∃ v, u=A q.1 v
    · obtain ⟨v,hv⟩ := has
      rw [hv]
      have re := prob_congr (Equiv.refl (Equiv.Perm (Fin L)))
        (p:=fun σ => A q.1 v=A q.1 (σ q.2)) (q:=fun σ => v=σ q.2)
        (fun σ => by
          change A q.1 v=A q.1 (σ q.2) ↔ v=σ q.2
          exact ⟨fun h => (A q.1).injective h,fun h => congrArg (fun t => A q.1 t) h⟩)
      rw [re]
      obtain ⟨l,rfl⟩ : ∃ l,L=l+2 := ⟨L-2,by omega⟩
      exact (chance_hit l v q.2).le
    · have no (σ : Equiv.Perm (Fin L)) : u≠A q.1 (σ q.2) := fun h => has ⟨_,h⟩
      rw [RendezvousStars.prob_as_sum]
      simp only [no,ite_false,sum_const_zero,zero_div]
      positivity
  have sup : (∑ b : α, prob (fun a => Q (a,b))) ≤ (Fintype.card α:ℝ)*(1/(L:ℝ)) := by
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s:=(univ : Finset α)) (fun b _ => hh (A p.1 (b ⟨p.1,sep⟩ p.2))))
  have hp : (0:ℝ)<Fintype.card α := by positivity
  apply (div_le_iff₀ hp).mpr
  simpa only [mul_comm] using sup

theorem double_collision_probability_le {T L N : ℕ} (hL : 0<L) (A B : CellMap T L N)
    (p q : Moment T L) (sep : p.1≠q.1) :
    prob (fun X : Orders T L × Orders T L => doubleEdge A B X p = doubleEdge A B X q) ≤
      (1/(L:ℝ))^2 := by
  have e := prob_congr (Equiv.refl (Orders T L × Orders T L))
    (p:=fun X => doubleEdge A B X p = doubleEdge A B X q)
    (q:=fun X => A p.1 (X.1 p.1 p.2)=A q.1 (X.1 q.1 q.2) ∧
      B p.1 (X.2 p.1 p.2)=B q.1 (X.2 q.1 q.2))
    (fun _ => ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩)
  rw [e,prob_prod (fun X : Orders T L => A p.1 (X p.1 p.2)=A q.1 (X q.1 q.2))
      (fun X : Orders T L => B p.1 (X p.1 p.2)=B q.1 (X q.1 q.2)),sq]
  exact mul_le_mul (single_overlap hL A p q sep) (single_overlap hL B p q sep)
    (by unfold prob; positivity) (by positivity)

def collisionCount {T L N : ℕ} (A B : CellMap T L N) (I : Finset (Moment T L))
    (X : Orders T L × Orders T L) : ℕ :=
  ((I ×ˢ I).filter fun z => z.1.1≠z.2.1 ∧ doubleEdge A B X z.1=doubleEdge A B X z.2).card

theorem image_shortfall_le_collisions {T L N : ℕ} (A B : CellMap T L N) (I : Finset (Moment T L))
    (X : Orders T L × Orders T L) :
    I.card ≤ (I.image (doubleEdge A B X)).card+collisionCount A B I X := by
  classical
  let E := doubleEdge A B X
  let collide (z : Moment T L × Moment T L) := z.1.1≠z.2.1 ∧ E z.1=E z.2
  change I.card ≤ (I.image E).card+((I ×ˢ I).filter collide).card
  induction I using Finset.induction_on with
  | empty => simp
  | @insert x I hi ih =>
    rw [card_insert_of_notMem hi,image_insert]
    have incl : (I ×ˢ I).filter collide ⊆ ((insert x I) ×ˢ (insert x I)).filter collide :=
      filter_subset_filter _ (product_subset_product (subset_insert _ _) (subset_insert _ _))
    have mono := card_le_card incl
    by_cases hx : E x ∈ I.image E
    · obtain ⟨y,hy,hxy⟩ := mem_image.mp hx
      have sep : x.1≠y.1 := by
        intro eq
        have i : x.2=y.2 := by
          have hh := congrArg Prod.fst hxy
          change A y.1 (X.1 y.1 y.2) = A x.1 (X.1 x.1 x.2) at hh
          rw [eq] at hh
          exact ((X.1 _).injective ((A _).injective hh)).symm
        exact hi (Prod.ext eq i ▸ hy)
      have new : (x,y) ∈ ((insert x I) ×ˢ (insert x I)).filter collide :=
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_self _ _,mem_insert_of_mem hy⟩,sep,hxy.symm⟩
      have no : (x,y) ∉ (I ×ˢ I).filter collide :=
        fun hit => hi (mem_product.mp (mem_filter.mp hit).1).1
      have plus := card_le_card (insert_subset new incl)
      rw [card_insert_of_notMem no] at plus
      rw [insert_eq_of_mem hx]
      omega
    · rw [card_insert_of_notMem hx]
      omega

theorem mean_collisions_le {T L N : ℕ} (hL : 0<L) (A B : CellMap T L N)
    (I : Finset (Moment T L)) :
    ((∑ X, (collisionCount A B I X:ℝ))/(Fintype.card (Orders T L × Orders T L):ℝ)) ≤ (T:ℝ)^2 := by
  classical
  let Ω := Orders T L × Orders T L
  let E (z : Moment T L × Moment T L) (X : Ω) :=
    z.1.1≠z.2.1 ∧ doubleEdge A B X z.1=doubleEdge A B X z.2
  have eq : ((∑ X, (collisionCount A B I X:ℝ))/(Fintype.card Ω:ℝ)) =
      ∑ z ∈ I ×ˢ I, prob (E z) := by
    simp only [collisionCount,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    change (∑ X : Ω, ∑ z ∈ I ×ˢ I, if E z X then 1 else 0)/(Fintype.card Ω:ℝ) = _
    rw [sum_comm]
    simp only [RendezvousStars.prob_as_sum,div_eq_mul_inv,sum_mul]
  rw [eq]
  have each (z : Moment T L × Moment T L) : prob (E z) ≤ (1/(L:ℝ))^2 := by
    by_cases hz : z.1.1≠z.2.1
    · have er := prob_congr (Equiv.refl Ω) (p:=E z)
        (q:=fun X => doubleEdge A B X z.1=doubleEdge A B X z.2)
        (fun _ => by simp [E,hz])
      rw [er]
      exact double_collision_probability_le hL A B z.1 z.2 hz
    · simp [E,hz,RendezvousStars.prob_as_sum]
  apply le_trans (sum_le_sum (fun z _ => each z))
  simp only [sum_const,card_product,nsmul_eq_mul,Nat.cast_mul]
  have hc : (I.card:ℝ)≤T*(L:ℝ) := by
    exact_mod_cast (show I.card≤T*L by
      have h := card_le_univ I
      simpa [Fintype.card_prod] using h)
  have hp : (0:ℝ)<L := by exact_mod_cast (by omega : 0<L)
  apply (mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) hc) (by positivity)).trans
  field_simp
  rfl

end
end RendezvousLong

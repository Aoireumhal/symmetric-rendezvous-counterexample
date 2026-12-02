module

public import ReplyOrder

/-! Single-round Bellman bound with an arbitrary interleaving of waits and
tour steps. Midpoints evaluate the affine dependence on elapsed waiting
time exactly, including at the first and last waiting steps. -/
public section
namespace RendezvousReply
open Finset Set
noncomputable section

@[expose] def waitMid {k : ℕ} (δ : ℝ) (i : Fin k) : ℝ := ((i:ℝ)+1/2)*δ

private theorem mid_sum (k : ℕ) (δ : ℝ) :
    ∑ i : Fin k, waitMid δ i=(k:ℝ)^2*δ/2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin k,waitMid δ i)+((k:ℝ)+1/2)*δ=_
    rw [ih,Nat.cast_succ]; ring

private theorem endpoint_sum (s : Parameters) {a δ u z : ℝ} (k : ℕ) (ha : 0<a)
    (hz : z≤a) (hw : (k:ℝ)*δ=1-u) :
    δ*∑ i : Fin k, orderCost s a (waitMid δ i) z=
      s.p*(1-u)*(1-z/a)-s.q*(1-u)^2*Real.exp (-z)/2 := by
  have h : 0≤1-z/a := sub_nonneg.mpr ((div_le_one ha).2 hz)
  unfold orderCost
  simp_rw [max_eq_right h]
  rw [sum_sub_distrib]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←sum_mul,←mul_sum,mid_sum]
  rw [←hw]; ring

/-- Sum of both role-weighted within-round survival areas, before adding
the potential remaining at the end of the round. -/
@[expose] def roundArea (s : Parameters) {k : ℕ} (a u δ : ℝ) (tour : Fin k → ℝ) : ℝ :=
  let v := min a u
  s.p*(v-v^2/(2*a))+s.q*(1-u*Real.exp (-u))+
    δ*∑ i : Fin k, orderCost s a (waitMid δ i) (tour i)

@[expose] def potentialAfter (s : Parameters) (a u : ℝ) : ℝ :=
  s.c*s.p*(max 0 (a-u))^2/a+s.c*s.q*a*u*Real.exp (-u)

/-- Every ordering of equal time steps satisfies the Bellman bound with
the original Anderson–Weber parameters. No independence of successive
choices within the responding player's round is imposed. -/
theorem arbitrary_order_bellman (s : Parameters) {k : ℕ} {a u δ : ℝ} (ha : a∈Ioc (0:ℝ) 1)
    (hu : u∈Icc (0:ℝ) 1) (hδ : 0≤δ) (hw : (k:ℝ)*δ=1-u)
    (tour : Fin k → ℝ) (ht : Monotone tour) (hr : ∀ i,tour i∈Icc 0 u) :
    s.c*a≤roundArea s a u δ tour+potentialAfter s a u := by
  have mono : Monotone (waitMid (k:=k) δ) := by
    intro i j hij; apply mul_le_mul_of_nonneg_right _ hδ
    exact add_le_add_left (by exact_mod_cast hij : (i:ℝ)≤(j:ℝ)) _
  have hw₀ (i : Fin k) : 0≤waitMid δ i := by unfold waitMid; positivity
  have order := wait_order_bound s ha.1 hu.1 _ tour mono ht hw₀ hr
  let S (z : ℝ) := ∑ i : Fin k,orderCost s a (waitMid δ i) z
  have branch (early : Bool) (h : S (if early then 0 else min a u)≤
      ∑ i : Fin k,orderCost s a (waitMid δ i) (tour i)) :
      s.c*a≤roundArea s a u δ tour+potentialAfter s a u := by
    apply (block_bound s ha hu early).trans
    have hz : (if early then (0:ℝ) else min a u)≤a := by cases early <;> simp [ha.1.le]
    have hh := mul_le_mul_of_nonneg_left h hδ
    dsimp [S] at hh
    rw [endpoint_sum s k ha.1 hz hw] at hh
    dsimp [block,roundArea,potentialAfter]
    linarith only [hh]
  change min (S 0) (S (min a u))≤_ at order
  rcases le_total (S 0) (S (min a u)) with h|h
  · exact branch true (by exact (min_eq_left h) ▸ order)
  · exact branch false (by exact (min_eq_right h) ▸ order)

/-- Interpolation on one waiting interval: the tour survival is affine
in its waiting clock. Its integral is exactly its midpoint value times δ. -/
theorem wait_area_identity (u w δ : ℝ) :
    δ*((1-w)+(1-(w+δ)))/2*Real.exp (-u)=
      (1-(1-(w+δ))*Real.exp (-u))-(1-(1-w)*Real.exp (-u))-
        δ*(w+δ/2)*Real.exp (-u) := by ring

end
end RendezvousReply

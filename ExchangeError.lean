module

public import Coupling

/-! Explicit, degree-sensitive Poisson error on any finite forbidden board. -/
public section
namespace RendezvousExchange
open Finset RendezvousSparse RendezvousCoupling

@[expose] def cell {M : ℕ} (S : Finset (Edge M)) (r c : Fin M) : ℝ :=
  if (r,c)∈S then 1 else 0

private theorem cell_nonneg {M} (S : Finset (Edge M)) (a b : Fin M) : 0 ≤ cell S a b := by
  simp [cell]; split <;> norm_num

private theorem hits_columns {M : ℕ} (S : Finset (Edge M)) (π : Equiv.Perm (Fin M)) :
    (hits S π:ℝ) = ∑ j, cell S (π j) j := by
  classical
  simp only [cell,sum_boole]
  norm_cast
  apply card_bij (fun e _ ↦ e.2)
  · intro e he; obtain ⟨hS,heq⟩ := mem_filter.1 he
    simpa [← heq] using hS
  · intro a ha b hb he
    exact Prod.ext ((mem_filter.1 ha).2.trans ((congrArg π he).trans (mem_filter.1 hb).2.symm)) he
  · intro c hc
    exact ⟨(π c,c),mem_filter.2 ⟨(mem_filter.1 hc).2,rfl⟩,rfl⟩

/-- The forced edge contributes one; only the other three corners remain in
the signed difference. This identity also holds when the forced edge was present. -/
theorem three_corners {M : ℕ} (S : Finset (Edge M)) (i j : Fin M) (hij : (i,j)∈S)
    (π : Equiv.Perm (Fin M)) :
    (hits S π:ℝ) - ((hits S (force i j π)-1:ℕ):ℝ) =
      cell S (π j) j + cell S i (π.symm i) - cell S (π j) (π.symm i) := by
  let u := π.symm i
  let σ := force i j π
  have hσj : σ j=i := force_at i j π
  have hσu : σ u=π j := by simp [σ,u,force]
  have hπu : π u=i := π.apply_symm_apply _
  have hbase : cell S i j=1 := by simp [cell,hij]
  have hpos : 1≤hits S σ := card_pos.mpr ⟨(i,j),mem_filter.2 ⟨hij,hσj.symm⟩⟩
  change (hits S π:ℝ)-((hits S σ-1:ℕ):ℝ) = _
  rw [Nat.cast_sub hpos, Nat.cast_one, hits_columns, hits_columns]
  have hlocal (c : Fin M) : cell S (π c) c - cell S (σ c) c =
      (if j=c then cell S (π j) j-1 else 0) +
      (if u=c then cell S i u-cell S (π j) u else 0) := by
    by_cases hj : j=c
    · subst c; by_cases hu : u=j
      · have hi : π j=i := hu ▸ hπu
        simp [hu,hσj,hi,hbase]
      · simp [hu,hσj,hbase]
    · by_cases hu : u=c
      · subst c; simp [hj,hσu,hπu]
      · have hc : σ c=π c := by
          change π (Equiv.swap j u c) = π c
          rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hj) (Ne.symm hu)]
        simp [hj,hu,hc]
  have hh := sum_congr (s₁ := (univ:Finset (Fin M))) rfl (fun c _ ↦ hlocal c)
  simp only [sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,ite_true] at hh
  change _ = cell S (π j) j + cell S i u - cell S (π j) u
  linarith only [hh]

private theorem event_count {M} (U : Finset (Edge M)) :
    (∑ π : Equiv.Perm (Fin M), if agrees U π then (1:ℝ) else 0) ≤ (M-U.card).factorial := by
  classical
  by_cases h : ∃ π, agrees U π
  · obtain ⟨π,hπ⟩ := h
    exact_mod_cast (completion_count U π hπ).le
  · have hn : ∀ π, ¬agrees U π := fun π hp ↦ h ⟨π,hp⟩
    simp [hn]

private theorem one_count {M} (r c : Fin M) :
    (∑ π : Equiv.Perm (Fin M), if π c=r then (1:ℝ) else 0) ≤ (M-1).factorial := by
  have h := event_count ({(r,c)}:Finset (Edge M))
  simpa [agrees,eq_comm] using h

private theorem two_count {M} (a b : Edge M) (h : a≠b) :
    (∑ π : Equiv.Perm (Fin M), if π a.2=a.1 ∧ π b.2=b.1 then (1:ℝ) else 0) ≤ (M-2).factorial := by
  have hh := event_count ({a,b}:Finset (Edge M))
  have he (π : Equiv.Perm (Fin M)) : agrees {a,b} π ↔ π a.2=a.1 ∧ π b.2=b.1 := by
    constructor
    · intro ha; exact ⟨(ha _ (mem_insert_self ..)).symm,(ha _ (by simp)).symm⟩
    · rintro ⟨ha,hb⟩ e he; simp only [mem_insert,mem_singleton] at he
      rcases he with rfl|rfl
      · exact ha.symm
      · exact hb.symm
  simp_rw [he] at hh; simpa [h] using hh

private theorem cell_lookup {M} (S : Finset (Edge M)) (r c : Fin M) :
    cell S r c = ∑ e ∈ S, if (r,c)=e then (1:ℝ) else 0 := by simp [cell]

private theorem old_column {M D} (S : Finset (Edge M)) (h : bounded S D) (j : Fin M) :
    (∑ π : Equiv.Perm (Fin M), cell S (π j) j) ≤ D*((M-1).factorial:ℝ) := by
  simp_rw [cell_lookup]; rw [sum_comm]
  calc _ ≤ ∑ e ∈ S, if e.2=j then ((M-1).factorial:ℝ) else 0 := by
            apply sum_le_sum; intro e _
            by_cases he : e.2=j
            · simpa [Prod.ext_iff,he] using one_count e.1 j
            · simp [Prod.ext_iff,he,Ne.symm he]
       _ = (S.filter (fun e ↦ e.2=j)).card * ((M-1).factorial:ℝ) := by rw [← sum_filter]; simp
       _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h.2 j) (Nat.cast_nonneg _)

private theorem old_row {M D} (S : Finset (Edge M)) (h : bounded S D) (i : Fin M) :
    (∑ π : Equiv.Perm (Fin M), cell S i (π.symm i)) ≤ D*((M-1).factorial:ℝ) := by
  simp_rw [cell_lookup]; rw [sum_comm]
  calc _ ≤ ∑ e ∈ S, if e.1=i then ((M-1).factorial:ℝ) else 0 := by
            apply sum_le_sum; intro e _
            by_cases he : e.1=i
            · simpa [Prod.ext_iff,he,Equiv.symm_apply_eq,Equiv.eq_symm_apply,eq_comm] using one_count i e.2
            · simp [Prod.ext_iff,he,Ne.symm he]
       _ = (S.filter (fun e ↦ e.1=i)).card * ((M-1).factorial:ℝ) := by rw [← sum_filter]; simp
       _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h.1 i) (Nat.cast_nonneg _)

private theorem other_corner {M} (S : Finset (Edge M)) (i j : Fin M) (hij : (i,j)∈S) :
    (∑ π : Equiv.Perm (Fin M), cell S (π j) (π.symm i)) ≤
      ((M-1).factorial:ℝ)+S.card*((M-2).factorial:ℝ) := by
  have test (π : Equiv.Perm (Fin M)) (e : Edge M) :
      (π j,π.symm i)=e ↔ π j=e.1 ∧ π e.2=i := by
    rw [Prod.ext_iff,Equiv.symm_apply_eq]; exact and_congr_right (fun _ ↦ eq_comm)
  simp_rw [cell_lookup,test]; rw [sum_comm]
  calc _ ≤ ∑ e ∈ S, (((if e=(i,j) then (M-1).factorial else 0:ℕ):ℝ) + (M-2).factorial) := by
            apply sum_le_sum; intro e _
            by_cases he : e=(i,j)
            · subst e
              have h₁ := one_count i j
              simp only [and_self,ite_true]
              exact h₁.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
            · have hne : (e.1,j) ≠ (i,e.2) := by
                intro hz; apply he
                obtain ⟨hx,hy⟩ := Prod.mk.inj hz
                exact Prod.ext hx hy.symm
              have hh := two_count (e.1,j) (i,e.2) hne
              simpa [he] using hh
       _ = _ := by simp [sum_add_distrib,hij]

/-- Sum of the absolute one-exchange discrepancies for a specified forced edge. -/
theorem edge_discrepancy {M D} (S : Finset (Edge M)) (h : bounded S D) (i j : Fin M)
    (hij : (i,j)∈S) :
    (∑ π : Equiv.Perm (Fin M), |(hits S π:ℝ)-((hits S (force i j π)-1:ℕ):ℝ)|) ≤
      (1+2*(D:ℝ))*((M-1).factorial:ℝ)+S.card*((M-2).factorial:ℝ) := by
  calc _ ≤ ∑ π : Equiv.Perm (Fin M),
      (cell S (π j) j+cell S i (π.symm i)+cell S (π j) (π.symm i)) := by
        apply sum_le_sum; intro π _
        rw [three_corners S i j hij π, abs_le]
        constructor <;> linarith [cell_nonneg S (π j) j,cell_nonneg S i (π.symm i),
          cell_nonneg S (π j) (π.symm i)]
       _ ≤ _ := by
        simp only [sum_add_distrib]
        linarith only [old_column S h j,old_row S h i,other_corner S i j hij]

/-- The Poisson zero-hit estimate has an explicit finite error, uniformly
for every board with at most D forbidden positions in each row and column. -/
theorem sparse_poisson {M D : ℕ} (hM : 2≤M) (S : Finset (Edge M)) (h : bounded S D) :
    |(∑ π : Equiv.Perm (Fin M), if hits S π=0 then (1:ℝ) else 0)/(M.factorial:ℝ)-
      Real.exp (-(S.card:ℝ)/M)| ≤ (1+2*(D:ℝ))/M+(S.card:ℝ)/((M:ℝ)*(M-1:ℕ)) := by
  classical
  rcases eq_empty_or_nonempty S with rfl | hS
  · have hf : (M.factorial:ℝ)≠0 := by positivity
    simp [hits,Fintype.card_perm,hf]; positivity
  have hp : 0<(S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hS)
  have hsum : (∑ e : S, ∑ π : Equiv.Perm (Fin M),
      |(hits S π:ℝ)-((hits S (force e.val.1 e.val.2 π)-1:ℕ):ℝ)|) ≤
      S.card * ((1+2*(D:ℝ))*((M-1).factorial:ℝ)+S.card*((M-2).factorial:ℝ)) := by
    calc _ ≤ ∑ _e : S, ((1+2*(D:ℝ))*((M-1).factorial:ℝ)+S.card*((M-2).factorial:ℝ)) :=
            sum_le_sum fun e _ ↦ edge_discrepancy S h e.val.1 e.val.2 e.property
         _ = _ := by simp; ring
  have total := board_zero_from_exchange (by omega : 0<M) S (card_pos.mpr hS)
  apply total.trans
  apply (div_le_div_of_nonneg_right hsum (by positivity)).trans
  obtain ⟨k,hk⟩ : ∃ k, M=k+2 := ⟨M-2,by omega⟩
  subst M
  rw [show k+2-1=k+1 by omega, show k+2-2=k by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hf : (k.factorial:ℝ)≠0 := by positivity
  have h₁ : (k:ℝ)+1≠0 := by positivity
  have h₂ : (k:ℝ)+2≠0 := by positivity
  field_simp; ring_nf; exact le_rfl

end RendezvousExchange

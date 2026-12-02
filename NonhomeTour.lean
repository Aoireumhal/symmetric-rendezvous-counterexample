module

public import Coupling
public import Stars

/-! Conditioning a uniform tour to omit any prescribed home. Forcing the
home into the unused last slot can create a meeting only at the old
position of that home. Its old and new partners give two constraints. -/
public section
namespace RendezvousReply
open Finset RendezvousSparse RendezvousCoupling RendezvousStars
noncomputable section

private theorem two_targets {N : ℕ} {j c : Fin N} (hn : c≠j) (b x : Fin N) :
    (∑ π : Equiv.Perm (Fin N), if π c=b ∧ π j=x then (1:ℝ) else 0)≤(N-2).factorial := by
  classical
  let S : Finset (Edge N) := {(b,c),(x,j)}
  have hne : (b,c)≠(x,j) := fun h ↦ hn (congrArg Prod.snd h)
  have hc : S.card=2 := by simp [S,hne]
  have eqv (π : Equiv.Perm (Fin N)) : agrees S π ↔ π c=b ∧ π j=x := by
    constructor
    · intro h; exact ⟨(h (b,c) (by simp [S])).symm,(h (x,j) (by simp [S])).symm⟩
    · rintro ⟨h₁,h₂⟩ e he; simp only [S,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl
      · exact h₁.symm
      · exact h₂.symm
  by_cases he : ∃ π,agrees S π
  · obtain ⟨π,hπ⟩ := he
    have hh := completion_count S π hπ
    rw [hc] at hh
    simp_rw [←eqv]; exact_mod_cast hh.le
  · have hn (π : Equiv.Perm (Fin N)) : ¬ (π c=b ∧ π j=x) := fun h ↦ he ⟨π,(eqv π).2 h⟩
    simp [hn]

/-- For any home b, a uniform tour that omits b has avoidance probability
at least that of a full uniform tour minus |C|/((N)(N-1)).
The conditional permutation here is the exact physical nonhome tour. -/
theorem conditional_tour_lower {n : ℕ} (j b : Fin (n+2)) (C : Finset (Fin (n+2)))
    (skip : j∉C) (x : Fin (n+2) → Fin (n+2)) :
    Rendezvous.prob (fun π : Equiv.Perm (Fin (n+2)) ↦ ∀ c∈C,x c≠π c)-
      (C.card:ℝ)/((n+2:ℕ)*(n+1:ℕ):ℝ) ≤
    Rendezvous.prob (fun σ : {σ : Equiv.Perm (Fin (n+2)) // σ j=b} ↦ ∀ c∈C,x c≠σ.val c) := by
  classical
  let N:=n+2
  let ok (π : Equiv.Perm (Fin N)) := ∀ c∈C,x c≠π c
  let Z (π : Equiv.Perm (Fin N)) : ℝ := if ok π then 1 else 0
  let bad (π : Equiv.Perm (Fin N)) (c : Fin N) : ℝ := if π c=b ∧ π j=x c then 1 else 0
  have hb (π : Equiv.Perm (Fin N)) (c : Fin N) : 0≤bad π c := by dsimp [bad]; split <;> norm_num
  have hz (π : Equiv.Perm (Fin N)) : Z π≤Z (force b j π)+∑ c∈C,bad π c := by
    have hsum : 0≤∑ c∈C,bad π c := sum_nonneg (fun i _ ↦ hb π i)
    by_cases ho : ok π <;> by_cases hf : ok (force b j π)
    · simpa [Z,ho,hf] using hsum
    · obtain ⟨c,hc,eq⟩ : ∃ c∈C,x c=force b j π c := by simpa [ok] using hf
      have hn : c≠j := fun h ↦ skip (h ▸ hc)
      have hpre : c=π.symm b := by
        by_contra h
        have hh : force b j π c=π c := by
          change π (Equiv.swap j (π.symm b) c)=_
          rw [Equiv.swap_apply_of_ne_of_ne hn h]
        exact ho c hc (eq.trans hh)
      have h₁ : π c=b := hpre ▸ π.apply_symm_apply _
      have h₂ : π j=x c := by
        have hh : force b j π c=π j := by simp [hpre,force]
        exact hh.symm.trans eq.symm
      have hit := single_le_sum (f:=bad π) (fun c _ ↦ hb π c) hc
      simpa [Z,ho,hf,bad,h₁,h₂] using hit
    · simp [Z,ho,hf]; linarith only [hsum]
    · simpa [Z,ho,hf] using hsum
  have sums := sum_le_sum (s:=univ) (fun π _ ↦ hz π)
  rw [sum_add_distrib,sum_comm (s:=univ) (t:=C),forced_average] at sums
  have htwo : (∑ c∈C, ∑ π,bad π c)≤(C.card:ℝ)*n.factorial := by
    calc _ ≤ ∑ _c∈C,(n.factorial:ℝ) := by
              apply sum_le_sum; intro c hc
              exact (two_targets (j:=j) (c:=c) (fun hh ↦ skip (hh ▸ hc)) b (x c))
         _ = _ := by simp
  have hcount := Fintype.card_congr (forceEquiv b j)
  simp only [Fintype.card_perm,Fintype.card_fin,Fintype.card_prod] at hcount
  have splitF : ((n+2).factorial:ℝ)=(n+2:ℕ)*((n+1).factorial:ℝ) := by
    rw [Nat.factorial_succ]; norm_cast
  have splitG : ((n+1).factorial:ℝ)=(n+1:ℕ)*(n.factorial:ℝ) := by
    rw [Nat.factorial_succ]; norm_cast
  have slots : 0<(n+2:ℝ) := by positivity
  have hc' : Fintype.card {σ : Equiv.Perm (Fin (n+2)) // σ j=b}=(n+1).factorial := by
    rw [Nat.factorial_succ] at hcount
    exact (Nat.mul_left_cancel (by omega : 0<n+2) hcount).symm
  rw [prob_as_sum,prob_as_sum,hc',Fintype.card_perm,Fintype.card_fin]
  change (∑ π,Z π)/((n+2).factorial:ℝ)-_≤(∑ σ : {σ : Equiv.Perm (Fin (n+2)) // σ j=b}, Z σ.val)/((n+1).factorial:ℝ)
  have final := sums.trans (add_le_add_right htwo _)
  dsimp only [N] at final
  rw [splitF,splitG]
  push_cast at final ⊢
  field_simp
  nlinarith only [final]

end
end RendezvousReply

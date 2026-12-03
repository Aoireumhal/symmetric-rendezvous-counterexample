module

public import LongRenewal

@[expose] public section
namespace RendezvousLong
open Finset

noncomputable section

def doubleNow {T : ℕ} (a b : Word T) (j : ℕ) : Prop :=
  ∃ s : Fin T, s.val=j ∧ a s≠none ∧ b s≠none

instance {T : ℕ} (a b : Word T) (j : ℕ) : Decidable (doubleNow a b j) := Classical.propDecidable _

def completedDoubles {T : ℕ} (a b : Word T) (j : ℕ) : ℕ :=
  (univ.filter (fun s : Fin T => s.val<j ∧ a s≠none ∧ b s≠none)).card

theorem doubles_card {T L k : ℕ} (hk : k≤L) (a b : Word T) (j : ℕ) :
    (doubles L a b j k).card =
      completedDoubles a b j*L+(if doubleNow a b j then k else 0) := by
  classical
  let P (s : Fin T) := s.val<j ∧ a s≠none ∧ b s≠none
  let Q (s : Fin T) := s.val=j ∧ a s≠none ∧ b s≠none
  have shape : doubles L a b j k =
      univ.filter (fun z : Moment T L => P z.1 ∨ Q z.1 ∧ z.2.val<k) := by
    ext ⟨s,i⟩
    simp only [doubles,prefixCells,mem_filter,mem_univ,true_and,P,Q]
    tauto
  rw [shape,card_filter,Fintype.sum_prod_type]
  have per (s : Fin T) : (∑ i : Fin L, if P s ∨ Q s ∧ i.val<k then (1:ℕ) else 0) =
      (if P s then L else 0)+(if Q s then k else 0) := by
    by_cases p : P s
    · have q : ¬Q s := fun e => (Nat.ne_of_lt p.1) e.1
      simp [p,q]
    · by_cases q : Q s
      · simp only [p,q,false_or,true_and,ite_false,ite_true,zero_add]
        rw [← card_filter,Fin.card_filter_val_lt,min_eq_right hk]
      · simp [p,q]
  simp_rw [per]
  rw [sum_add_distrib]
  have cP : (∑ s : Fin T, if P s then L else 0) = completedDoubles a b j*L := by
    rw [← sum_filter]
    simp only [sum_const,nsmul_eq_mul]
    rfl
  have cQ : (∑ s : Fin T, if Q s then k else 0) = if doubleNow a b j then k else 0 := by
    by_cases h : doubleNow a b j
    · obtain ⟨s0,hs0,ha,hb⟩ := h
      have sel (s : Fin T) : Q s ↔ s=s0 :=
        ⟨fun hs => Fin.ext (hs.1.trans hs0.symm),fun e => e.symm ▸ ⟨hs0,ha,hb⟩⟩
      have h : doubleNow a b j := ⟨s0,hs0,ha,hb⟩
      simp [sel,h]
    · have no (s : Fin T) : ¬ Q s := fun hs => h ⟨s,hs⟩
      simp [no,h]
  rw [cP,cQ]

theorem covered_le {T L k : ℕ} {a b : Word T} {j : ℕ} (hk : k≤L) :
    covered L a b j k ≤ 3*L := by
  have c : (pastGroups a b j).card≤3 := by
    simpa using card_le_univ (pastGroups a b j)
  unfold covered
  split
  · rename_i new
    obtain ⟨_,g,_,_,_,no⟩ := new
    have le : (pastGroups a b j).card+1≤3 := by
      simpa [card_insert_of_notMem no] using card_le_univ (insert g (pastGroups a b j))
    calc
      _ ≤ ((pastGroups a b j).card+1)*L := by rw [Nat.add_mul,one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ le
  · simp
    exact Nat.mul_le_mul_right _ c

def continuousProfile {T : ℕ} (a b : Word T) (j : ℕ) (x : ℝ) : ℝ :=
  ((3-(pastGroups a b j).card-(if fresh a b j then x else 0)) *
   (3-(pastGroups b a j).card-(if fresh b a j then x else 0)) / 9) *
    Real.exp (-(((completedDoubles a b j : ℕ):ℝ) +
      (if doubleNow a b j then x else 0)) / 3)

theorem profile_lattice {T L k : ℕ} (hL : 0<L) (hk : k≤L)
    (a b : Word T) (j : ℕ) :
    profile L a b j k=continuousProfile a b j ((k:ℝ)/L) := by
  have pos : (0:ℝ)<L := by exact_mod_cast hL
  have factor (u v : Word T) :
      (((3*L-covered L u v j k:ℕ):ℝ)/(3*(L:ℝ))) =
      (3-(pastGroups u v j).card-(if fresh u v j then (k:ℝ)/L else 0))/3 := by
    rw [Nat.cast_sub (covered_le hk)]
    unfold covered
    split <;> simp_all only [ite_true,ite_false,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.add_zero] <;>
      field_simp <;> ring
  have exponent : -((↑(doubles L a b j k).card:ℝ)/(3*(L:ℝ))) =
      -(((completedDoubles a b j : ℕ):ℝ) +
        (if doubleNow a b j then (k:ℝ)/L else 0)) / 3 := by
    rw [doubles_card hk]
    split <;> simp_all only [ite_true,ite_false,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.add_zero] <;>
      field_simp <;> ring
  unfold profile continuousProfile
  rw [factor,factor,exponent]
  ring

end
end RendezvousLong

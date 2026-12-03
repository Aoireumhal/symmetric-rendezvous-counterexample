module

public import LongSlot

@[expose] public section
namespace RendezvousLong
open Finset

noncomputable section

/-- A distribution indexed by its listed routes, with repeated routes allowed. -/
def listedWeights {T : ℕ} {I : Type*} [Fintype I] (key : I → Word T) (m : I → ℝ) :
    Word T → ℝ := fun a => ∑ i, if key i = a then m i else 0

theorem sum_listedWeights_mul {T : ℕ} {I : Type*} [Fintype I]
    (key : I → Word T) (m : I → ℝ) (f : Word T → ℝ) :
    ∑ a, listedWeights key m a * f a = ∑ i, m i * f (key i) := by
  classical
  unfold listedWeights
  simp_rw [sum_mul]
  rw [sum_comm]
  congr 1
  funext i
  simp_rw [ite_mul, zero_mul]
  simp

theorem listedWeights_distribution {T : ℕ} {I : Type*} [Fintype I]
    (key : I → Word T) (m : I → ℝ) (hm : ∀ i, 0 ≤ m i) (total : ∑ i, m i = 1) :
    (∀ a, 0 ≤ listedWeights key m a) ∧ ∑ a, listedWeights key m a = 1 := by
  constructor
  · intro a
    unfold listedWeights
    exact sum_nonneg (fun i _ => by split_ifs <;> simp_all)
  · simpa using (sum_listedWeights_mul key m (fun _ => 1)).trans (by simpa using total)

private theorem sum_routePairs {T : ℕ} {I : Type*} [Fintype I]
    (key : I → Word T) (m : I → ℝ) (f : Word T → Word T → ℝ) :
    let w := listedWeights key m
    ∑ a, ∑ b, (w a * w b) * f a b = ∑ i, ∑ k, (m i * m k) * f (key i) (key k) := by
  dsimp only
  simp_rw [mul_assoc, ← mul_sum]
  rw [sum_listedWeights_mul]
  simp_rw [sum_listedWeights_mul]

def slotNumerator {T : ℕ} (a b : Word T) (j : ℕ) (z : ℝ) : ℝ :=
  let u : ℤ := 3-(pastGroups a b j).card
  let v : ℤ := 3-(pastGroups b a j).card
  let D := completedDoubles a b j
  if doubleNow a b j then
    ((6*u*v : ℤ):ℝ)*(z^D-z^(D+1))
  else
    ((2*u*v-(if fresh a b j then v else 0)-(if fresh b a j then u else 0) : ℤ):ℝ)*z^D

def endpointNumerator {T : ℕ} (a b : Word T) (z : ℝ) : ℝ :=
  ((((3-(pastGroups a b T).card)*(3-(pastGroups b a T).card) : ℤ):ℝ) *
    z^completedDoubles a b T)

theorem slotNumerator_eval {T : ℕ} (a b : Word T) (j : ℕ) :
    (∫ x in (0:ℝ)..1, continuousProfile a b j x) / 3 =
      slotNumerator a b j eighteenExp / 54 := by
  rw [continuousProfile_slot_formula]
  unfold slotNumerator
  split_ifs <;> push_cast <;> rfl

theorem listedArea {T : ℕ} {I : Type*} [Fintype I]
    (key : I → Word T) (m : I → ℝ) :
    continuousArea (listedWeights key m) / 3 =
      (∑ s : Fin T, ∑ i, ∑ k, (m i * m k) *
        slotNumerator (key i) (key k) s.val eighteenExp) / 54 := by
  unfold continuousArea
  simp_rw [sum_routePairs, sum_div, mul_div_assoc, slotNumerator_eval]

theorem listedEnd {T : ℕ} {I : Type*} [Fintype I]
    (key : I → Word T) (m : I → ℝ) :
    continuousEnd (listedWeights key m) =
      (∑ i, ∑ k, (m i * m k) * endpointNumerator (key i) (key k) eighteenExp) / 9 := by
  unfold continuousEnd
  simp_rw [sum_routePairs, continuousProfile_endpoint_formula, sum_div, mul_div_assoc]
  unfold endpointNumerator
  push_cast
  simp_rw [mul_div_assoc]

end
end RendezvousLong

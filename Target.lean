module

public import Rendezvous
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The unrestricted open statement. A private schedule is represented by its
consistent family of finite prefix laws, allowing nonatomic infinite strategies. -/
public section
namespace Rendezvous
noncomputable section
open scoped BigOperators ENNReal
open Filter

abbrev Prefix (n k : ℕ) := Fin k → Location n

structure Strategy (n : ℕ) where
  mass : (k : ℕ) → Prefix n k → ℝ
  nonneg : ∀ k x, 0 ≤ mass k x
  total : ∀ k, ∑ x, mass k x = 1
  consistent : ∀ k (x : Prefix n k), ∑ a, mass (k+1) (Fin.snoc x a) = mass k x

/-- T counts visits starting at one, so surviving zero visits has probability one. -/
@[expose] def survival {n} (S : Strategy n) (k : ℕ) : ℝ :=
  ∑ x, ∑ y, S.mass k x * S.mass k y * prob (fun π : Renaming n ↦ ∀ i, x i ≠ π (y i))

@[expose] def expected {n} (S : Strategy n) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (survival S k)

@[expose] def value (n : ℕ) : ℝ≥0∞ := ⨅ S : Strategy n, expected S

/-- One block of n steps, normalized by n in the limit. Both wait with
probability p², exactly one waits with probability 2p(1-p), both tour otherwise. -/
@[expose] def awRatio (p : ℝ) : ℝ :=
  (p^2 + p*(1-p) + (1-p)^2*(1-Real.exp (-1))) /
  (1-p^2-(1-p)^2*Real.exp (-1))

@[expose] def awConstant : ℝ := sInf (awRatio '' Set.Ico 0 1)

/-- The index n denotes n+2 physical locations, thereby discarding only n=0,1. -/
def asymptoticOptimality : Prop :=
  Tendsto (fun n : ℕ ↦ value n / ↑(n+2 : ℕ)) atTop (nhds (ENNReal.ofReal awConstant))

end
end Rendezvous

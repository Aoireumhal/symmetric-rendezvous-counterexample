module
public import ClassicalPair
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
/-! A fixed, symmetric nine-slot, three-group rendezvous protocol. Zero denotes
waiting at the private home. Positive digits denote the three private groups.
An independent random ordering is drawn on each traversal of a group. -/
@[expose] public section
namespace RendezvousCells
open Finset
abbrev Code := Fin 11
abbrev Slot := Fin 9

def routes : Code → List ℕ := ![
  [0,0,0,0,0,0,0,0,0], [0,0,0,0,0,0,1,2,3], [0,0,0,1,2,3,0,0,0],
  [0,0,0,1,2,3,3,2,1], [1,2,0,0,0,3,0,0,2], [1,2,3,0,0,0,0,0,0],
  [1,2,3,0,0,0,1,2,3], [1,2,3,1,2,3,0,0,0], [1,2,3,1,2,3,1,3,2],
  [1,2,3,2,1,3,2,1,3], [1,2,3,2,1,3,3,1,2]]
def weight : Code → ℕ := ![148,451,424,1416,153,380,1373,1399,1441,1385,1430]
def action (a : Code) (j : ℕ) := (routes a)[j]?.getD 0
def mask (a : Code) (j : Slot) := action a j
def isDouble (a b : Code) (j : ℕ) : Bool := action a j != 0 && action b j != 0
def seen (a b : Code) (j g : ℕ) : Bool :=
  (List.range j).any fun h => action a h == g && action b h == 0
def remaining (a b : Code) (j : ℕ) : ℕ :=
  ([1,2,3].filter (fun g => !(seen a b j g))).length
def fresh (a b : Code) (j : ℕ) : Bool :=
  action a j != 0 && action b j == 0 && !(seen a b j (action a j))
def doubles (a b : Code) (j : ℕ) : ℕ := ((List.range j).filter (isDouble a b)).length

theorem weight_total : ∑ a, weight a = 10000 := by decide +kernel
theorem action_valid : ∀ a j, mask a j ≤ 3 := by decide +kernel

/-- Coefficients of the slot area multiplied by 54. A double tour contributes
u*v*(1-z)/9; a new mixed tour reduces the average available home fraction by
one sixth during its third of a unit of time. -/
def areaCoeff (a b : Code) (j d : ℕ) : ℤ :=
  let u : ℤ := remaining a b j
  let v : ℤ := remaining b a j
  let k := doubles a b j
  if isDouble a b j then
    (if d=k then 6*u*v else 0) - (if d=k+1 then 6*u*v else 0)
  else if d≠k then 0
  else if fresh a b j then (2*u-1)*v
  else if fresh b a j then u*(2*v-1)
  else 2*u*v

def endCoeff (a b : Code) (d : ℕ) : ℤ :=
  if d=doubles a b 9 then (remaining a b 9:ℤ)*remaining b a 9 else 0

noncomputable def slotArea (a b : Code) (j : Slot) (z : ℝ) : ℝ :=
  (∑ d : Fin 10, (areaCoeff a b j d:ℝ)*z^d.val)/54

noncomputable def areaPair (a b : Code) (z : ℝ) : ℝ :=
  ∑ j : Slot,slotArea a b j z

noncomputable def endPair (a b : Code) (z : ℝ) : ℝ :=
  (∑ d : Fin 10, (endCoeff a b d:ℝ)*z^d.val)/9

noncomputable def mass (a : Code) : ℝ := weight a/10000
noncomputable def candidateArea (z : ℝ) :=
  ∑ a,∑ b,mass a*mass b*areaPair a b z
noncomputable def candidateEnd (z : ℝ) :=
  ∑ a,∑ b,mass a*mass b*endPair a b z

def totalArea (d : Fin 10) : ℤ :=
  ∑ a,∑ b,(weight a:ℤ)*weight b*(∑ j : Slot,areaCoeff a b j d)
def totalEnd (d : Fin 10) : ℤ :=
  ∑ a,∑ b,(weight a:ℤ)*weight b*endCoeff a b d

def areaTable : Fin 10 → ℤ := ![4694527062,-2166480,-42220350,-440106750,-1264086,
  0,-531593766,0,0,-978130944]
def endTable : Fin 10 → ℤ := ![197136,129744,232560,4748193,210681,0,52626474,0,0,163021824]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem coefficients_checked : ∀ d,totalArea d=areaTable d ∧ totalEnd d=endTable d := by decide +kernel

end RendezvousCells

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Max.Arithmetic.WideNearest

/-! Three orthogonal faces with positive heat and finite completed channels, for
which every common traversal encounters a nonfinite running subtotal. -/

namespace Max.CircuitOrdering

set_option exponentiation.threshold 2200
set_option maxRecDepth 1024

/-- A coefficient in units of 2^1018, converted to the rounding model's units of 2^-1074. -/
def FiniteSubtotal (coefficient : Int) : Prop :=
  WideNearest.roundCode (coefficient.natAbs * 2 ^ 2092) ≠ none

theorem finiteSubtotal_iff (coefficient : Int) :
    FiniteSubtotal coefficient ↔ coefficient.natAbs < 64 := by
  rw [FiniteSubtotal, ne_eq, WideNearest.roundCode_eq_none_iff]
  have lower : 63 * 2 ^ 2092 < WideNearest.overflowMidpoint := by decide
  have upper : WideNearest.overflowMidpoint ≤ 64 * 2 ^ 2092 := by decide
  constructor
  · intro finite
    by_contra! over
    exact finite (upper.trans (Nat.mul_le_mul_right _ over))
  · intro small
    exact Nat.not_le_of_gt ((Nat.mul_le_mul_right _ (Nat.le_of_lt_succ small)).trans_lt lower)

/-- The signed current into the common cell and the three power channels. -/
structure Channels where
  inflow : Int
  electrical : Int
  mechanical : Int
  heat : Int

def Channels.add (left right : Channels) : Channels :=
  ⟨left.inflow + right.inflow, left.electrical + right.electrical,
   left.mechanical + right.mechanical, left.heat + right.heat⟩

def Channels.Finite (channels : Channels) : Prop :=
  FiniteSubtotal channels.inflow ∧ FiniteSubtotal channels.electrical ∧
    FiniteSubtotal channels.mechanical ∧ FiniteSubtotal channels.heat

def faceTerms (index : Fin 3) : Channels :=
  if index = 0 then ⟨-36, 63, 36, 27⟩
  else if index = 1 then ⟨16, 4, -4, 8⟩
  else ⟨-36, -36, -63, 27⟩

private def conductance (index : Fin 3) : Int := if index = 1 then 32 else 48

private def electrodePotential (index : Fin 3) : ℚ :=
  if index = 0 then -7 / 4 else if index = 1 then 1 / 4 else 1

private def velocityCross (index : Fin 3) : ℚ :=
  if index = 0 then 1 else if index = 1 then 1 / 4 else -7 / 4

/-- The central potential is zero. For positive x, y, z axes and induction
(1,1,1), the velocity dot normal-cross-induction equals velocityCross
with velocities (0,0,1), (1/4,0,0), (0,-7/4,0). The area and distance
are one. Current and power keep the common physical scale. -/
theorem faceLaw (index : Fin 3) :
    let electric := -electrodePotential index
    let voltage := electric - velocityCross index
    let current := (conductance index : ℚ) * voltage
    let terms := faceTerms index
    0 < conductance index ∧ FiniteSubtotal (conductance index) ∧
      (terms.inflow : ℚ) = -current ∧
      (terms.electrical : ℚ) = current * electric ∧
      (terms.mechanical : ℚ) = current * velocityCross index ∧
      (terms.heat : ℚ) = current * voltage := by
  fin_cases index <;>
    norm_num [finiteSubtotal_iff, conductance, electrodePotential, velocityCross, faceTerms]

theorem isolatedFace (index : Fin 3) :
    (faceTerms index).Finite ∧ 0 < (faceTerms index).heat ∧
      (faceTerms index).electrical - (faceTerms index).mechanical = (faceTerms index).heat := by
  fin_cases index <;> simp only [Channels.Finite, finiteSubtotal_iff] <;> decide

/-- Each branch has a separate electrode, whose supply equals that face's
central inflow. The unit cell volume also preserves the charge-density rate. -/
theorem completedTotals :
    let totals := ((faceTerms 0).add (faceTerms 1)).add (faceTerms 2)
    totals = ⟨-56, 31, -31, 62⟩ ∧ totals.Finite ∧
      totals.electrical - totals.mechanical - totals.heat = 0 := by
  simp only [Channels.Finite, finiteSubtotal_iff]
  exact ⟨rfl, by decide⟩

/-- Each pair has a different overflowing channel at its second prefix. -/
theorem pairRefuses {first second : Fin 3} (different : first ≠ second) :
    ¬ ((faceTerms first).add (faceTerms second)).Finite := by
  fin_cases first <;> fin_cases second
  all_goals
    first
    | exact False.elim (different rfl)
    | simp only [Channels.Finite, finiteSubtotal_iff]
      decide

theorem noCommonTraversal (order : Equiv.Perm (Fin 3)) :
    ¬ ((faceTerms (order 0)).add (faceTerms (order 1))).Finite :=
  pairRefuses (fun equal => (by decide : (0 : Fin 3) ≠ 1) (order.injective equal))

end Max.CircuitOrdering

import Navier.Arithmetic.ResidueSign.Replay
import Navier.Arithmetic.ResidueSign.ScaleTransport

namespace Navier.Arithmetic.ResidueSign.Regressions

set_option autoImplicit false

private def wraparound : Schedule 4 where
  moduli := ![3, 5, 7, 11]
  inverses := ![1, 1, 2, 2]
  nonempty := by decide
  admitted := by decide
  inverse_spec := by decide +kernel

theorem near_seam_round_replay :
    wraparound.replay ![1, 1, 1, 1] wraparound.roundBudget = some 1 ∧
    wraparound.replay ![2, 4, 6, 10] wraparound.roundBudget = some (-1) := by
  decide +kernel

theorem zero_fuel_replay :
    wraparound.replay ![1, 1, 1, 1] 0 = none ∧
    wraparound.replay ![0, 0, 0, 0] 0 = some 0 := by
  decide +kernel

private def single : Schedule 1 where
  moduli := ![3]
  inverses := ![1]
  nonempty := by decide
  admitted := by decide
  inverse_spec := by decide +kernel

theorem noncanonical_replay_refused :
    single.replay ![3] 1 = none ∧ single.replay ![0] 1 = some 0 := by
  decide +kernel

private def projected : Schedule 2 where
  moduli := ![5, 7]
  inverses := ![3, 3]
  nonempty := by decide
  admitted := by decide
  inverse_spec := by decide +kernel

/-- The raw residues of `6 * (-8)` on `[15, 14]` give a signed replay on `[5, 7]`. -/
theorem nonunit_projection_replay :
    ScaleTransport.checkedProjection? 6 15 12 3 = some 2 ∧
    ScaleTransport.checkedProjection? 6 14 8 5 = some 6 ∧
    projected.replay ![2, 6] projected.roundBudget = some (-1) := by
  decide +kernel

end Navier.Arithmetic.ResidueSign.Regressions

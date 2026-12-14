import Navier.TractionCap.Acceptance
import Navier.TractionCap.Regressions

/-! Both strict-decision branches are exercised through shared acceptance.
These finite cases establish no physical premises. -/

open Aeneas Aeneas.Std Result NavierTractionCapSource
open Navier.TractionCap.Numeric Navier.TractionCap.Witness Navier.TractionCap.Regressions

namespace Navier.TractionCap.AcceptanceRegressions

set_option autoImplicit false

private def valid (n : Std.U64) : ValidInput (zeroInput ⟨n, 1#u64⟩) := by
  constructor <;> norm_num [PositiveRatio, ValidRatio, zeroInput, unitRatio, zeroRatio]

private def cross (n : Std.U64) : CrossWitness (zeroInput ⟨n, 1#u64⟩) := by
  constructor <;> norm_num [InitialCross, CapCross, RadiusCross, HeightCross,
    zeroInput, unitRatio, zeroRatio]

theorem strict_decision : free_surface.traction_cap.check_stationary (zeroInput unitRatio) =
    ok (.Ok ⟨zeroInput unitRatio, .BelowTolerance⟩) := by
  have same : decision (zeroInput unitRatio) = .BelowTolerance := rfl
  simpa only [same] using Acceptance.check_stationary_eq (zeroInput unitRatio) (valid 1#u64) (cross 1#u64)

theorem equality_inconclusive : free_surface.traction_cap.check_stationary (zeroInput zeroRatio) =
    ok (.Ok ⟨zeroInput zeroRatio, .Inconclusive⟩) := by
  have same : decision (zeroInput zeroRatio) = .Inconclusive := rfl
  simpa only [same] using Acceptance.check_stationary_eq (zeroInput zeroRatio) (valid 0#u64) (cross 0#u64)

end Navier.TractionCap.AcceptanceRegressions

/-- info: 'Navier.TractionCap.AcceptanceRegressions.strict_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.AcceptanceRegressions.strict_decision
/-- info: 'Navier.TractionCap.AcceptanceRegressions.equality_inconclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.AcceptanceRegressions.equality_inconclusive

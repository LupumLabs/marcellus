import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedDirectedFold

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedFoldControls

open Navier.Stokes3Analytic.Reference.PrescribedCosines (fixtureModes)
open ArchivedDirectedFold (dynamicRow prescribedRow)

def prescribedTotals : ℚ × ℚ :=
  ((fixtureModes.map fun h => (prescribedRow h).lo).sum,
   (fixtureModes.map fun h => (prescribedRow h).hi).sum)

def dynamic001 : ℚ × ℚ :=
  let v := dynamicRow (![0, 0, 1] : Navier.Stokes3Analytic.Mode)
  (v.lo, v.hi)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
theorem prescribedTotals_exact : prescribedTotals =
    (-2565180256519 / 35184372088832, -20521442052141 / 281474976710656) := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
theorem dynamic001_exact : dynamic001 =
    (1419978514037 / 140737488355328, 2839957028075 / 281474976710656) := by
  decide +kernel

end NavierStokes3ArchivedRowMaximumCapture.ArchivedFoldControls

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedFoldControls.prescribedTotals_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedFoldControls.prescribedTotals_exact

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedFoldControls.dynamic001_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedFoldControls.dynamic001_exact


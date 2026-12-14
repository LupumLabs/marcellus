import Navier.Stokes3Analytic.DefectFast

/-! Every cell of a frame, without Mathlib. `checkAll F` is the conjunction of `checkCellFast F c`
over the cells `c < C`; `DefectAllSound.lean` proves it gives `DefectSpec` on every cell. -/

namespace Navier.Stokes3Analytic.BernsteinDefect

/-- Every cell `c < C` is accepted by the fast checker. -/
def checkAll (F : Frame) : Bool := (List.range F.record.cells).all fun c => checkCellFast F c

end Navier.Stokes3Analytic.BernsteinDefect

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.checkAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.checkAll

import Navier.Stokes3SignedNormalCapture.Rational
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedCorrection

/-! The original archived table and the named native typed words agree on
the X component of the first positive raw mode. -/

namespace Navier.Stokes3SignedNormalCapture

open NavierStokes3ArchivedRowMaximumCapture.ArchivedCorrection (secondRows)

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

theorem archive001_x_words :
    ((secondRows.find? (fun row => row.index == (0, 0, 1))).map
      (fun row => (row.c0.1, row.c1.1, row.c2.1))) =
    some (exactValue (coefficientAt archive001X 0),
      exactValue (coefficientAt archive001X 1), exactValue (coefficientAt archive001X 2)) := by
  decide +kernel

end Navier.Stokes3SignedNormalCapture

/-- info: 'Navier.Stokes3SignedNormalCapture.archive001_x_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3SignedNormalCapture.archive001_x_words

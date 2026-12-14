import Navier.RadauClockAdmissionCapture.Types
import Navier.RadauClockDiscrepancyCapture.Funs
import Navier.RadauClockSeamCapture.Funs

/-! The selected clock admission delegates to the two already captured
native routines. Their primitive provider parameters remain explicit. -/

namespace NavierRadauClockAdmissionCapture

abbrev cartesian.stokes3.radau.clock.times :=
  NavierRadauClockSeamCapture.cartesian.stokes3.radau.clock.times

abbrev cartesian.stokes3.radau.clock.Discrepancy.gate :=
  NavierRadauClockDiscrepancyCapture.cartesian.stokes3.radau.clock.Discrepancy.gate

end NavierRadauClockAdmissionCapture

import Navier.Stokes3MidpointWordCapture.Types
import Navier.Stokes3PiPilot.Funs

/-! The selected midpoint calls the already captured native Q64 floor. -/

namespace NavierStokes3MidpointWordCapture

abbrev cartesian.stokes3.certificate.observation.row.word :=
  NavierStokes3PiPilot.cartesian.stokes3.certificate.observation.row.word

end NavierStokes3MidpointWordCapture

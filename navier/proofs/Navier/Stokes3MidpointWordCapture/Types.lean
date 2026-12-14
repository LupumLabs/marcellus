import Navier.Stokes3PatchWeightCapture.Types

/-! The midpoint and its caller use the same captured patch owner. -/

namespace NavierStokes3MidpointWordCapture

abbrev cartesian.grid3.Axis3 := NavierStokes3PatchWeightCapture.cartesian.grid3.Axis3
abbrev cartesian.stokes3.stress.patch.TurnSpan3 := NavierStokes3PatchWeightCapture.cartesian.stokes3.stress.patch.TurnSpan3
abbrev cartesian.stokes3.stress.patch.RationalTurn3 := NavierStokes3PatchWeightCapture.cartesian.stokes3.stress.patch.RationalTurn3
abbrev cartesian.stokes3.stress.patch.PatchOrientation3 := NavierStokes3PatchWeightCapture.cartesian.stokes3.stress.patch.PatchOrientation3
abbrev cartesian.stokes3.stress.patch.PeriodicPatch3 := NavierStokes3PatchWeightCapture.cartesian.stokes3.stress.patch.PeriodicPatch3

end NavierStokes3MidpointWordCapture

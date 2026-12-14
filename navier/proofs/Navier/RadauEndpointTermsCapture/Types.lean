import Navier.RadauEndpointDivergenceCapture.LimitTypes

open Aeneas Aeneas.Std

namespace NavierRadauEndpointTermsCapture

abbrev F64 := NavierSource.F64
abbrev cartesian.grid3.layout.Layout3 := NavierGrid3Source.cartesian.grid3.layout.Layout3
abbrev cartesian.grid3.Axis3 := NavierGrid3Source.cartesian.grid3.Axis3
abbrev cartesian.grid3.Grid3 := NavierRadauEndpointLimitCapture.cartesian.grid3.Grid3
abbrev reference.triple.Term := NavierArithmeticSource.reference.triple.Term
abbrev cartesian.stokes3.PeriodicStokes3 := NavierRadauEndpointLimitCapture.cartesian.stokes3.PeriodicStokes3
abbrev cartesian.stokes3.KinematicPressure3 := NavierRadauEndpointLimitCapture.cartesian.stokes3.KinematicPressure3
abbrev cartesian.stokes3.FaceVelocity3 := NavierRadauEndpointLimitCapture.cartesian.stokes3.FaceVelocity3
abbrev cartesian.stokes3.StokesFrame3 := NavierRadauEndpointLimitCapture.cartesian.stokes3.StokesFrame3
abbrev cartesian.stokes3.StokesState3 := NavierRadauEndpointLimitCapture.cartesian.stokes3.StokesState3
abbrev cartesian.stokes3.radau.RadauTransport3Intermediate := NavierRadauEndpointLimitCapture.cartesian.stokes3.radau.RadauTransport3Intermediate
abbrev cartesian.stokes3.radau.RadauTransport3Iteration := NavierRadauEndpointLimitCapture.cartesian.stokes3.radau.RadauTransport3Iteration
abbrev cartesian.stokes3.radau.RadauTransport3Cost := NavierRadauEndpointLimitCapture.cartesian.stokes3.radau.RadauTransport3Cost
abbrev cartesian.stokes3.radau.RadauTransport3Work := NavierRadauEndpointLimitCapture.cartesian.stokes3.radau.RadauTransport3Work
abbrev cartesian.stokes3.radau.RadauTransport3StageWork := NavierRadauEndpointLimitCapture.cartesian.stokes3.radau.RadauTransport3StageWork
abbrev cartesian.stokes3.radau.RadauTransport3Diagnostics := NavierRadauEndpointLimitCapture.cartesian.stokes3.radau.RadauTransport3Diagnostics
abbrev cartesian.stokes3.Stokes3Limits := NavierRadauEndpointLimitCapture.cartesian.stokes3.Stokes3Limits
abbrev cartesian.stokes3.radau.RadauTransport3Limits := NavierRadauEndpointLimitCapture.cartesian.stokes3.radau.RadauTransport3Limits
abbrev cartesian.stokes3.FaceAcceleration3 := NavierRadauEndpointLimitCapture.cartesian.stokes3.FaceAcceleration3
abbrev cartesian.stokes3.radau.RadauTransport3Forcing := NavierRadauEndpointLimitCapture.cartesian.stokes3.radau.RadauTransport3Forcing
abbrev cartesian.stokes3.radau.RadauTransport3Times := NavierRadauEndpointLimitCapture.cartesian.stokes3.radau.RadauTransport3Times
abbrev cartesian.stokes3.radau.RadauTransport3Receipt := NavierRadauEndpointLimitCapture.cartesian.stokes3.radau.RadauTransport3Receipt
abbrev cartesian.stokes3.radau.PreparedRadauTransport3 := NavierRadauEndpointLimitCapture.cartesian.stokes3.radau.PreparedRadauTransport3
namespace cartesian.grid3.Axis3
export NavierGrid3Source.cartesian.grid3.Axis3 (X Y Z)
end cartesian.grid3.Axis3

end NavierRadauEndpointTermsCapture

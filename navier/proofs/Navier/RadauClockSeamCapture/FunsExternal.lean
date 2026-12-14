import Navier.RadauClockSeamCapture.Types

namespace NavierRadauClockSeamCapture

open Aeneas Aeneas.Std Result
open cartesian.stokes3 (Stokes3Error)
open cartesian.stokes3.radau (RadauTransport3Error)
open cartesian.stokes3.radau.clock (Discrepancy)

set_option autoImplicit false

/-- The actual native calls left opaque by the clock extraction. -/
structure ClockOperations where
  isFinite : F64 → Result Bool
  admitDuration : F64 → Result (core.result.Result Unit Stokes3Error)
  thirdDelta : F64 → Result F64
  addDelta : F64 → F64 → Result F64
  strictlyBefore : F64 → F64 → Result Bool
  difference : F64 → F64 → F64 → U64 →
    Result (core.result.Result Discrepancy RadauTransport3Error)

end NavierRadauClockSeamCapture

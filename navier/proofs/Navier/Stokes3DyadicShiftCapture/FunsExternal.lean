import Navier.Stokes3DyadicShiftCapture.Types
import Navier.FreeSurfaceResponsePiecewiseChargeSource.FunsExternal

open Aeneas Aeneas.Std

namespace NavierStokes3DyadicShiftCapture

def core.option.Option.ok_or {T E : Type} : Option T → E → Result (core.result.Result T E) :=
  @NavierFreeSurfaceResponsePiecewiseChargeSource.core.option.Option.ok_or T E

end NavierStokes3DyadicShiftCapture

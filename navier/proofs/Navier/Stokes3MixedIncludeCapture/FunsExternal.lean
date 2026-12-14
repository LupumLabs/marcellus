import Navier.Stokes3MixedIncludeCapture.Types
import Navier.Stokes3MixedLookupCapture.FunsExternal

open Aeneas Aeneas.Std Result

namespace NavierStokes3MixedIncludeCapture

/-- The emitted default-method dictionary form used by the fixed-bin update. -/
@[trait_default]
def core.cmp.Ord.max.default {T : Type} (ordering : Aeneas.Std.core.cmp.Ord T)
    (left right : T) : Result T :=
  Aeneas.Std.core.cmp.Ord.max.default ordering.partialOrdInst.lt left right

end NavierStokes3MixedIncludeCapture

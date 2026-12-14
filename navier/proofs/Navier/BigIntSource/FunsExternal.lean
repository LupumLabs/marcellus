import Navier.BigIntSource.Types

/-! Standard-library slice read model. Native slice extraction remains outside this graph. -/

open Aeneas Aeneas.Std Result

namespace NavierBigIntSource

def core.slice.Slice.last {T : Type} (value : Slice T) : Result (Option T) :=
  ok value.val.getLast?

end NavierBigIntSource

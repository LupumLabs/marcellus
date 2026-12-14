import Navier.Stokes3FrameInitCapture.Scalar
import Navier.Stokes3ReferenceTableCapture.Types

/-! The reached checked signed narrowing retains Rust's inner Result. -/

open Aeneas Aeneas.Std Result

namespace NavierStokes3ViscosityProducerCapture

def I32.Insts.CoreConvertTryFromI64TryFromIntError.try_from (value : Std.I64) :
    Result (core.result.Result Std.I32 core.num.error.TryFromIntError) :=
  ok (match IScalar.tryMkOpt .I32 value.val with
    | some word => .Ok word
    | none => .Err ())

end NavierStokes3ViscosityProducerCapture

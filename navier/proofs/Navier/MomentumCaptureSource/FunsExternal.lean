import Navier.MomentumCaptureSource.Types

open Aeneas Aeneas.Std Result

namespace NavierMomentumCaptureSource

/-- The same stored-bit operation used by the existing binary64 adapter. -/
@[rust_fun "core::f64::{f64}::to_bits"]
def core.f64.F64.to_bits (value : F64) : Result Std.U64 := ok value.bits

end NavierMomentumCaptureSource

import Navier.FreeSurfaceResponseSource.Types

open Aeneas Aeneas.Std Result

namespace NavierFreeSurfaceResponseSource

@[rust_fun "core::f64::{f64}::to_bits"]
def core.f64.F64.to_bits (value : F64) : Result Std.U64 :=
  ok value.bits

end NavierFreeSurfaceResponseSource

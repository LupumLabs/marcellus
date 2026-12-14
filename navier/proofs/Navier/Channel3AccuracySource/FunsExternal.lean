import Navier.Channel3AccuracySource.Types
import OptionModel

open Aeneas Aeneas.Std Result

namespace NavierChannel3AccuracySource

@[rust_fun "core::f64::{f64}::to_bits"]
def core.f64.F64.to_bits (value : F64) : Result Std.U64 :=
  ok value.bits

end NavierChannel3AccuracySource

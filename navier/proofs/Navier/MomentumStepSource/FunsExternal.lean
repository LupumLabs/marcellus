import Navier.MomentumStepSource.Types

open Aeneas Aeneas.Std Result

namespace NavierMomentumStepSource

/-- Checked scalar casts retain the ordinary range-refusal branch. -/
@[rust_fun
  "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<usize, u64, core::num::error::TryFromIntError>}::try_from"]
def Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from (value : Std.U64) :
    Result (core.result.Result Std.Usize core.num.error.TryFromIntError) :=
  Aeneas.Std.core.num.tryFromUScalar .Usize value

@[rust_fun
  "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<u64, usize, core::num::error::TryFromIntError>}::try_from"]
def U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (value : Std.Usize) :
    Result (core.result.Result Std.U64 core.num.error.TryFromIntError) :=
  Aeneas.Std.core.num.tryFromUScalar .U64 value

/-- The stored-bit operation shared with the binary64 adapter. -/
@[rust_fun "core::f64::{f64}::to_bits"]
def core.f64.F64.to_bits (value : F64) : Result Std.U64 := ok value.bits

end NavierMomentumStepSource

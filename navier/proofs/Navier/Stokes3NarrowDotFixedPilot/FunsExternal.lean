import Navier.Stokes3NarrowDotFixedPilot.Types
import OptionModel

/-! Concrete interpretations of the two emitted scalar signatures. Both use
the pinned Aeneas checked constructor. Minerva's OptionModel supplies the
Option operations. -/

open Aeneas Aeneas.Std Result

namespace NavierStokes3NarrowDotFixedPilot

@[rust_fun
  "core::convert::num::{core::convert::TryFrom<i128, u128, core::num::error::TryFromIntError>}::try_from"]
def I128.Insts.CoreConvertTryFromU128TryFromIntError.try_from (value : Std.U128) :
    Result (core.result.Result Std.I128 core.num.error.TryFromIntError) :=
  ok (match IScalar.tryMkOpt .I128 (Int.ofNat value.val) with
      | some word => .Ok word
      | none => .Err ())

@[rust_fun "core::num::{i128}::checked_neg"]
def core.num.I128.checked_neg (value : Std.I128) : Result (Option Std.I128) :=
  ok (IScalar.tryMkOpt .I128 (-value.val))

end NavierStokes3NarrowDotFixedPilot

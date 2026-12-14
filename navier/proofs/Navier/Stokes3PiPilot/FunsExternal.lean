import Navier.Stokes3PiPilot.Types
import Navier.Stokes3NormalHeatDecayCapture.FunsExternal
import Navier.FreeSurfaceResponsePiecewiseChargeSource.FunsExternal

/-! Concrete models for the six operations named by the raw external template.
The runtime represents the integer conversion error as unit. The generated
closures that consume it return `Capacity` without inspecting the payload. -/

open Aeneas Aeneas.Std Result Error

namespace NavierStokes3PiPilot

-- The captured default method passes the Ord dictionary. The pinned runtime
-- takes its less-than method directly. The initial-pressure lane uses this
-- same adapter for the emitted pure I128 comparison.
def core.cmp.Ord.max.default {T : Type} (ordering : Aeneas.Std.core.cmp.Ord T)
    (left right : T) : Result T :=
  Aeneas.Std.core.cmp.Ord.max.default ordering.partialOrdInst.lt left right

def I128.Insts.CoreConvertFromU64.from (value : Std.U64) : Result Std.I128 :=
  NavierStokes3NormalHeatDecayCapture.I128.Insts.CoreConvertFromU64.from value

@[rust_fun
  "core::convert::num::{core::convert::TryFrom<i64, i128, core::num::error::TryFromIntError>}::try_from"]
def I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from (value : Std.I128) :
    Result (core.result.Result Std.I64 core.num.error.TryFromIntError) :=
  ok (match IScalar.tryMkOpt .I64 value.val with
      | some narrowed => .Ok narrowed
      | none => .Err ())

def core.num.I64.unsigned_abs (value : Std.I64) : Result Std.U64 :=
  NavierFreeSurfaceResponsePiecewiseChargeSource.core.num.I64.unsigned_abs value

@[rust_fun "core::num::{i128}::rem_euclid"]
def core.num.I128.rem_euclid (numerator denominator : Std.I128) : Result Std.I128 :=
  if denominator.val = 0 then fail divisionByZero
  else if numerator.val = Std.I128.min ∧ denominator.val = -1 then fail integerOverflow
  else IScalar.tryMk .I128 (numerator.val % denominator.val)

@[rust_fun "core::option::{core::option::Option<@T>}::ok_or_else"]
def core.option.Option.ok_or_else {T E F : Type}
    (fallback : core.ops.function.FnOnce F Unit E) (value : Option T) (closure : F) :
    Result (core.result.Result T E) :=
  match value with
  | some value => ok (.Ok value)
  | none => do
    let error ← fallback.call_once closure ()
    ok (.Err error)

def core.result.Result.map_err {T E F O : Type}
    (mapper : core.ops.function.FnOnce O E F)
    (value : core.result.Result T E) (closure : O) :
    Result (core.result.Result T F) :=
  NavierFreeSurfaceResponsePiecewiseChargeSource.core.result.Result.map_err mapper value closure

end NavierStokes3PiPilot

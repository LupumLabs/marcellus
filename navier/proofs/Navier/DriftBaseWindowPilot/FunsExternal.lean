import Aeneas
import Navier.FreeSurfaceResponsePiecewiseChargeSource.FunsExternal
import Navier.DriftBaseWindowPilot.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048
namespace NavierDriftBaseWindowPilot

/-- [core::cmp::{impl core::cmp::PartialEq<core::cmp::Ordering> for core::cmp::Ordering}::eq]:
    Source: '/rustc/library/core/src/cmp.rs', lines 398:43-398:52
    Name pattern: [core::cmp::{core::cmp::PartialEq<core::cmp::Ordering, core::cmp::Ordering>}::eq]
    Visibility: public -/
def core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq
  : Ordering → Ordering → Result Bool := @NavierFreeSurfaceResponsePiecewiseChargeSource.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq

/-- [core::option::{core::option::Option<T>}::ok_or]:
    Source: '/rustc/library/core/src/option.rs', lines 1334:4-1334:73
    Name pattern: [core::option::{core::option::Option<@T>}::ok_or]
    Visibility: public -/
def core.option.Option.ok_or
  {T : Type} {E : Type} : Option T → E → Result (core.result.Result T E) := @NavierFreeSurfaceResponsePiecewiseChargeSource.core.option.Option.ok_or T E

/-- [core::result::{core::result::Result<T, E>}::map_err]:
    Source: '/rustc/library/core/src/result.rs', lines 962:4-964:53
    Name pattern: [core::result::{core::result::Result<@T, @E>}::map_err]
    Visibility: public -/
def core.result.Result.map_err
  {T : Type} {E : Type} {F : Type} {O : Type} (opsfunctionFnOnceOTupleEFInst :
  core.ops.function.FnOnce O E F) :
  core.result.Result T E → O → Result (core.result.Result T F) := @NavierFreeSurfaceResponsePiecewiseChargeSource.core.result.Result.map_err _ _ _ _ opsfunctionFnOnceOTupleEFInst

end NavierDriftBaseWindowPilot

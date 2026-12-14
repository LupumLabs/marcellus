import Navier.FreeSurfaceResponseSurfaceObservationSource.Types

/-! Value models for the three emitted standard-library externals. The error
mapper executes the supplied source-derived closure and preserves its failure.
-/

open Aeneas Aeneas.Std Result

namespace NavierFreeSurfaceResponseSurfaceObservationSource

/-- The emitted default-method call supplies an Ord dictionary. The pinned
runtime exposes the same default through its less-than operation. -/
def core.cmp.Ord.max.default {T : Type} (ordering : Aeneas.Std.core.cmp.Ord T)
    (left right : T) : Result T :=
  Aeneas.Std.core.cmp.Ord.max.default ordering.partialOrdInst.lt left right

@[rust_fun
  "core::cmp::{core::cmp::PartialEq<core::cmp::Ordering, core::cmp::Ordering>}::eq"]
def core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq
    (left right : Ordering) : Result Bool := ok (decide (left = right))

@[rust_fun "core::option::{core::option::Option<@T>}::ok_or"]
def core.option.Option.ok_or {T E : Type} (value : Option T) (error : E) :
    Result (core.result.Result T E) :=
  match value with
  | some value => ok (.Ok value)
  | none => ok (.Err error)

@[rust_fun "core::result::{core::result::Result<@T, @E>}::map_err"]
def core.result.Result.map_err {T E F O : Type}
    (mapper : core.ops.function.FnOnce O E F) (value : core.result.Result T E) (closure : O) :
    Result (core.result.Result T F) :=
  match value with
  | .Ok value => ok (.Ok value)
  | .Err error => do
    let mapped ← mapper.call_once closure error
    ok (.Err mapped)

end NavierFreeSurfaceResponseSurfaceObservationSource

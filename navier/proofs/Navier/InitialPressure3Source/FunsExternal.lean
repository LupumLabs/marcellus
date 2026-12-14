import Navier.InitialPressure3Source.Types

/-! Concrete interpretations of the twelve emitted operations. Integer models
use the checked source profile. In particular, plain abs is used by this Rust
producer only on admitted non-MIN numerators (and widened i32 frequencies).
No claim identifies overflowing release-profile abs with this checked model.
The source/library translation and native compiler remain trust boundaries.
-/

open Aeneas Aeneas.Std Result Error

namespace NavierInitialPressure3Source

/-- Pinned translator/runtime compatibility, used only at actual pure I128 calls. -/
def core.cmp.Ord.max.default {T : Type} (ordering : Aeneas.Std.core.cmp.Ord T)
    (left right : T) : Result T :=
  Aeneas.Std.core.cmp.Ord.max.default ordering.partialOrdInst.lt left right

@[rust_fun "core::convert::num::{core::convert::From<i128, u32>}::from"]
def I128.Insts.CoreConvertFromU32.from (value : Std.U32) : Result Std.I128 :=
  IScalar.tryMk .I128 (Int.ofNat value.val)

@[rust_fun "core::convert::num::{core::convert::TryFrom<i128, u128, core::num::error::TryFromIntError>}::try_from"]
def I128.Insts.CoreConvertTryFromU128TryFromIntError.try_from (value : Std.U128) :
    Result (core.result.Result Std.I128 core.num.error.TryFromIntError) :=
  ok (match IScalar.tryMkOpt .I128 (Int.ofNat value.val) with
      | some value => .Ok value
      | none => .Err ())

@[rust_fun "core::num::{i128}::checked_neg"]
def core.num.I128.checked_neg (value : Std.I128) : Result (Option Std.I128) :=
  ok (IScalar.tryMkOpt .I128 (-value.val))

@[rust_fun "core::num::{i32}::checked_neg"]
def core.num.I32.checked_neg (value : Std.I32) : Result (Option Std.I32) :=
  ok (IScalar.tryMkOpt .I32 (-value.val))

@[rust_fun "core::num::{i128}::checked_abs"]
def core.num.I128.checked_abs (value : Std.I128) : Result (Option Std.I128) :=
  ok (IScalar.tryMkOpt .I128 (Int.ofNat value.val.natAbs))

@[rust_fun "core::num::{i128}::div_euclid"]
def core.num.I128.div_euclid (numerator denominator : Std.I128) : Result Std.I128 :=
  if denominator.val = 0 then fail divisionByZero
  else IScalar.tryMk .I128 (numerator.val / denominator.val)

@[rust_fun "core::num::{i128}::rem_euclid"]
def core.num.I128.rem_euclid (numerator denominator : Std.I128) : Result Std.I128 :=
  if denominator.val = 0 then fail divisionByZero
  else if numerator.val = Std.I128.min ∧ denominator.val = -1 then fail integerOverflow
  else IScalar.tryMk .I128 (numerator.val % denominator.val)

@[rust_fun "core::num::{i128}::abs"]
def core.num.I128.abs (value : Std.I128) : Result Std.I128 :=
  IScalar.tryMk .I128 (Int.ofNat value.val.natAbs)

@[rust_fun "core::option::{core::option::Option<@T>}::ok_or"]
def core.option.Option.ok_or {T E : Type} (value : Option T) (error : E) :
    Result (core.result.Result T E) :=
  ok (match value with | none => .Err error | some value => .Ok value)

@[rust_fun "core::option::{core::option::Option<@T>}::and_then"]
def core.option.Option.and_then {T U F : Type}
    (mapper : core.ops.function.FnOnce F T (Option U))
    (value : Option T) (closure : F) : Result (Option U) :=
  match value with
  | none => ok none
  | some value => mapper.call_once closure value

@[rust_fun "core::option::{core::option::Option<@T>}::filter"]
def core.option.Option.filter {T P : Type}
    (predicate : core.ops.function.FnOnce P T Bool)
    (value : Option T) (closure : P) : Result (Option T) :=
  match value with
  | none => ok none
  | some value => do
    let keep ← predicate.call_once closure value
    ok (if keep then some value else none)

@[rust_fun "core::result::{core::result::Result<@T, @E>}::map_err"]
def core.result.Result.map_err {T E F O : Type}
    (mapper : core.ops.function.FnOnce O E F)
    (value : core.result.Result T E) (closure : O) :
    Result (core.result.Result T F) :=
  match value with
  | .Ok value => ok (.Ok value)
  | .Err error => do
    let mapped ← mapper.call_once closure error
    ok (.Err mapped)

end NavierInitialPressure3Source

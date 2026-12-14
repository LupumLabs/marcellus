import Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction.Source.Types
import Navier.FreeSurfaceResponseVerticalEnstrophy.Source.FunsExternal

/-! Concrete external functions shared with the receipt enstrophy capture. -/

open Aeneas Aeneas.Std Result

namespace NavierVerticalEnstrophyPredictionSource

@[rust_fun
  "core::cmp::{core::cmp::PartialEq<core::cmp::Ordering, core::cmp::Ordering>}::eq"]
def core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq :=
  NavierVerticalEnstrophySource.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq

@[rust_fun "core::convert::num::{core::convert::From<i64, u16>}::from"]
def I64.Insts.CoreConvertFromU16.from := NavierVerticalEnstrophySource.I64.Insts.CoreConvertFromU16.from

@[rust_fun "core::f64::{f64}::to_bits"]
def core.f64.F64.to_bits := NavierVerticalEnstrophySource.core.f64.F64.to_bits

@[rust_fun "core::num::{i32}::unsigned_abs"]
def core.num.I32.unsigned_abs := NavierVerticalEnstrophySource.core.num.I32.unsigned_abs

@[rust_fun "core::num::{i64}::unsigned_abs"]
def core.num.I64.unsigned_abs := NavierVerticalEnstrophySource.core.num.I64.unsigned_abs

@[rust_fun "core::num::{u64}::trailing_zeros"]
def core.num.U64.trailing_zeros := NavierVerticalEnstrophySource.core.num.U64.trailing_zeros

@[rust_fun "core::option::{core::option::Option<@T>}::ok_or"]
def core.option.Option.ok_or {T E : Type} (value : Option T) (error : E) :
    Result (core.result.Result T E) :=
  NavierVerticalEnstrophySource.core.option.Option.ok_or value error

end NavierVerticalEnstrophyPredictionSource

import Navier.FreeSurfaceResponseVerticalEnstrophy.Source.Types
import Navier.FreeSurfaceResponseSource.FunsExternal
import Navier.FreeSurfaceResponseSurfaceObservationSource.FunsExternal

/-! Concrete scalar and library models for the external capture template. -/

open Aeneas Aeneas.Std Result

namespace NavierVerticalEnstrophySource

@[rust_fun
  "core::cmp::{core::cmp::PartialEq<core::cmp::Ordering, core::cmp::Ordering>}::eq"]
def core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq :=
  NavierFreeSurfaceResponseSurfaceObservationSource.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq

@[rust_fun "core::convert::num::{core::convert::From<i64, u16>}::from"]
def I64.Insts.CoreConvertFromU16.from (value : U16) : Result I64 :=
  ok (UScalar.hcast .I64 value)

@[rust_fun "core::f64::{f64}::to_bits"]
def core.f64.F64.to_bits := NavierFreeSurfaceResponseSource.core.f64.F64.to_bits

@[rust_fun "core::num::{i32}::unsigned_abs"]
def core.num.I32.unsigned_abs (value : I32) : Result U32 :=
  ok ⟨BitVec.ofNat 32 value.val.natAbs⟩

@[rust_fun "core::num::{i64}::unsigned_abs"]
def core.num.I64.unsigned_abs (value : I64) : Result U64 :=
  ok ⟨BitVec.ofNat 64 value.val.natAbs⟩

@[rust_fun "core::num::{u64}::trailing_zeros"]
def core.num.U64.trailing_zeros (value : U64) : Result U32 :=
  ok ⟨BitVec.ofNat 32 (BitVec.ofNat 64 value.val).ctz.toNat⟩

@[rust_fun "core::option::{core::option::Option<@T>}::ok_or"]
def core.option.Option.ok_or {T E : Type} (value : Option T) (error : E) :
    Result (core.result.Result T E) :=
  NavierFreeSurfaceResponseSurfaceObservationSource.core.option.Option.ok_or value error

end NavierVerticalEnstrophySource

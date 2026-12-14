import Navier.Channel3SquaresSource.Types
import OptionModel

open Aeneas Aeneas.Std Result

namespace NavierChannel3SquaresSource

/-- The existing checked scalar-cast model retains platform range refusal. -/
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

@[rust_fun "core::f64::{f64}::to_bits"]
def core.f64.F64.to_bits (value : F64) : Result Std.U64 := ok value.bits

/-- A single native observation is an external effect. This projection does
not assert a fixed Boolean throughout a concurrent native quota. -/
@[rust_fun
  "core::sync::atomic::{core::sync::atomic::Atomic<bool, core::sync::atomic::private::Align1<u8>>}::load"]
def core.sync.atomic.AtomicBoolAlign1U8.load
    (observed : _root_.core.sync.atomic.Atomic Bool (_root_.core.sync.atomic.private.Align1 Std.U8))
    (_ordering : core.sync.atomic.Ordering) : Result Bool := ok observed

@[rust_fun
  "alloc::sync::{core::ops::deref::Deref<alloc::sync::Arc<@T>, @T>}::deref"]
def alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref {T : Type} (_Allocator : Type)
    (value : _root_.alloc.sync.Arc T) : Result T := ok value

end NavierChannel3SquaresSource

import Navier.FreeSurfaceResponseResidualSource.Types

open Aeneas Aeneas.Std Result

namespace NavierFreeSurfaceResponseResidualSource

@[rust_fun
  "core::cmp::{core::cmp::PartialEq<core::cmp::Ordering, core::cmp::Ordering>}::eq"]
def core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq
    (left right : Ordering) : Result Bool := ok (decide (left = right))

@[rust_fun "core::f64::{f64}::to_bits"]
def core.f64.F64.to_bits (value : F64) : Result Std.U64 := ok value.bits

/-- One observed Boolean only. A live cancellation handle may produce either
Boolean independently at every source-body observation in Trace. -/
@[rust_fun
  "core::sync::atomic::{core::sync::atomic::Atomic<bool, core::sync::atomic::private::Align1<u8>>}::load"]
def core.sync.atomic.AtomicBoolAlign1U8.load
    (observed : core.sync.atomic.Atomic Bool (core.sync.atomic.private.Align1 Std.U8))
    (_ordering : core.sync.atomic.Ordering) : Result Bool := ok observed

@[rust_fun
  "alloc::sync::{core::ops::deref::Deref<alloc::sync::Arc<@T>, @T>}::deref"]
def alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref {T : Type} (_Allocator : Type)
    (value : alloc.sync.Arc T) : Result T := ok value

end NavierFreeSurfaceResponseResidualSource

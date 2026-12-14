import Navier.PeriodicPatchTractionSource.Types

/-! Concrete models for the retained library externals. Closure and
dictionary effects propagate through the models.
The Rust/library-to-model correspondence remains a translation trust boundary.
Option/Result definitions reuse the closed Minerva OptionModel and Navier
DetailBound models. Range semantics follows the pinned June Rust core,
including its exhausted upper bound. -/

open Aeneas Aeneas.Std Result Error

namespace NavierPeriodicPatchTractionSource

@[rust_fun "core::cmp::{core::cmp::PartialEq<core::cmp::Ordering, core::cmp::Ordering>}::eq"]
def core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq (left right : Ordering) : Result Bool :=
  ok (decide (left = right))

@[rust_fun "core::cmp::{core::cmp::Ordering}::reverse"]
def core.cmp.Ordering.reverse (value : Ordering) : Result Ordering :=
  ok (match value with | .lt => .gt | .eq => .eq | .gt => .lt)

@[rust_fun "core::num::{i64}::unsigned_abs"]
def core.num.I64.unsigned_abs (value : Std.I64) : Result Std.U64 :=
  UScalar.tryMk .U64 value.val.natAbs

@[rust_fun "core::num::{i128}::div_euclid"]
def core.num.I128.div_euclid (numerator denominator : Std.I128) : Result Std.I128 :=
  if denominator.val = 0 then fail divisionByZero
  else IScalar.tryMk .I128 (numerator.val / denominator.val)

@[rust_fun "core::ops::range::{core::ops::range::RangeInclusive<@Idx>}::contains"]
def core.ops.range.RangeInclusive.contains {Idx U : Type}
    (_ : Aeneas.Std.core.cmp.PartialOrd Idx Idx)
    (first : Aeneas.Std.core.cmp.PartialOrd Idx U)
    (last : Aeneas.Std.core.cmp.PartialOrd U Idx)
    (range : Aeneas.Std.core.ops.range.RangeInclusive Idx) (value : U) : Result Bool := do
  let lower ← first.le range.start value
  if lower then
    if range.exhausted then last.lt value range.«end» else last.le value range.«end»
  else ok false

@[rust_fun "core::option::{core::option::Option<@T>}::is_none_or"]
def core.option.Option.is_none_or {T F : Type}
    (predicate : Aeneas.Std.core.ops.function.FnOnce F T Bool)
    (value : Option T) (closure : F) : Result Bool :=
  match value with
  | none => ok true
  | some value => predicate.call_once closure value

@[rust_fun "core::option::{core::option::Option<@T>}::map_or"]
def core.option.Option.map_or {T U F : Type}
    (mapper : Aeneas.Std.core.ops.function.FnOnce F T U)
    (value : Option T) (fallback : U) (closure : F) : Result U :=
  match value with
  | none => ok fallback
  | some value => mapper.call_once closure value

@[rust_fun "core::option::{core::option::Option<@T>}::ok_or"]
def core.option.Option.ok_or {T E : Type} (value : Option T) (error : E) :
    Result (Aeneas.Std.core.result.Result T E) :=
  ok (match value with | none => .Err error | some value => .Ok value)

@[rust_fun "core::option::{core::option::Option<@T>}::and_then"]
def core.option.Option.and_then {T U F : Type}
    (mapper : Aeneas.Std.core.ops.function.FnOnce F T (Option U))
    (value : Option T) (closure : F) : Result (Option U) :=
  match value with
  | none => ok none
  | some value => mapper.call_once closure value

@[rust_fun "core::result::{core::result::Result<@T, @E>}::map_err"]
def core.result.Result.map_err {T E F O : Type}
    (mapper : Aeneas.Std.core.ops.function.FnOnce O E F)
    (value : Aeneas.Std.core.result.Result T E) (closure : O) :
    Result (Aeneas.Std.core.result.Result T F) :=
  match value with
  | .Ok value => ok (.Ok value)
  | .Err error => do
    let mapped ← mapper.call_once closure error
    ok (.Err mapped)

def LibraryModel.sliceAny {T F : Type}
    (predicate : Aeneas.Std.core.ops.function.FnMut F T Bool)
    (slice : Slice T) (index : Nat) (remaining : List T) (closure : F) :
    Result (Bool × Aeneas.Std.core.slice.iter.Iter T) :=
  let run : Nat → F → Result (Bool × Aeneas.Std.core.slice.iter.Iter T) :=
    List.rec
      (motive := fun _ => Nat → F → Result (Bool × Aeneas.Std.core.slice.iter.Iter T))
      (fun cursor _ => ok (false, ⟨slice, cursor⟩))
      (fun first _ next cursor state => do
        let (found, state) ← predicate.call_mut state first
        if found then ok (true, ⟨slice, cursor + 1⟩)
        else next (cursor + 1) state)
      remaining
  run index closure

@[rust_fun "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::any"]
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any {T F : Type}
    (predicate : Aeneas.Std.core.ops.function.FnMut F T Bool)
    (iterator : Aeneas.Std.core.slice.iter.Iter T) (closure : F) :
    Result (Bool × Aeneas.Std.core.slice.iter.Iter T) :=
  LibraryModel.sliceAny predicate iterator.slice iterator.i (iterator.slice.val.drop iterator.i) closure

end NavierPeriodicPatchTractionSource

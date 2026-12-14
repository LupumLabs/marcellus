import Navier.Stokes3ViscosityProducerCapture.Types

/-! Concrete standard-library bindings for the emitted viscosity producer. -/

open Aeneas Aeneas.Std Result

namespace NavierStokes3ViscosityProducerCapture

@[trait_default]
def core.cmp.Ord.max.default {T : Type} (order : Aeneas.Std.core.cmp.Ord T)
    (a b : T) : Result T := do
  let less ← order.partialOrdInst.lt b a
  if less then Aeneas.Std.Result.ok a else Aeneas.Std.Result.ok b

theorem max_usize_eq (a b : Usize) :
    core.cmp.Ord.max.default Aeneas.Std.core.cmp.OrdUsize a b =
      Aeneas.Std.Result.ok (Aeneas.Std.core.cmp.impls.OrdUsize.max a b) := by
  simp only [core.cmp.Ord.max.default, Aeneas.Std.core.cmp.impls.PartialOrdUsize.lt,
    liftFun2, bind_tc_ok, Aeneas.Std.core.cmp.impls.OrdUsize.max, UScalar.lt_equiv]
  by_cases less : a.val < b.val
  · have reverse : ¬ b.val < a.val := by omega
    simp [less, reverse]
  · by_cases reverse : b.val < a.val
    · simp [less, reverse]
    · have same : a = b := by scalar_tac
      subst b
      simp

def core.bool.Bool.then {T F : Type} (f : core.ops.function.FnOnce F Unit T)
    (condition : Bool) (closure : F) : Result (Option T) :=
  if condition then do
    let value ← f.call_once closure ()
    Aeneas.Std.Result.ok (some value)
  else Aeneas.Std.Result.ok none

def core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq (a b : Ordering) : Result Bool :=
  Aeneas.Std.Result.ok (a == b)

def I128.Insts.CoreConvertTryFromU128TryFromIntError.try_from (value : Std.U128) :
    Result (core.result.Result Std.I128 core.num.error.TryFromIntError) :=
  Aeneas.Std.Result.ok (match IScalar.tryMkOpt .I128 (Int.ofNat value.val) with
    | some word => .Ok word
    | none => .Err ())

def I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from (value : Std.I128) :
    Result (core.result.Result Std.I64 core.num.error.TryFromIntError) :=
  Aeneas.Std.Result.ok (match IScalar.tryMkOpt .I64 value.val with
    | some word => .Ok word
    | none => .Err ())

def core.num.I128.unsigned_abs (value : Std.I128) : Result Std.U128 :=
  Aeneas.Std.Result.ok ⟨BitVec.ofNat 128 value.val.natAbs⟩

def core.num.U64.trailing_zeros (value : Std.U64) : Result Std.U32 :=
  Aeneas.Std.Result.ok ⟨BitVec.ofNat 32 (BitVec.ofNat 64 value.val).ctz.toNat⟩

def core.option.Option.unwrap_or_else {T F : Type} (f : core.ops.function.FnOnce F Unit T)
    (value : Option T) (closure : F) : Result T :=
  match value with
  | some word => Aeneas.Std.Result.ok word
  | none => f.call_once closure ()

def core.option.Option.ok_or {T E : Type} (value : Option T) (error : E) :
    Result (core.result.Result T E) :=
  Aeneas.Std.Result.ok (match value with | some word => .Ok word | none => .Err error)

def core.option.Option.and_then {T U F : Type} (f : core.ops.function.FnOnce F T (Option U))
    (value : Option T) (closure : F) : Result (Option U) :=
  match value with
  | some word => f.call_once closure word
  | none => Aeneas.Std.Result.ok none

def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type} (value : Option T) :
    Result (core.ops.control_flow.ControlFlow (Option core.convert.Infallible) T) :=
  Aeneas.Std.Result.ok (match value with | some word => .Continue word | none => .Break none)

def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
    (T : Type) (value : Option core.convert.Infallible) : Result (Option T) :=
  match value with
  | none => Aeneas.Std.Result.ok none
  | some impossible => nomatch impossible

def core.result.Result.ok {T E : Type} (value : core.result.Result T E) : Result (Option T) :=
  Aeneas.Std.Result.ok (match value with | .Ok word => some word | .Err _ => none)

def core.result.Result.map_err {T E F O : Type} (f : core.ops.function.FnOnce O E F)
    (value : core.result.Result T E) (closure : O) : Result (core.result.Result T F) :=
  match value with
  | .Ok word => Aeneas.Std.Result.ok (.Ok word)
  | .Err error => do
    let next ← f.call_once closure error
    Aeneas.Std.Result.ok (.Err next)

def core.result.Result.unwrap_or {T E : Type} (value : core.result.Result T E) (fallback : T) :
    Result T :=
  match value with | .Ok word => Aeneas.Std.Result.ok word | .Err _ => Aeneas.Std.Result.ok fallback

def core.result.Result.unwrap_or_else {T E F : Type} (f : core.ops.function.FnOnce F E T)
    (value : core.result.Result T E) (closure : F) : Result T :=
  match value with | .Ok word => Aeneas.Std.Result.ok word | .Err error => f.call_once closure error

end NavierStokes3ViscosityProducerCapture

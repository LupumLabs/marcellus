import Navier.Stokes3MixedCoreCapture.Types

open Aeneas Aeneas.Std Result

namespace NavierStokes3MixedCoreCapture

/-! Keep the three scalar-only models independent of the Axis3 declarations in the
    original initial-pressure capture. Their complete definitions agree by `rfl`. -/

def I128.Insts.CoreConvertFromU32.from (value : Std.U32) : Result Std.I128 :=
  IScalar.tryMk .I128 (Int.ofNat value.val)

def core.num.I128.checked_abs (value : Std.I128) : Result (Option Std.I128) :=
  ok (IScalar.tryMkOpt .I128 (Int.ofNat value.val.natAbs))

def core.option.Option.ok_or {T E : Type} (value : Option T) (error : E) :
    Result (core.result.Result T E) :=
  ok (match value with | none => .Err error | some value => .Ok value)

-- Private interpretation candidate for the fourth template entry.
def core.num.I32.unsigned_abs (value : Std.I32) : Result Std.U32 :=
  UScalar.tryMk .U32 value.val.natAbs

end NavierStokes3MixedCoreCapture

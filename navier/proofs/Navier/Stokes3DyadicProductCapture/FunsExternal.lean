import Navier.Stokes3DyadicProductCapture.Types
import Navier.FreeSurfaceResponsePiecewiseChargeSource.FunsExternal

open Aeneas Aeneas.Std Result

namespace NavierStokes3DyadicProductCapture

@[trait_default]
def core.cmp.Ord.max.default {T : Type} (order : Aeneas.Std.core.cmp.Ord T)
    (x y : T) : Result T :=
  Aeneas.Std.core.cmp.Ord.max.default order.partialOrdInst.lt x y

def core.cmp.Ordering.reverse : Ordering → Result Ordering
  | .lt => ok .gt
  | .eq => ok .eq
  | .gt => ok .lt

def I64.Insts.CoreConvertFromU32.from (x : Std.U32) : Result Std.I64 :=
  ok ⟨BitVec.ofInt 64 (Int.ofNat x.val)⟩

def I32.Insts.CoreConvertTryFromI64TryFromIntError.try_from (x : Std.I64) :
    Result (core.result.Result Std.I32 core.num.error.TryFromIntError) :=
  ok (match IScalar.tryMkOpt .I32 x.val with
    | some y => .Ok y
    | none => .Err ())

def core.num.I128.unsigned_abs (x : Std.I128) : Result Std.U128 :=
  ok ⟨BitVec.ofNat 128 x.val.natAbs⟩

def core.num.I128.signum (x : Std.I128) : Result Std.I128 :=
  ok (if x.val < 0 then (-1)#i128 else if x.val = 0 then 0#i128 else 1#i128)

def core.result.Result.map_err {T E F O : Type} (mapper : core.ops.function.FnOnce O E F)
    (x : core.result.Result T E) (closure : O) : Result (core.result.Result T F) :=
  NavierFreeSurfaceResponsePiecewiseChargeSource.core.result.Result.map_err mapper x closure

end NavierStokes3DyadicProductCapture

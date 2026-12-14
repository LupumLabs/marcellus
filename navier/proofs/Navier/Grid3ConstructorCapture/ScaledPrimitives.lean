import Navier.Grid3ConstructorCapture.Binary64
import Navier.PeriodicPatchTractionSource.FunsExternal

/-! Each binding replaces one named primitive from the selected Rust body.
The Scaled operations themselves are the emitted calls in ScaledFuns. -/

namespace NavierGrid3ConstructorCapture

open Aeneas Aeneas.Std Result
open Navier.Grid3ConstructorCapture

set_option autoImplicit false

def core.f64.F64.is_finite (word : F64) : Result Bool := ok (Binary64.isFinite word)
def core.f64.F64.to_bits (word : F64) : Result U64 := ok word.bits
def core.f64.F64.from_bits (word : U64) : Result F64 := ok ⟨word⟩
def core.f64.F64.copysign (word sign : F64) : Result F64 := ok (Binary64.copySign word sign)
def std.f64.F64.floor (word : F64) : Result F64 := ok (Binary64.floor word)
def std.f64.F64.mul_add (left right addend : F64) : Result F64 := ok (Binary64.fused left right addend)

def cartesian.grid3.ieee_usize_to_f64 (word : Usize) : Result F64 := ok (Binary64.fromUsize word)
def scaled.ieee_add (left right : F64) : Result F64 := ok (Binary64.add left right)
def scaled.ieee_sub (left right : F64) : Result F64 := ok (Binary64.sub left right)
def scaled.ieee_mul (left right : F64) : Result F64 := ok (Binary64.mul left right)
def scaled.ieee_div (left right : F64) : Result F64 := ok (Binary64.div left right)
def scaled.ieee_neg (word : F64) : Result F64 := ok (Binary64.negate word)
def scaled.ieee_lt (left right : F64) : Result Bool := ok (Binary64.lt left right)
def scaled.ieee_eq (left right : F64) : Result Bool := ok (Binary64.eq left right)
abbrev scaled.ieee_from_bits := core.f64.F64.from_bits
def scaled.ieee_u64 (word : F64) : Result U64 := ok (Binary64.toU64 word)

abbrev core.ops.range.RangeInclusive.contains := @NavierPeriodicPatchTractionSource.core.ops.range.RangeInclusive.contains

end NavierGrid3ConstructorCapture

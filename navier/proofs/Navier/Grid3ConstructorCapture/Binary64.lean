import Navier.Grid3ConstructorCapture.Types
import Navier.Handoff.Nearest
import Navier.Semantics.BinaryEncoding
import Navier.Arithmetic.TripleRow

/-! The binary64 primitives reached by scaled grid geometry. Each arithmetic
primitive rounds once. The emitted Scaled body decides when to call it. -/

namespace Navier.Grid3ConstructorCapture.Binary64

open Aeneas Aeneas.Std
open NavierGrid3ConstructorCapture (F64)
open Navier.SourceProofs.Word (exponent fraction)
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)
open Navier.Semantics BinaryEncoding NearestRounding

set_option autoImplicit false
set_option exponentiation.threshold 8192

abbrev format := Format.binary64

def ofWord (value : Nat) : F64 := ⟨⟨BitVec.ofNat 64 value⟩⟩

def negative (word : F64) : Bool := negativeBit format word.bits.val

def magnitudeBits (word : F64) : Nat := word.bits.val % format.signBit

def isFinite (word : F64) : Bool := decide (exponent word.bits < 2047)

def isNaN (word : F64) : Bool := decide (exponent word.bits = 2047 ∧ fraction word.bits ≠ 0)

def isInfinite (word : F64) : Bool := decide (magnitudeBits word = format.infinity)

def isZero (word : F64) : Bool := decide (magnitudeBits word = 0)

def polarity (sign : Bool) : Nat := if sign then format.signBit else 0

def copySign (magnitude sign : F64) : F64 := ofWord (polarity (negative sign) + magnitudeBits magnitude)

def negate (word : F64) : F64 := ofWord (polarity (!negative word) + magnitudeBits word)

def infinity (sign : Bool) : F64 := ofWord (polarity sign + format.infinity)

def quietNaN : F64 := ofWord 0x7ff8000000000000

def signedZero (sign : Bool) : F64 := ofWord (polarity sign)

def value (word : F64) : ℚ := rationalWord word.bits

/-- Compute on the binary64 lattice in units of the minimum subnormal.
The existing integer quotient chooses the even significand at a midpoint. -/
def roundMagnitude (numerator denominator : Nat) : Nat :=
  let units := numerator * 2 ^ 1074
  let scale := (units / denominator).log2 - format.fractionBits
  if scale > format.maxScale then format.infinity else
    let quantum := denominator * 2 ^ scale
    let count := quotient (units / quantum) (units % quantum) quantum
    BinaryEncoding.magnitudeBits format scale count

def round (number : ℚ) (negativeZero : Bool) : F64 :=
  let sign := if number = 0 then negativeZero else decide (number < 0)
  ofWord (polarity sign + roundMagnitude number.num.natAbs number.den)

/-- Comparison never uses a decoded rational for an infinite or NaN word. -/
def eq (left right : F64) : Bool :=
  !isNaN left && !isNaN right &&
    (decide (left.bits = right.bits) || (isZero left && isZero right))

def lt (left right : F64) : Bool :=
  !isNaN left && !isNaN right && !eq left right &&
    if negative left then
      !negative right || decide (magnitudeBits right < magnitudeBits left)
    else
      !negative right && decide (magnitudeBits left < magnitudeBits right)

def add (left right : F64) : F64 :=
  if isNaN left || isNaN right then quietNaN
  else if isInfinite left then
    if isInfinite right && (negative left != negative right) then quietNaN else left
  else if isInfinite right then right
  else round (value left + value right) (negative left && negative right)

def sub (left right : F64) : F64 := add left (negate right)

def mul (left right : F64) : F64 :=
  let sign := negative left ^^ negative right
  if isNaN left || isNaN right || (isInfinite left && isZero right) || (isInfinite right && isZero left)
  then quietNaN
  else if isInfinite left || isInfinite right then infinity sign
  else round (value left * value right) sign

def div (left right : F64) : F64 :=
  let sign := negative left ^^ negative right
  if isNaN left || isNaN right || (isInfinite left && isInfinite right) || (isZero left && isZero right)
  then quietNaN
  else if isInfinite left || isZero right then infinity sign
  else if isInfinite right then signedZero sign
  else round (value left / value right) sign

/-- One rounding of the exact multiply-add, including the two zero signs. -/
def fused (left right addend : F64) : F64 :=
  let sign := negative left ^^ negative right
  if isNaN left || isNaN right || isNaN addend || (isInfinite left && isZero right)
      || (isInfinite right && isZero left)
  then quietNaN
  else if isInfinite left || isInfinite right then
    if isInfinite addend && (sign != negative addend) then quietNaN else infinity sign
  else if isInfinite addend then addend
  else round (value left * value right + value addend) (sign && negative addend)

private def integerFloor (word : F64) : Int :=
  (value word).num / ((value word).den : Int)

def floor (word : F64) : F64 :=
  if isFinite word then round ((integerFloor word : Int) : ℚ) (negative word) else word

def toU64 (word : F64) : U64 :=
  if negative word || isNaN word then 0#u64
  else if isInfinite word then 18446744073709551615#u64
  else (ofWord (min (integerFloor word).toNat (2 ^ 64 - 1))).bits

def fromUsize (word : Usize) : F64 := round (word.val : ℚ) false

end Navier.Grid3ConstructorCapture.Binary64

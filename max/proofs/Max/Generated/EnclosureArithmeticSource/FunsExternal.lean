import Max.Generated.EnclosureArithmeticSource.Types
import Max.Generated.AccumulatorSource.Funs
import Max.Generated.WordExpansionSource.IteratorNext
import Max.Generated.ProductOrderSource

/-! Word interpretations of the floating leaves in the production enclosure.
The arithmetic instructions and square-root proposal take their native result
words as inputs. Existing captures supply the exact accumulator and comparator
methods. -/

open Aeneas Aeneas.Std Result Max.CompactBinary64

namespace MaxEnclosureArithmeticSource

structure FloatOps where
  mul : U64 → U64 → U64
  div : U64 → U64 → U64
  sqrt : U64 → U64

def sum.ExactSum.asExpansionInput : sum.ExactSum → MaxWordExpansionSource.sum.ExactSum
  | .Compact high low => .Compact high low
  | .Wide wide => .Wide ⟨wide.words, wide.negative⟩

abbrev sum.ExactSum.total := MaxAccumulatorSource.sum.ExactSum.total

def sum.ExactSum.words (state : sum.ExactSum) : Result sum.WordExpansion :=
  MaxWordExpansionSource.sum.ExactSum.words state.asExpansionInput

abbrev sum.WordExpansion.Insts.CoreIterTraitsIteratorIteratorU64.next :=
  MaxWordExpansionSource.sum.WordExpansion.iterator_next

abbrev heat.enclosure.product.compare_magnitudes :=
  MaxProductOrderSource.heat.enclosure.product.compare_magnitudes

abbrev heat.enclosure.product.brackets_square_root :=
  MaxProductOrderSource.heat.enclosure.product.brackets_square_root

end MaxEnclosureArithmeticSource

namespace max.binary64

open MaxEnclosureArithmeticSource

def fromWordBits (bits : Nat) : U64 := ⟨BitVec.ofNat 64 bits⟩

def infCode : Nat := 0x7ff0000000000000

def is_sign_negative (word : U64) : Result Bool := ok (isNegative word)

def to_bits (word : U64) : Result U64 := ok word

def reverse (direction : Ordering) : Result Ordering := ok direction.swap

def ge_zero (word : U64) : Result Bool :=
  ok (decide (magnitudeCode word ≤ infCode) &&
    (!isNegative word || decide (magnitudeCode word = 0)))

def gt_zero (word : U64) : Result Bool :=
  ok (decide (magnitudeCode word ≤ infCode) &&
    !isNegative word && decide (magnitudeCode word ≠ 0))

/-- The bit operations of Rust's binary64 'next_up', including both zeros
and the finite-to-infinite boundary. -/
def nextUpWord (word : U64) : U64 :=
  if magnitudeCode word > infCode || word == 0x7ff0000000000000#u64 then word
  else if magnitudeCode word = 0 then 1#u64
  else if isNegative word then fromWordBits (word.val - 1)
  else fromWordBits (word.val + 1)

/-- Rust's 'next_down' steps the magnitude in the opposite sign convention. -/
def nextDownWord (word : U64) : U64 := opposite (nextUpWord (opposite word))

def next_up (word : U64) : Result U64 := ok (nextUpWord word)

def next_down (word : U64) : Result U64 := ok (nextDownWord word)

def mul (float : FloatOps) (left right : U64) : Result U64 := ok (float.mul left right)

def div (float : FloatOps) (left right : U64) : Result U64 := ok (float.div left right)

def sqrt (float : FloatOps) (word : U64) : Result U64 := ok (float.sqrt word)

end max.binary64

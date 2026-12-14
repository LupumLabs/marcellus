import Max.Generated.HeatEnclosureSource.Types
import Max.Generated.EnclosureArithmeticSource.Funs
import Max.Generated.RescanSource.FunsExternal
import Max.Heat.HeatWord

/-! Bind the captured fold to the shared accumulator and arithmetic kernels.
The motional evaluator supplies the word used by replay, together with its
unused cross product. Validation of the continuous fields is outside this fold. -/

namespace MaxHeatEnclosureSource

open Aeneas Aeneas.Std Result
open Max.CompactBinary64 Max.RootOrder Max.HeatWord
open scoped max.binary64

def binary64.equal (left right : U64) : Result Bool := ok (decide (valueUnits left = valueUnits right))
def binary64.less (left right : U64) : Result Bool := ok (decide (valueUnits left < valueUnits right))
def binary64.less_equal (left right : U64) : Result Bool := ok (decide (valueUnits left ≤ valueUnits right))
def binary64.is_finite (word : U64) : Result Bool := ok (decide (FiniteWord word))
def binary64.abs (word : U64) : Result U64 := ok (absWord word)
def binary64.min (left right : U64) : Result U64 := ok (minWord left right)
def binary64.max (left right : U64) : Result U64 := ok (maxWord left right)
def core.f64.U64.INFINITY : Result U64 := ok infinityWord

def core.option.Option.ok_or {T E : Type} (value : Option T) (error : E) :
    Result (core.result.Result T E) :=
  ok (match value with | some found => .Ok found | none => .Err error)

abbrev Motion := circuit.Face → Array U64 3#usize → Array U64 3#usize →
  U64 × Array U64 3#usize

def circuit.Face.motional_voltage_and_cross (motion : Motion) (face : circuit.Face)
    (velocity induction : Array U64 3#usize) : Result (U64 × Array U64 3#usize) :=
  ok (motion face velocity induction)

def sum.ExactSum.add_for_total (available : Usize → Bool) (state : sum.ExactSum) (word : U64)
    (index : Usize) : Result (core.result.Result Unit error.Error × sum.ExactSum) :=
  MaxRescanSource.sum.ExactSum.add_for_total (available index) state word index

abbrev heat.enclosure.product_bounds := MaxEnclosureArithmeticSource.heat.enclosure.product_bounds
abbrev heat.enclosure.square_div_upper := MaxEnclosureArithmeticSource.heat.enclosure.square_div_upper
abbrev heat.enclosure.sqrt_bounds := MaxEnclosureArithmeticSource.heat.enclosure.sqrt_bounds

def heat.enclosure.exact_sum_bounds (state : sum.ExactSum) : Result (Option heat.enclosure.Bounds) :=
  MaxEnclosureArithmeticSource.heat.enclosure.exact_sum_bounds state.asAccumulator

end MaxHeatEnclosureSource

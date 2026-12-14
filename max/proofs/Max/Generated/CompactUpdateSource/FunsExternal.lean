import Max.Generated.CompactUpdateSource.Types
import Max.Arithmetic.FastTwoSum
import Max.Heat.SteadyRow

/-! The captured externals use binary64 words as their carrier. Native arithmetic
is interpreted on finite operands, with overflow represented by signed infinity. -/

open Aeneas Aeneas.Std Result Max.CompactBinary64

namespace max.binary64

scoped instance finiteDecidable (word : U64) : Decidable (FiniteWord word) := by
  unfold FiniteWord
  infer_instance

def infinity (negative : Bool) : U64 :=
  if negative then 0xfff0000000000000#u64 else 0x7ff0000000000000#u64

def add (left right : U64) : Result U64 :=
  if FiniteWord left ∧ FiniteWord right then
    ok ((Max.FastTwoSum.roundedAdd left right).getD
      (infinity (decide (valueUnits left + valueUnits right < 0))))
  else fail .assertionFailure

def sub (left right : U64) : Result U64 := add left (opposite right)

def abs (word : U64) : Result U64 := ok (Max.SteadyRow.absoluteWord word)

def is_finite (word : U64) : Result Bool := ok (decide (FiniteWord word))

def lt (left right : U64) : Result Bool :=
  if FiniteWord left ∧ FiniteWord right then ok (decide (valueUnits left < valueUnits right))
  else fail .assertionFailure

def eq (left right : U64) : Result Bool :=
  if FiniteWord left ∧ FiniteWord right then ok (decide (valueUnits left = valueUnits right))
  else fail .assertionFailure

def ne (left right : U64) : Result Bool := do
  let equal ← eq left right
  ok (!equal)

end max.binary64

/-- The standard `Try` implementation used by `?` on Rust's `Option`. -/
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type} :
    Option T → Result (core.ops.control_flow.ControlFlow (Option core.convert.Infallible) T)
  | some value => ok (.Continue value)
  | none => ok (.Break none)

/-- Convert the sole possible `Option` residual to the caller's result type. -/
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
    (T : Type) : Option core.convert.Infallible → Result (Option T)
  | none => ok none
  | some impossible => nomatch impossible

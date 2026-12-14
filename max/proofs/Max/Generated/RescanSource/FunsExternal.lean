import Max.Generated.RescanSource.Types
import Max.Generated.AccumulatorSource.Funs
import Max.Generated.WordExpansionSource.IteratorNext

/-! Identify the same Rust state across the rescan and accumulator captures. -/

open Aeneas Aeneas.Std Result

namespace MaxRescanSource

def sum.ExactSum.asAccumulator : sum.ExactSum → MaxAccumulatorSource.sum.ExactSum
  | .Compact high low => .Compact high low
  | .Wide wide => .Wide ⟨wide.words, wide.negative⟩

def sum.ExactSum.ofAccumulator : MaxAccumulatorSource.sum.ExactSum → sum.ExactSum
  | .Compact high low => .Compact high low
  | .Wide wide => .Wide ⟨wide.words, wide.negative⟩

@[simp] theorem sum.ExactSum.accumulator_roundtrip (state : MaxAccumulatorSource.sum.ExactSum) :
    (sum.ExactSum.ofAccumulator state).asAccumulator = state := by
  cases state <;> rfl

def sum.ExactSum.asExpansionInput : sum.ExactSum → MaxWordExpansionSource.sum.ExactSum
  | .Compact high low => .Compact high low
  | .Wide wide => .Wide ⟨wide.words, wide.negative⟩

def sum.WordExpansion.asExpansion : sum.WordExpansion → MaxWordExpansionSource.sum.WordExpansion
  | .Compact high low => .Compact high low
  | .Wide words negative => .Wide words negative

def sum.WordExpansion.ofExpansion : MaxWordExpansionSource.sum.WordExpansion → sum.WordExpansion
  | .Compact high low => .Compact high low
  | .Wide words negative => .Wide words negative

@[simp] theorem sum.WordExpansion.expansion_roundtrip (state : MaxWordExpansionSource.sum.WordExpansion) :
    (sum.WordExpansion.ofExpansion state).asExpansion = state := by
  cases state <;> rfl

private def error.Field.ofAccumulator : MaxAccumulatorSource.error.Field → error.Field
  | .CellPotential => .CellPotential
  | .ElectrodePotential => .ElectrodePotential
  | .Velocity => .Velocity
  | .MagneticInduction => .MagneticInduction

private def error.Stage.ofAccumulator : MaxAccumulatorSource.error.Stage → error.Stage
  | .Current => .Current
  | .ForceAndPower => .ForceAndPower
  | .Continuity => .Continuity
  | .PowerSum => .PowerSum

def error.Error.ofAccumulator : MaxAccumulatorSource.error.Error → error.Error
  | .Capacity => .Capacity
  | .Volume cell => .Volume cell
  | .Topology face => .Topology face
  | .Material face => .Material face
  | .Shape field expected actual => .Shape (error.Field.ofAccumulator field) expected actual
  | .Nonfinite field index => .Nonfinite (error.Field.ofAccumulator field) index
  | .Arithmetic stage index => .Arithmetic (error.Stage.ofAccumulator stage) index
  | .Allocation => .Allocation
  | .Tolerance => .Tolerance
  | .Continuity cell amperes => .Continuity cell amperes

def sum.ExactSum.add_for_total (allocate : Bool) (state : sum.ExactSum) (word : U64) (cell : Usize) :
    Result ((core.result.Result Unit error.Error) × sum.ExactSum) := do
  let (status, next) ← MaxAccumulatorSource.sum.ExactSum.add_for_total allocate state.asAccumulator word cell
  let returned := match status with
    | .Ok () => .Ok ()
    | .Err problem => .Err (error.Error.ofAccumulator problem)
  ok (returned, sum.ExactSum.ofAccumulator next)

def sum.ExactSum.exceeds (state : sum.ExactSum) (tolerance : U64) : Result Bool :=
  MaxAccumulatorSource.sum.ExactSum.exceeds state.asAccumulator tolerance

def sum.ExactSum.total (state : sum.ExactSum) : Result (Option U64) :=
  MaxAccumulatorSource.sum.ExactSum.total state.asAccumulator

def sum.ExactSum.clear (state : sum.ExactSum) : Result sum.ExactSum := do
  let cleared ← MaxAccumulatorSource.sum.ExactSum.clear state.asAccumulator
  ok (sum.ExactSum.ofAccumulator cleared)

def sum.ExactSum.words (state : sum.ExactSum) : Result sum.WordExpansion := do
  let expansion ← MaxWordExpansionSource.sum.ExactSum.words state.asExpansionInput
  ok (sum.WordExpansion.ofExpansion expansion)

def sum.WordExpansion.Insts.CoreIterTraitsIteratorIteratorU64.next (state : sum.WordExpansion) :
    Result (Option U64 × sum.WordExpansion) := do
  let (word, next) ← MaxWordExpansionSource.sum.WordExpansion.iterator_next state.asExpansion
  ok (word, sum.WordExpansion.ofExpansion next)

end MaxRescanSource

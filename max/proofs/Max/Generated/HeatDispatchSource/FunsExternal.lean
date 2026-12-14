import Max.Generated.HeatDispatchSource.Types
import Max.Generated.HeatWireSource.Funs
import Max.Arithmetic.CompactBinary64

/-! Public dispatch uses the independently captured enclosure functions.
Measured solving and witness/forest construction are supplied outcomes.
The captured guard compares a binary64 port word with numerical zero. -/

namespace MaxHeatDispatchSource

open Aeneas Aeneas.Std Result Max.CompactBinary64

abbrev HeatResult := MaxHeatWireSource.HeatResult
abbrev SolveResult (α : Type) := core.result.Result α solve.SolveError

structure DispatchOps where
  wire : MaxHeatWireSource.WireOps
  measured : circuit.Circuit → solve.PotentialInputs → solve.SolveOptions →
    Result (SolveResult solve.PotentialSolution)
  zeroWitness : state.CurrentState → Result (HeatResult heat.forest.CheckedWitness)
  portForest : state.CurrentState → Slice U64 → Result (HeatResult heat.forest.PortForest)

def heat.dispatch_nonzero (word : U64) : Result Bool := ok (decide (magnitudeCode word ≠ 0))

abbrev solve.Circuit.solve_potential (ops : DispatchOps) := ops.measured
abbrev heat.forest.witness (ops : DispatchOps) := ops.zeroWitness
abbrev heat.forest.PortForest.new (ops : DispatchOps) := ops.portForest
abbrev heat.enclosure.enclose (ops : DispatchOps) := MaxHeatWireSource.heat.enclosure.enclose ops.wire
abbrev heat.enclosure.enclose_with_ports (ops : DispatchOps) :=
  MaxHeatWireSource.heat.enclosure.enclose_with_ports ops.wire

end MaxHeatDispatchSource

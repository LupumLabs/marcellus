import Max.Generated.HeatWitnessSource.Types
import Max.Generated.HeatWireSource.Funs

/-! The unchecked search supplies owned candidate and scratch vectors.
Captured acceptance supplies the exact original-row check. -/

namespace MaxHeatWitnessSource

open Aeneas Aeneas.Std Result

abbrev HeatResult (α : Type) := core.result.Result α heat.HeatCertificateError
abbrev Sums := alloc.vec.Vec sum.ExactSum

structure WitnessOps where
  wire : MaxHeatWireSource.WireOps
  incidences : circuit.Circuit → Result (HeatResult heat.forest.Incidences)
  forest : circuit.Circuit → heat.forest.Incidences → Result (HeatResult heat.forest.Forest)
  candidate : circuit.Circuit → heat.forest.Forest → Option (Slice U64) →
    Option state.CurrentState → Result (HeatResult (Sums × Sums))

/-- The optional port-only witness runs its own rescan on fresh scratch. -/
def WitnessOps.forPortOnly (ops : WitnessOps) : WitnessOps :=
  { ops with wire := { ops.wire with scanAllocation := ops.wire.portOnlyScanAllocation } }

abbrev heat.forest.Incidences.new (ops : WitnessOps) := ops.incidences
abbrev heat.forest.Forest.new (ops : WitnessOps) := ops.forest

end MaxHeatWitnessSource

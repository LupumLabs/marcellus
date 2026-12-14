import Max.Generated.HeatWireSource.Types
import Max.Generated.HeatEnclosureSource.Funs
import Max.Generated.RescanSource.Funs

/-! Enclosure and rescan calls use their captured kernels. Forest traversal is
a conditional producer. The accepted-witness kernel checks its successful
results before they can enter certificate assembly. -/

namespace MaxHeatWireSource

open Aeneas Aeneas.Std Result
open MaxHeatEnclosureSource (Motion)
open MaxEnclosureArithmeticSource (FloatOps)

abbrev HeatResult (α : Type) := core.result.Result α heat.HeatCertificateError
abbrev Allocation := Usize → Bool

structure WireOps where
  replayAllocation : Allocation
  normAllocation : Allocation
  tightenAllocation : Allocation
  portAllocation : Allocation
  returnAllocation : Allocation
  scanAllocation : Allocation
  portOnlyScanAllocation : Allocation
  float : FloatOps
  motion : Motion
  seeded : heat.forest.PortForest → Result (HeatResult heat.forest.CheckedWitness)
  portOnly : heat.forest.PortForest → Result (HeatResult heat.forest.CheckedWitness)

abbrev heat.forest.PortForest.seeded_witness (ops : WireOps) := ops.seeded
abbrev heat.forest.PortForest.port_only (ops : WireOps) := ops.portOnly

abbrev heat.enclosure.finish_zero_port_certificate (ops : WireOps) :=
  MaxHeatEnclosureSource.heat.enclosure.finish_zero_port_certificate ops.returnAllocation

abbrev heat.enclosure.finish_certificate (ops : WireOps) :=
  MaxHeatEnclosureSource.heat.enclosure.finish_certificate ops.returnAllocation

abbrev heat.enclosure.replay_totals (ops : WireOps) :=
  MaxHeatEnclosureSource.heat.enclosure.replay_totals ops.replayAllocation ops.float ops.motion

abbrev heat.enclosure.flow_energy_upper (ops : WireOps) :=
  MaxHeatEnclosureSource.heat.enclosure.flow_energy_upper ops.portAllocation ops.float

abbrev heat.enclosure.enclose_port_heat (ops : WireOps) :=
  @MaxHeatEnclosureSource.heat.enclosure.enclose_port_heat ops.normAllocation ops.tightenAllocation ops.float

abbrev heat.forest.check_witness (ops : WireOps) :=
  MaxRescanSource.heat.forest.check_witness ops.scanAllocation

end MaxHeatWireSource

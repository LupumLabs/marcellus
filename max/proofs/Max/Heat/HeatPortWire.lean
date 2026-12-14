import Max.Heat.HeatWireCertificate
import Max.Heat.HeatPortCertificate

/-! The captured loaded wrapper feeds the two checked witnesses to the replay
and port-energy folds. The optional call retains the port-only forest outcome. -/

namespace Max.HeatPortWire

open Aeneas Aeneas.Std Result
open MaxHeatWireSource MaxHeatWireSource.heat.forest MaxHeatWireSource.heat.enclosure
open Max.HeatWireKernel Max.HeatWireCertificate Max.HeatCertificate Max.HeatReplay
open Max.HeatPortCertificate
open Max.EnclosureArithmetic (RoundsCorrectly)

set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

noncomputable def optionalFlow (ops : WireOps) (forest : PortForest) : PortProducer := do
  let result ← ops.portOnly forest
  match result with
  | .Err error => ok (.Err error)
  | .Ok flow => ok (.Ok (sums flow))

private theorem optional_corresponds {ops : WireOps} {forest : PortForest}
    {data : ReplayWords}
    (same : ∀ flow, ops.portOnly forest = ok (.Ok flow) → conductance flow.circuit = data.conductance) :
    (closureInstance ops).call_once forest () =
      port_energy ops.portAllocation ops.float data (optionalFlow ops forest) () := by
  rw [port_only_forwarded, port_energy, optionalFlow]
  cases ran : ops.portOnly forest <;> simp [ran]
  rename_i result
  cases outcome : result <;> simp [outcome]
  rename_i flow
  rw [same flow (ran.trans (congrArg ok outcome))]

private theorem selection_corresponds {ops : WireOps} {forest : PortForest} {data : ReplayWords}
    (same : ∀ flow, ops.portOnly forest = ok (.Ok flow) → conductance flow.circuit = data.conductance)
    (replay : heat.enclosure.Bounds) (gap : U64) :
    MaxHeatEnclosureSource.heat.enclosure.enclose_port_heat ops.normAllocation ops.tightenAllocation
        ops.float (closureInstance ops) replay gap forest =
      MaxHeatEnclosureSource.heat.enclosure.enclose_port_heat ops.normAllocation ops.tightenAllocation
        ops.float (BuiltinFnOnce Unit (HeatResult (Option U64))) replay gap
        (port_energy ops.portAllocation ops.float data (optionalFlow ops forest)) := by
  have call := optional_corresponds same
  change enclose_with_ports.closure.Insts.CoreOpsFunctionFnOnceTupleResultOptionU64HeatCertificateError.call_once
    ops forest () = _ at call
  simp only [MaxHeatEnclosureSource.heat.enclosure.enclose_port_heat, BuiltinFnOnce]
  rw [call]

theorem native_loaded_certificate_success {ops : WireOps} {input : solve.PotentialInputs}
    {solution : solve.PotentialSolution} {forest : PortForest} {witness : CheckedWitness}
    (seeded : ops.seeded forest = ok (.Ok witness)) {data : ReplayWords}
    {values : Fin data.faces.length → Int} (same : WireInputs input solution witness data)
    (producer : AcceptedProducer ops ops.scanAllocation witness data values)
    (seededPorts : witness.ports = some data.input.boundary_inflow)
    (optional : ∀ flow, ops.portOnly forest = ok (.Ok flow) →
      conductance flow.circuit = data.conductance ∧ flow.ports = some data.input.boundary_inflow ∧
      ∃ values, AcceptedProducer ops ops.portOnlyScanAllocation flow data values)
    {c : Physical data} {p : Potential data} (model : ModelMatch data ops.motion c p)
    (samePorts : ∀ v : Fin data.potential.length,
      c.portInflow v = Max.Rescan.unitsToAmps (Max.Rescan.portValue (some data.input.boundary_inflow) v.val))
    (rounded : RoundsCorrectly ops.float)
    {certificate : heat.HeatCertificate}
    (ran : enclose_with_ports ops input solution forest = ok (.Ok certificate)) :
    CertificateClaim c p (reported solution) certificate := by
  have checked := producer.checked
  rw [seededPorts] at checked
  have produces : ∀ flow, optionalFlow ops forest = ok (.Ok flow) →
      ∃ values, CheckedFlow data (some data.input.boundary_inflow) flow values := by
    intro flow cameFrom
    rw [optionalFlow] at cameFrom
    cases handoff : ops.portOnly forest <;> simp [handoff] at cameFrom
    rename_i result
    cases accepted : result <;> simp [accepted] at cameFrom
    rename_i source
    obtain ⟨_, ports, values, completed⟩ := optional source (handoff.trans (congrArg ok accepted))
    have checkedOnly := completed.checked
    rw [ports, cameFrom] at checkedOnly
    exact ⟨values, checkedOnly⟩
  rw [loaded_forwarded seeded, replay_forwarded, same.sameFaces, same.sameConductance,
    same.sameInput, same.samePotential] at ran
  simp only [selection_corresponds (fun flow h => (optional flow h).1)] at ran
  change loaded_after_check ops.replayAllocation ops.normAllocation ops.tightenAllocation
    ops.portAllocation ops.returnAllocation ops.float ops.motion data (sums witness)
    (optionalFlow ops forest) (reported solution) = _ at ran
  exact loaded_certificate_success model samePorts checked produces rounded ran

end Max.HeatPortWire

/-- info: 'Max.HeatPortWire.native_loaded_certificate_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.HeatPortWire.native_loaded_certificate_success

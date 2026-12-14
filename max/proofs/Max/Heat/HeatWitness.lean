import Max.Generated.HeatWitnessSource.Funs
import Max.Heat.HeatWireCertificate

/-! Successful forest producers run acceptance on the actual search result,
original graph and prescribed ports. Only the storage and input invariants of
the unchecked search are supplied by the producer contract. -/

namespace Max.HeatWitness

open Aeneas Aeneas.Std Result
open MaxHeatWitnessSource
open MaxHeatWitnessSource.heat.forest (build_witness witness PortForest)
open Max.HeatWireKernel (faces accepted_witness_keeps_scan)
open Max.HeatWireCertificate (AcceptedProducer)
open Max.HeatReplay (ReplayWords)

set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual bind_tc_ok

/-- The certified enclosure receives the two captured producer implementations. -/
noncomputable def WitnessOps.checkedWire (ops : WitnessOps) : MaxHeatWireSource.WireOps :=
  { ops.wire with
    seeded := PortForest.seeded_witness ops
    portOnly := PortForest.port_only ops.forPortOnly }

abbrev accepts (ops : WitnessOps) (c : circuit.Circuit) (ports : Option (Slice U64))
    (witness needs : Sums) :=
  MaxHeatWireSource.heat.forest.accept_witness ops.wire (faces c) ports (.Ok (witness, needs)) =
    ok (.Ok witness)

theorem build_success {ops : WitnessOps} {c : circuit.Circuit} {forest : heat.forest.Forest}
    {ports : Option (Slice U64)} {seeds : Option state.CurrentState} {sums : Sums}
    (ran : build_witness ops c forest ports seeds = ok (.Ok sums)) :
    ∃ needs, ops.candidate c forest ports seeds = ok (.Ok (sums, needs)) ∧
      accepts ops c ports sums needs := by
  simp only [build_witness, MaxHeatWireSource.circuit.Circuit.impl.faces] at ran
  cases proposed : ops.candidate c forest ports seeds <;> simp [proposed] at ran
  rename_i candidate
  obtain ⟨needs, _, rfl, _⟩ := accepted_witness_keeps_scan ran
  exact ⟨needs, rfl, ran⟩

theorem zero_handoff {ops : WitnessOps} {currents : state.CurrentState}
    {returned : heat.forest.CheckedWitness} (ran : witness ops currents = ok (.Ok returned)) :
    returned.circuit = currents.circuit ∧ returned.ports = none ∧
      ∃ incidence forest needs,
        ops.incidences currents.circuit = ok (.Ok incidence) ∧
        ops.forest currents.circuit incidence = ok (.Ok forest) ∧
        ops.candidate currents.circuit forest none (some currents) = ok (.Ok (returned.sums, needs)) ∧
        accepts ops currents.circuit none returned.sums needs := by
  simp only [witness, state.CurrentState.impl.circuit, bind_tc_ok] at ran
  cases incidences : ops.incidences currents.circuit <;> simp [heat.forest.Incidences.new, incidences] at ran
  rename_i incResult
  cases inc : incResult <;> simp [inc] at ran
  rename_i incidence
  cases forest : ops.forest currents.circuit incidence <;> simp [heat.forest.Forest.new, forest] at ran
  rename_i forestResult
  cases loaded : forestResult <;> simp [loaded] at ran
  rename_i tree
  cases built : build_witness ops currents.circuit tree none (some currents) <;> simp [built] at ran
  rename_i sumResult
  cases accepted : sumResult <;> simp [accepted] at ran
  rename_i sums
  subst returned
  obtain ⟨needs, proposed, scanned⟩ := build_success (built.trans (congrArg ok accepted))
  exact ⟨rfl, rfl, incidence, tree, needs, rfl,
    forest.trans (congrArg ok loaded), proposed, scanned⟩

theorem seeded_handoff {ops : WitnessOps} {forest : heat.forest.PortForest}
    {returned : heat.forest.CheckedWitness} (ran : PortForest.seeded_witness ops forest = ok (.Ok returned)) :
    returned.circuit = forest.currents.circuit ∧ returned.ports = some forest.ports ∧
      ∃ needs, ops.candidate forest.currents.circuit forest.forest (some forest.ports) (some forest.currents) =
        ok (.Ok (returned.sums, needs)) ∧
          accepts ops forest.currents.circuit (some forest.ports) returned.sums needs := by
  simp only [PortForest.seeded_witness, state.CurrentState.impl.circuit, bind_tc_ok] at ran
  cases built : build_witness ops forest.currents.circuit forest.forest (some forest.ports)
      (some forest.currents) <;> simp [built] at ran
  rename_i sumResult
  cases accepted : sumResult <;> simp [accepted] at ran
  rename_i sums
  subst returned
  exact ⟨rfl, rfl, build_success (built.trans (congrArg ok accepted))⟩

theorem port_only_handoff {ops : WitnessOps} {forest : heat.forest.PortForest}
    {returned : heat.forest.CheckedWitness} (ran : PortForest.port_only ops forest = ok (.Ok returned)) :
    returned.circuit = forest.currents.circuit ∧ returned.ports = some forest.ports ∧
      ∃ needs, ops.candidate forest.currents.circuit forest.forest (some forest.ports) none =
        ok (.Ok (returned.sums, needs)) ∧
          accepts ops forest.currents.circuit (some forest.ports) returned.sums needs := by
  simp only [PortForest.port_only, state.CurrentState.impl.circuit, bind_tc_ok] at ran
  cases built : build_witness ops forest.currents.circuit forest.forest (some forest.ports) none <;>
    simp [built] at ran
  rename_i sumResult
  cases accepted : sumResult <;> simp [accepted] at ran
  rename_i sums
  subst returned
  exact ⟨rfl, rfl, build_success (built.trans (congrArg ok accepted))⟩

/-- Representation of a successful candidate for this particular circuit,
prepared forest, port slice and seed state. The rescan establishes finite
face totals and feasibility. -/
def CandidateStorage (ops : WitnessOps) (data : ReplayWords) (c : circuit.Circuit)
    (forest : heat.forest.Forest) (ports : Option (Slice U64)) (seeds : Option state.CurrentState) : Prop :=
  ∀ offered scratch, ops.candidate c forest ports seeds = ok (.Ok (offered, scratch)) →
    ∃ (values : Fin data.faces.length → Int) (initial : Max.Rescan.CellValues),
      Max.Rescan.FacesShaped data.faces (alloc.vec.Vec.deref offered) data.potential.length values ∧
      Max.Rescan.RowsRepresent (alloc.vec.Vec.deref scratch) data.potential.length initial

/-- Storage on the zero-port path uses the forest obtained from the measured
circuit and the exact candidate call made by the captured producer. -/
def ZeroCandidateStorage (ops : WitnessOps) (data : ReplayWords) (currents : state.CurrentState) : Prop :=
  ∀ incidence forest,
    ops.incidences currents.circuit = ok (.Ok incidence) →
    ops.forest currents.circuit incidence = ok (.Ok forest) →
    CandidateStorage ops data currents.circuit forest none (some currents)

private theorem producer_of_handoff {ops : WitnessOps} {wire : MaxHeatWireSource.WireOps}
    {data : ReplayWords}
    {checked : heat.forest.CheckedWitness} (same : faces checked.circuit = data.faces)
    {forest : heat.forest.Forest} {seeds : Option state.CurrentState} {scratch : Sums}
    (storage : CandidateStorage ops data checked.circuit forest checked.ports seeds)
    (validPorts : Max.Rescan.ValidPorts data.potential.length checked.ports)
    (proposal : ops.candidate checked.circuit forest checked.ports seeds = ok (.Ok (checked.sums, scratch)))
    (accepted : accepts ops checked.circuit checked.ports checked.sums scratch) :
    ∃ values, AcceptedProducer wire ops.wire.scanAllocation checked data values := by
  obtain ⟨values, initial, shaped, scratchRows⟩ := storage checked.sums scratch proposal
  exact ⟨values, same, shaped, validPorts, scratch, initial, scratchRows, accepted⟩

theorem zero_producer {ops : WitnessOps} {data : ReplayWords} {currents : state.CurrentState}
    (storage : ZeroCandidateStorage ops data currents) (same : faces currents.circuit = data.faces)
    {checked : heat.forest.CheckedWitness} (ran : witness ops currents = ok (.Ok checked)) :
    checked.circuit = currents.circuit ∧ checked.ports = none ∧
      ∃ values, AcceptedProducer (WitnessOps.checkedWire ops) ops.wire.scanAllocation checked data values := by
  obtain ⟨original, ports, incidence, forest, scratch, incident, prepared, proposed, accepted⟩ :=
    zero_handoff ran
  refine ⟨original, ports, ?_⟩
  apply producer_of_handoff (ops := ops) (by rw [original, same])
    (forest := forest) (seeds := some currents) (scratch := scratch)
  · simpa [original, ports] using storage incidence forest incident prepared
  · simp [ports, Max.Rescan.ValidPorts]
  · simpa [original, ports] using proposed
  · simpa [original, ports] using accepted

theorem seeded_producer {ops : WitnessOps} {data : ReplayWords} {forest : heat.forest.PortForest}
    (storage : CandidateStorage ops data forest.currents.circuit forest.forest (some forest.ports)
      (some forest.currents))
    (validPorts : Max.Rescan.ValidPorts data.potential.length (some forest.ports))
    (same : faces forest.currents.circuit = data.faces)
    {checked : heat.forest.CheckedWitness} (ran : (WitnessOps.checkedWire ops).seeded forest = ok (.Ok checked)) :
    checked.circuit = forest.currents.circuit ∧ checked.ports = some forest.ports ∧
      ∃ values, AcceptedProducer (WitnessOps.checkedWire ops) ops.wire.scanAllocation checked data values := by
  obtain ⟨original, ports, scratch, proposed, accepted⟩ := seeded_handoff ran
  refine ⟨original, ports, ?_⟩
  apply producer_of_handoff (ops := ops) (by rw [original, same])
    (forest := forest.forest) (seeds := some forest.currents) (scratch := scratch)
  · simpa [original, ports] using storage
  · simpa only [ports] using validPorts
  · simpa [original, ports] using proposed
  · simpa [original, ports] using accepted

theorem port_only_producer {ops : WitnessOps} {data : ReplayWords} {forest : heat.forest.PortForest}
    (storage : CandidateStorage ops data forest.currents.circuit forest.forest (some forest.ports) none)
    (validPorts : Max.Rescan.ValidPorts data.potential.length (some forest.ports))
    (same : faces forest.currents.circuit = data.faces)
    {checked : heat.forest.CheckedWitness} (ran : (WitnessOps.checkedWire ops).portOnly forest = ok (.Ok checked)) :
    checked.circuit = forest.currents.circuit ∧ checked.ports = some forest.ports ∧
      ∃ values, AcceptedProducer (WitnessOps.checkedWire ops) ops.wire.portOnlyScanAllocation
        checked data values := by
  obtain ⟨original, ports, scratch, proposed, accepted⟩ := port_only_handoff (ops := ops.forPortOnly) ran
  refine ⟨original, ports, ?_⟩
  apply producer_of_handoff (ops := ops.forPortOnly) (by rw [original, same])
    (forest := forest.forest) (seeds := none) (scratch := scratch)
  · simpa only [CandidateStorage, WitnessOps.forPortOnly, original, ports] using storage
  · simpa only [ports] using validPorts
  · simpa [original, ports] using proposed
  · simpa [original, ports] using accepted

end Max.HeatWitness

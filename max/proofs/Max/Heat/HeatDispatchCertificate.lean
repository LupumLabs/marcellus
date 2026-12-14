import Max.Heat.HeatDispatch
import Max.Heat.HeatWireCertificate

/-! A successful public certificate carries the bounds proved for the
particular measured solution returned by that call. -/

namespace Max.HeatDispatch

open Aeneas Aeneas.Std Result MaxHeatDispatchSource Max.CompactBinary64
open MaxHeatDispatchSource.heat.Circuit
  (certify_zero_port_heat solve_potential_with_heat_certificate solve_potential_with_port_heat_certificate)
open MaxHeatDispatchSource.heat (HeatCheckedSolution)
open MaxHeatDispatchSource.heat.forest (CheckedWitness PortForest)
open MaxHeatDispatchSource.solve (PotentialInputs PotentialSolution SolveOptions)
open Max.HeatWireCertificate
open Max.HeatWireKernel (faces conductance potential replayInput reported)
open Max.HeatReplay (ReplayWords)
open Max.HeatCertificate (Physical Potential ModelMatch CertificateClaim)
open Max.EnclosureArithmetic (RoundsCorrectly)

set_option autoImplicit false
set_option maxHeartbeats 1900000

/-- The potential solve, supplied as a measured outcome, preserves the
input circuit in its accepted current state. The exact replay slices
are those of the input and this measured solution, including one finite
prescribed port word per original cell. -/
structure DispatchWords (circuit : circuit.Circuit) (input : PotentialInputs)
    (solution : PotentialSolution) (data : ReplayWords) : Prop where
  solutionCircuit : solution.accounting.currents.circuit = circuit
  originalFaces : faces circuit = data.faces
  originalConductance : conductance circuit = data.conductance
  originalInput : input = data.input
  originalPorts : Max.Rescan.ValidPorts data.potential.length (some input.boundary_inflow)
  measuredPotential : potential solution = data.potential

def PhysicalPorts (input : PotentialInputs) {data : ReplayWords} (c : Physical data) : Prop :=
  ∀ cell : Fin data.potential.length,
    c.portInflow cell = Max.Rescan.unitsToAmps
      (Max.Rescan.portValue (some input.boundary_inflow) cell.val)

/-- A successful zero-port witness producer must have run the acceptance
kernel for the same circuit and witness, with no prescribed inflow. -/
def ZeroProducer (ops : DispatchOps) (solution : PotentialSolution) (data : ReplayWords) : Prop :=
  ∀ witness : CheckedWitness, ops.zeroWitness solution.accounting.currents = ok (.Ok witness) →
    witness.circuit = solution.accounting.currents.circuit ∧ witness.ports = none ∧
      ∃ values, AcceptedProducer ops.wire ops.wire.scanAllocation witness data values

/-- Successful forest preparation keeps the original currents and ports.
Each successful witness producer on that forest supplies a captured
acceptance run for the returned witness. -/
structure LoadedProducers (ops : DispatchOps) (input : PotentialInputs)
    (solution : PotentialSolution) (data : ReplayWords) : Prop where
  forest : ∀ forest : PortForest,
    ops.portForest solution.accounting.currents input.boundary_inflow = ok (.Ok forest) →
      forest.currents = solution.accounting.currents ∧ forest.ports = input.boundary_inflow
  seeded : ∀ (forest : PortForest) (witness : CheckedWitness),
    ops.portForest solution.accounting.currents input.boundary_inflow = ok (.Ok forest) →
    ops.wire.seeded forest = ok (.Ok witness) →
      witness.circuit = forest.currents.circuit ∧ witness.ports = some forest.ports ∧
        ∃ values, AcceptedProducer ops.wire ops.wire.scanAllocation witness data values
  portOnly : ∀ (forest : PortForest) (flow : CheckedWitness),
    ops.portForest solution.accounting.currents input.boundary_inflow = ok (.Ok forest) →
    ops.wire.portOnly forest = ok (.Ok flow) →
      flow.circuit = forest.currents.circuit ∧ flow.ports = some forest.ports ∧
        ∃ values, AcceptedProducer ops.wire ops.wire.portOnlyScanAllocation flow data values

theorem wire_inputs {circuit : circuit.Circuit} {input : PotentialInputs}
    {solution : PotentialSolution} {data : ReplayWords} {witness : CheckedWitness}
    (words : DispatchWords circuit input solution data)
    (same : witness.circuit = solution.accounting.currents.circuit)
    (samePorts : witness.ports.getD input.boundary_inflow = input.boundary_inflow) :
    WireInputs input solution witness data := by
  have device := same.trans words.solutionCircuit
  refine ⟨?_, ?_, ?_, words.measuredPotential⟩
  · rw [device]
    exact words.originalFaces
  · rw [device]
    exact words.originalConductance
  · unfold replayInput
    rw [samePorts]
    have identity : { input with boundary_inflow := input.boundary_inflow } = input := by
      cases input
      rfl
    exact identity.trans words.originalInput

private theorem zero_ports_in_amps {input : PotentialInputs} {data : ReplayWords}
    {c : Physical data} (ports : PhysicalPorts input c) (zero : AllZeroPorts input.boundary_inflow) :
    ∀ cell : Fin data.potential.length, c.portInflow cell = 0 := by
  intro cell
  have value : Max.Rescan.portValue (some input.boundary_inflow) cell.val = 0 := by
    change (input.boundary_inflow.val[cell.val]?.map valueUnits).getD 0 = 0
    by_cases bound : cell.val < input.boundary_inflow.length
    · simpa only [List.getElem?_eq_getElem bound, Option.map_some, Option.getD_some] using
        zero ⟨cell.val, bound⟩
    · simp only [List.getElem?_eq_none (Nat.le_of_not_gt bound), Option.map_none, Option.getD_none]
  simpa [value, Max.Rescan.unitsToAmps] using ports cell

theorem zero_certificate_from_dispatch {ops : DispatchOps} {circuit : circuit.Circuit}
    {input : PotentialInputs} {solution : PotentialSolution} {data : ReplayWords}
    {c : Physical data} {p : Potential data} {certificate : heat.HeatCertificate}
    (words : DispatchWords circuit input solution data)
    (producer : ZeroProducer ops solution data) (model : ModelMatch data ops.wire.motion c p)
    (ports : PhysicalPorts input c) (allZero : AllZeroPorts input.boundary_inflow)
    (rounded : RoundsCorrectly ops.wire.float)
    (certified : certify_zero_port_heat ops circuit input solution = ok (.Ok certificate)) :
    CertificateClaim c p (reported solution) certificate := by
  rw [certify_zero_port_heat_execution] at certified
  cases produced : ops.zeroWitness solution.accounting.currents with
  | div | fail => simp [produced] at certified
  | ok result =>
    cases result with
    | Err error => simp [produced] at certified
    | Ok witness =>
      obtain ⟨sameCircuit, noPorts, values, verified⟩ := producer witness produced
      have same := wire_inputs words sameCircuit (by simp [noPorts])
      exact native_zero_certificate_success same verified noPorts model
        (zero_ports_in_amps ports allZero) rounded (by simpa [produced] using certified)

theorem returned_seeded_witness {ops : DispatchOps} {input : PotentialInputs}
    {solution : PotentialSolution} {forest : PortForest} {certificate : heat.HeatCertificate}
    (ran : MaxHeatWireSource.heat.enclosure.enclose_with_ports ops.wire input solution forest =
      ok (.Ok certificate)) :
    ∃ witness : CheckedWitness, ops.wire.seeded forest = ok (.Ok witness) := by
  unfold MaxHeatWireSource.heat.enclosure.enclose_with_ports
    MaxHeatWireSource.heat.forest.PortForest.seeded_witness at ran
  cases produced : ops.wire.seeded forest with
  | div | fail => simp [produced] at ran
  | ok result =>
    cases result with
    | Err error =>
      simp [produced, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at ran
    | Ok witness => exact ⟨witness, rfl⟩

/-- A public zero-port success contains the returned measured solution and
certifies its exact replay, steady heat, gap and signed reporting error. -/
theorem public_zero_certificate_success {ops : DispatchOps} {circuit : circuit.Circuit}
    {input : PotentialInputs} {options : SolveOptions} {out : HeatCheckedSolution}
    {certificate : heat.HeatCertificate} {data : ReplayWords} {c : Physical data} {p : Potential data}
    (ran : solve_potential_with_heat_certificate ops circuit input options = ok (.Ok out))
    (returned : out.certificate = .Ok certificate)
    (words : DispatchWords circuit input out.solution data)
    (producer : ZeroProducer ops out.solution data) (model : ModelMatch data ops.wire.motion c p)
    (ports : PhysicalPorts input c) (rounded : RoundsCorrectly ops.wire.float) :
    ops.measured circuit input options = ok (.Ok out.solution) ∧
      CertificateClaim c p (reported out.solution) certificate := by
  obtain ⟨measured, first, scan, dispatch⟩ := zero_dispatch_outcome ran
  refine ⟨measured, ?_⟩
  cases first with
  | none =>
    rw [returned] at dispatch
    exact zero_certificate_from_dispatch words producer model ports (fun cell => scan cell (Nat.zero_le _))
      rounded dispatch
  | some index =>
    rw [returned] at dispatch
    cases dispatch

end Max.HeatDispatch

/-- info: 'Max.HeatDispatch.public_zero_certificate_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.HeatDispatch.public_zero_certificate_success

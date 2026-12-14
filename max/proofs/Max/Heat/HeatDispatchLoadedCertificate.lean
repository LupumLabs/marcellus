import Max.Heat.HeatDispatchCertificate
import Max.Heat.HeatPortWire

/-! The successful loaded public API preserves the measured solution and
uses the accepted witnesses returned for its captured forest. -/

namespace Max.HeatDispatch

open Aeneas Aeneas.Std Result MaxHeatDispatchSource
open MaxHeatDispatchSource.heat.Circuit (solve_potential_with_port_heat_certificate)
open MaxHeatDispatchSource.heat (HeatCheckedSolution)
open MaxHeatDispatchSource.heat.forest (CheckedWitness PortForest)
open MaxHeatDispatchSource.solve (PotentialInputs PotentialSolution SolveOptions)
open Max.HeatWireCertificate
open Max.HeatWireKernel (conductance reported)
open Max.HeatReplay (ReplayWords)
open Max.HeatCertificate (Physical Potential ModelMatch CertificateClaim)
open Max.EnclosureArithmetic (RoundsCorrectly)

set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem loaded_certificate_from_dispatch {ops : DispatchOps} {circuit : circuit.Circuit}
    {input : PotentialInputs} {solution : PotentialSolution} {data : ReplayWords}
    {c : Physical data} {p : Potential data} {forest : PortForest} {certificate : heat.HeatCertificate}
    (words : DispatchWords circuit input solution data)
    (producer : LoadedProducers ops input solution data) (model : ModelMatch data ops.wire.motion c p)
    (ports : PhysicalPorts input c) (rounded : RoundsCorrectly ops.wire.float)
    (built : ops.portForest solution.accounting.currents input.boundary_inflow = ok (.Ok forest))
    (certified : MaxHeatWireSource.heat.enclosure.enclose_with_ports ops.wire input solution forest =
      ok (.Ok certificate)) :
    CertificateClaim c p (reported solution) certificate := by
  obtain ⟨forestCurrent, forestPorts⟩ := producer.forest forest built
  obtain ⟨witness, seedRun⟩ := returned_seeded_witness certified
  obtain ⟨seedCircuit, seedPorts, values, accepted⟩ := producer.seeded forest witness built seedRun
  have witnessPorts : witness.ports = some input.boundary_inflow := by rwa [forestPorts] at seedPorts
  have same := wire_inputs words (seedCircuit.trans (congrArg (fun s : state.CurrentState => s.circuit)
    forestCurrent)) (by simp [witnessPorts])
  have seedLoad : witness.ports = some data.input.boundary_inflow := by
    simpa only [words.originalInput] using witnessPorts
  have portEvidence (flow : CheckedWitness) (reportedFlow : ops.wire.portOnly forest = ok (.Ok flow)) :
      conductance flow.circuit = data.conductance ∧ flow.ports = some data.input.boundary_inflow ∧
      ∃ portValues, AcceptedProducer ops.wire ops.wire.portOnlyScanAllocation flow data portValues := by
    obtain ⟨flowCircuit, flowPorts, portValues, acceptedFlow⟩ := producer.portOnly forest flow built reportedFlow
    refine ⟨?_, ?_, portValues, acceptedFlow⟩
    · rw [flowCircuit, forestCurrent, words.solutionCircuit]
      exact words.originalConductance
    · rwa [forestPorts, words.originalInput] at flowPorts
  have portModel : PhysicalPorts data.input c := by simpa only [words.originalInput] using ports
  exact Max.HeatPortWire.native_loaded_certificate_success seedRun same accepted seedLoad portEvidence
    model portModel rounded certified

/-- The public port API uses the zero theorem for an all-zero scan and
the signed/norm theorem for the captured loaded branch. Both conclusions
refer to the measured solution and certificate in the returned object. -/
theorem public_port_certificate_success {ops : DispatchOps} {circuit : circuit.Circuit}
    {input : PotentialInputs} {options : SolveOptions} {out : HeatCheckedSolution}
    {certificate : heat.HeatCertificate} {data : ReplayWords} {c : Physical data} {p : Potential data}
    (ran : solve_potential_with_port_heat_certificate ops circuit input options = ok (.Ok out))
    (returned : out.certificate = .Ok certificate)
    (words : DispatchWords circuit input out.solution data)
    (zeroProducer : ZeroProducer ops out.solution data)
    (loaded : LoadedProducers ops input out.solution data) (model : ModelMatch data ops.wire.motion c p)
    (ports : PhysicalPorts input c) (rounded : RoundsCorrectly ops.wire.float) :
    ops.measured circuit input options = ok (.Ok out.solution) ∧
      CertificateClaim c p (reported out.solution) certificate := by
  obtain ⟨measured, first, scan, dispatch⟩ := port_dispatch_outcome ran
  refine ⟨measured, ?_⟩
  cases first with
  | none =>
    rw [returned] at dispatch
    exact zero_certificate_from_dispatch words zeroProducer model ports
      (fun cell => scan cell (Nat.zero_le _)) rounded dispatch
  | some index =>
    obtain ⟨built, forestRun, enclosed⟩ := dispatch
    cases built with
    | Err error =>
      rw [returned] at enclosed
      cases enclosed
    | Ok forest =>
      rw [returned] at enclosed
      exact loaded_certificate_from_dispatch words loaded model ports rounded forestRun enclosed

end Max.HeatDispatch

/-- info: 'Max.HeatDispatch.public_port_certificate_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.HeatDispatch.public_port_certificate_success

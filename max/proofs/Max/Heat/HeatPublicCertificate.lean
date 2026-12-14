import Max.Heat.HeatDispatchLoadedCertificate
import Max.Heat.HeatWitness

/-! Public heat success for adapted executions after measured solver acceptance.
The motion input supplies the native evaluator's words. The proof assumes
nearest rounding for finite products and quotients. The captured witness
producers check the original rows before certificate assembly. -/

namespace Max.HeatPublicCertificate

open Aeneas Aeneas.Std Result
open MaxHeatDispatchSource
open MaxHeatDispatchSource.heat (HeatCertificate HeatCheckedSolution)
open MaxHeatDispatchSource.heat.Circuit
  (solve_potential_with_heat_certificate solve_potential_with_port_heat_certificate)
open MaxHeatDispatchSource.heat.forest (PortForest)
open MaxHeatDispatchSource.solve (PotentialInputs PotentialSolution SolveOptions)
open MaxHeatWitnessSource (WitnessOps)
open Max.HeatWitness (CandidateStorage ZeroCandidateStorage)
open Max.HeatDispatch
open Max.HeatWireKernel (faces reported)
open Max.HeatReplay (ReplayWords)
open Max.HeatCertificate (Physical Potential ModelMatch CertificateClaim)
open Max.EnclosureArithmetic (RoundsCorrectly)

set_option autoImplicit false
set_option maxHeartbeats 1200000

abbrev MeasuredSolve := circuit.Circuit → PotentialInputs → SolveOptions →
  Result (SolveResult PotentialSolution)

abbrev ForestPreparation := state.CurrentState → Slice U64 → Result (HeatResult PortForest)

/-- Forest preparation retains the inputs needed by the captured seeded
and port-only witness producers. -/
def PreservesForestInputs (prepare : ForestPreparation) : Prop :=
  ∀ currents ports forest, prepare currents ports = ok (.Ok forest) →
    forest.currents = currents ∧ forest.ports = ports

/-- Storage for either successful raw candidate on the prepared forest,
using the original measured circuit and ports in both modes. -/
def LoadedCandidateStorage (search : WitnessOps) (prepare : ForestPreparation) (data : ReplayWords)
    (input : PotentialInputs) (solution : PotentialSolution) : Prop :=
  ∀ forest, prepare solution.accounting.currents input.boundary_inflow = ok (.Ok forest) →
    CandidateStorage search data solution.accounting.currents.circuit forest.forest
      (some input.boundary_inflow) (some solution.accounting.currents) ∧
    CandidateStorage search data solution.accounting.currents.circuit forest.forest
      (some input.boundary_inflow) none

noncomputable def dispatchOps (search : WitnessOps) (measured : MeasuredSolve)
    (prepare : ForestPreparation) : DispatchOps where
  wire := Max.HeatWitness.WitnessOps.checkedWire search
  measured := measured
  zeroWitness := MaxHeatWitnessSource.heat.forest.witness search
  portForest := prepare

private theorem zero_witness_input {search : WitnessOps} {measured : MeasuredSolve}
    {prepare : ForestPreparation} {circuit : circuit.Circuit} {input : PotentialInputs}
    {solution : PotentialSolution} {data : ReplayWords}
    (words : DispatchWords circuit input solution data)
    (storage : ZeroCandidateStorage search data solution.accounting.currents) :
    ZeroProducer (dispatchOps search measured prepare) solution data := by
  intro witness ran
  apply Max.HeatWitness.zero_producer storage _ ran
  rw [words.solutionCircuit]
  exact words.originalFaces

private theorem loaded_witness_inputs {search : WitnessOps} {measured : MeasuredSolve}
    {prepare : ForestPreparation} {circuit : circuit.Circuit} {input : PotentialInputs}
    {solution : PotentialSolution} {data : ReplayWords}
    (words : DispatchWords circuit input solution data)
    (storage : LoadedCandidateStorage search prepare data input solution)
    (prepared : PreservesForestInputs prepare) :
    LoadedProducers (dispatchOps search measured prepare) input solution data := by
  refine ⟨fun forest built => prepared _ _ forest built, ?_, ?_⟩
  · intro forest seeded built ran
    have identity := prepared _ _ forest built
    refine Max.HeatWitness.seeded_producer ?_ ?_ ?_ ran
    · simpa only [identity.1, identity.2] using (storage forest built).1
    · simpa only [identity.2] using words.originalPorts
    · rw [identity.1, words.solutionCircuit]
      exact words.originalFaces
  · intro forest flow built ran
    have identity := prepared _ _ forest built
    refine Max.HeatWitness.port_only_producer ?_ ?_ ?_ ran
    · simpa only [identity.1, identity.2] using (storage forest built).2
    · simpa only [identity.2] using words.originalPorts
    · rw [identity.1, words.solutionCircuit]
      exact words.originalFaces

/-- A successful adapted execution of the zero-port API certifies the returned
measured solution on the exact represented circuit. -/
theorem public_zero_from_candidate_success {search : WitnessOps} {measured : MeasuredSolve}
    {prepare : ForestPreparation} {circuit : circuit.Circuit} {input : PotentialInputs}
    {options : SolveOptions} {out : HeatCheckedSolution} {certificate : HeatCertificate}
    {data : ReplayWords} {c : Physical data} {p : Potential data}
    (ran : solve_potential_with_heat_certificate (dispatchOps search measured prepare)
      circuit input options = ok (.Ok out))
    (returned : out.certificate = .Ok certificate)
    (words : DispatchWords circuit input out.solution data)
    (storage : ZeroCandidateStorage search data out.solution.accounting.currents)
    (model : ModelMatch data search.wire.motion c p)
    (ports : PhysicalPorts input c) (rounded : RoundsCorrectly search.wire.float) :
    measured circuit input options = ok (.Ok out.solution) ∧
      CertificateClaim c p (reported out.solution) certificate := by
  exact public_zero_certificate_success ran returned words (zero_witness_input words storage)
    model ports rounded

/-- A successful adapted ideal-port execution certifies the returned solution
on either dispatch path. The storage premises cover all candidate modes,
including those the execution skips. The loaded path can fall back to the
resistance norm when its independent optional rescan refuses an allocation. -/
theorem public_port_from_candidate_success {search : WitnessOps} {measured : MeasuredSolve}
    {prepare : ForestPreparation} {circuit : circuit.Circuit} {input : PotentialInputs}
    {options : SolveOptions} {out : HeatCheckedSolution} {certificate : HeatCertificate}
    {data : ReplayWords} {c : Physical data} {p : Potential data}
    (ran : solve_potential_with_port_heat_certificate (dispatchOps search measured prepare)
      circuit input options = ok (.Ok out))
    (returned : out.certificate = .Ok certificate)
    (words : DispatchWords circuit input out.solution data) (prepared : PreservesForestInputs prepare)
    (zeroStorage : ZeroCandidateStorage search data out.solution.accounting.currents)
    (loadedStorage : LoadedCandidateStorage search prepare data input out.solution)
    (model : ModelMatch data search.wire.motion c p)
    (ports : PhysicalPorts input c) (rounded : RoundsCorrectly search.wire.float) :
    measured circuit input options = ok (.Ok out.solution) ∧
      CertificateClaim c p (reported out.solution) certificate := by
  exact public_port_certificate_success ran returned words (zero_witness_input words zeroStorage)
    (loaded_witness_inputs words loadedStorage prepared) model ports rounded

end Max.HeatPublicCertificate

/-- info: 'Max.HeatPublicCertificate.public_zero_from_candidate_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeatPublicCertificate.public_zero_from_candidate_success

/-- info: 'Max.HeatPublicCertificate.public_port_from_candidate_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeatPublicCertificate.public_port_from_candidate_success

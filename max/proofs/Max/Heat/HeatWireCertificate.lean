import Max.Heat.HeatWireKernel
import Max.Heat.HeatCertificate

/-! A native zero-port success uses the original rescan, then the actual
solution and witness fields in the certified replay and export kernels. -/

namespace Max.HeatWireCertificate

open Aeneas Aeneas.Std Result
open MaxHeatWireSource MaxHeatWireSource.heat.forest MaxHeatWireSource.heat.enclosure
open Max.HeatCertificate Max.HeatReplay Max.HeatWireKernel
open Max.EnclosureArithmetic (RoundsCorrectly)

set_option maxHeartbeats 1600000

structure WireInputs (input : solve.PotentialInputs) (solution : solve.PotentialSolution)
    (witness : CheckedWitness) (data : ReplayWords) : Prop where
  sameFaces : faces witness.circuit = data.faces
  sameConductance : conductance witness.circuit = data.conductance
  sameInput : replayInput input witness = data.input
  samePotential : potential solution = data.potential

/-- A successful producer ran the captured acceptance kernel with this call's
scratch, candidate and configured scan policy. Successful acceptance yields the
same circuit, ports and vector used in the remaining certificate steps. -/
structure AcceptedProducer (ops : WireOps) (scanAllocation : Allocation)
    (witness : CheckedWitness) (data : ReplayWords) (values : Fin data.faces.length → Int) : Prop where
  oldFaces : faces witness.circuit = data.faces
  shaped : Max.Rescan.FacesShaped data.faces (sums witness) data.potential.length values
  validPorts : Max.Rescan.ValidPorts data.potential.length witness.ports
  minted : ∃ before : alloc.vec.Vec sum.ExactSum, ∃ initial,
    Max.Rescan.RowsRepresent (alloc.vec.Vec.deref before) data.potential.length initial ∧
      accept_witness { ops with scanAllocation } (faces witness.circuit) witness.ports
        (.Ok (witness.sums, before)) =
        ok (.Ok witness.sums)

theorem AcceptedProducer.checked {ops : WireOps} {scanAllocation : Allocation}
    {witness : CheckedWitness} {data : ReplayWords} {values : Fin data.faces.length → Int}
    (producer : AcceptedProducer ops scanAllocation witness data values) :
    CheckedFlow data witness.ports (sums witness) values := by
  obtain ⟨before, initial, rows, ran⟩ := producer.minted
  obtain ⟨received, after, same, accepted⟩ := accepted_witness_keeps_scan ran
  have identical : before = received := by simpa using same
  subst received
  rw [producer.oldFaces] at accepted
  have represented := Max.Rescan.check_witness_success_admits_faces scanAllocation data.faces
    (sums witness) (alloc.vec.Vec.deref before) after data.potential.length values producer.shaped
    witness.ports producer.validPorts initial rows accepted
  exact ⟨represented, producer.validPorts, scanAllocation, alloc.vec.Vec.deref before,
    after, initial, rows, accepted⟩

theorem native_zero_certificate_success {ops : WireOps} {input : solve.PotentialInputs}
    {solution : solve.PotentialSolution} {witness : CheckedWitness} {data : ReplayWords}
    {values : Fin data.faces.length → Int} (same : WireInputs input solution witness data)
    (producer : AcceptedProducer ops ops.scanAllocation witness data values)
    (zeroWitness : witness.ports = none)
    {c : Physical data} {p : Potential data} (model : ModelMatch data ops.motion c p)
    (zeroPorts : ∀ v, c.portInflow v = 0) (rounded : RoundsCorrectly ops.float)
    {certificate : heat.HeatCertificate}
    (ran : enclose ops input solution witness = ok (.Ok certificate)) :
    CertificateClaim c p (reported solution) certificate := by
  have checked := producer.checked
  rw [zeroWitness] at checked
  rw [zero_forwarded, replay_forwarded, same.sameFaces, same.sameConductance,
    same.sameInput, same.samePotential] at ran
  apply zero_certificate_success (replayAllocation := ops.replayAllocation)
    (returnAllocation := ops.returnAllocation) model zeroPorts checked rounded
  unfold zero_after_check
  cases folded : MaxHeatEnclosureSource.heat.enclosure.replay_totals ops.replayAllocation
      ops.float ops.motion data.faces data.conductance data.input data.potential (sums witness) <;>
    simp [folded] at ran ⊢
  rename_i outcome
  cases returned : outcome <;> simp [returned] at ran ⊢
  rename_i total
  cases total
  exact ran

end Max.HeatWireCertificate

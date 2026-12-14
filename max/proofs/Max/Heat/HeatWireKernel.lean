import Max.Generated.HeatWireSource.Funs

/-! Captured success-path forwarding from the checked witness and accepted
measured solution to the shared folds and final certificate constructors. -/

namespace Max.HeatWireKernel

open Aeneas Aeneas.Std Result MaxHeatWireSource
open MaxHeatWireSource.heat.forest (accept_witness CheckedWitness PortForest)
open MaxHeatWireSource.heat.enclosure (enclose_replay enclose enclose_with_ports)

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual bind_tc_ok

abbrev closureInstance :=
  heat.enclosure.enclose_with_ports.closure.Insts.CoreOpsFunctionFnOnceTupleResultOptionU64HeatCertificateError

abbrev faces (circuit : circuit.Circuit) := alloc.vec.Vec.deref circuit.faces
abbrev conductance (circuit : circuit.Circuit) := alloc.vec.Vec.deref circuit.conductance
abbrev potential (solution : solve.PotentialSolution) := alloc.vec.Vec.deref solution.potential
abbrev sums (witness : CheckedWitness) := alloc.vec.Vec.deref witness.sums
abbrev reported (solution : solve.PotentialSolution) := solution.accounting.currents.power.ohmic

def replayInput (input : solve.PotentialInputs) (witness : CheckedWitness) : solve.PotentialInputs :=
  { input with boundary_inflow := witness.ports.getD input.boundary_inflow }

theorem accepted_witness_keeps_scan {ops : WireOps} {original : Slice circuit.Face}
    {ports : Option (Slice U64)} {candidate : HeatResult (alloc.vec.Vec sum.ExactSum × alloc.vec.Vec sum.ExactSum)}
    {accepted : alloc.vec.Vec sum.ExactSum}
    (ran : accept_witness ops original ports candidate = ok (.Ok accepted)) :
    ∃ needs final, candidate = .Ok (accepted, needs) ∧
      MaxRescanSource.heat.forest.check_witness ops.scanAllocation original
        (alloc.vec.Vec.deref accepted) ports (alloc.vec.Vec.deref needs) = ok (.Ok (), final) := by
  cases candidate with
  | Err error => simp [accept_witness] at ran
  | Ok result =>
    obtain ⟨witness, needs⟩ := result
    let rescan (rows : Slice sum.ExactSum) : Result (HeatResult (alloc.vec.Vec sum.ExactSum)) := do
      let (code, _) ← heat.forest.check_witness ops original (alloc.vec.Vec.deref witness) ports rows
      let next ← core.result.Result.Insts.CoreOpsTry.branch code
      match next with
      | core.ops.control_flow.ControlFlow.Continue _ => ok (.Ok witness)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec sum.ExactSum) (core.convert.FromSame heat.HeatCertificateError) residual
    change rescan (alloc.vec.Vec.deref needs) = _ at ran
    simp only [rescan, heat.forest.check_witness] at ran
    cases tested : MaxRescanSource.heat.forest.check_witness ops.scanAllocation original
        (alloc.vec.Vec.deref witness) ports (alloc.vec.Vec.deref needs) <;> simp [tested] at ran
    rename_i outcome
    obtain ⟨status, final⟩ := outcome
    cases status with
    | Err error => simp at ran
    | Ok units =>
      cases units
      simp at ran
      subst accepted
      exact ⟨needs, final, rfl, tested⟩

theorem replay_forwarded (ops : WireOps) (input : solve.PotentialInputs)
    (solution : solve.PotentialSolution) (witness : CheckedWitness) :
    enclose_replay ops input solution witness =
      MaxHeatEnclosureSource.heat.enclosure.replay_totals ops.replayAllocation ops.float ops.motion
        (faces witness.circuit) (conductance witness.circuit) (replayInput input witness)
        (potential solution) (sums witness) := by
  rfl

theorem zero_forwarded (ops : WireOps) (input : solve.PotentialInputs)
    (solution : solve.PotentialSolution) (witness : CheckedWitness) :
    enclose ops input solution witness =
      (do
        let outcome ← enclose_replay ops input solution witness
        match outcome with
          | .Ok (replay, gap) =>
            MaxHeatEnclosureSource.heat.enclosure.finish_zero_port_certificate ops.returnAllocation
              replay gap (reported solution)
          | .Err error => ok (.Err error)) := by
  simp only [enclose]
  cases ran : enclose_replay ops input solution witness <;> simp [ran]
  rename_i answer
  cases answer with
  | Ok total => cases total; rfl
  | Err error => rfl

theorem port_only_forwarded (ops : WireOps) (forest : PortForest) :
    (closureInstance ops).call_once forest () =
      (do
        let outcome ← ops.portOnly forest
        match outcome with
          | .Ok flow =>
            MaxHeatEnclosureSource.heat.enclosure.flow_energy_upper ops.portAllocation ops.float
              (conductance flow.circuit) (sums flow)
          | .Err error => ok (.Err error)) := by
  simp only [closureInstance,
    heat.enclosure.enclose_with_ports.closure.Insts.CoreOpsFunctionFnOnceTupleResultOptionU64HeatCertificateError,
    heat.enclosure.enclose_with_ports.closure.Insts.CoreOpsFunctionFnOnceTupleResultOptionU64HeatCertificateError.call_once]
  cases ran : ops.portOnly forest <;> simp [ran]
  rename_i answer
  cases answer with
  | Ok flow => rfl
  | Err error => rfl

theorem loaded_forwarded {ops : WireOps} {input : solve.PotentialInputs}
    {solution : solve.PotentialSolution} {forest : PortForest} {witness : CheckedWitness}
    (seeded : ops.seeded forest = ok (.Ok witness)) :
    enclose_with_ports ops input solution forest =
      (do
        let outcome ← enclose_replay ops input solution witness
        match outcome with
          | .Err error => ok (.Err error)
          | .Ok (replay, gap) =>
            let bounds ← MaxHeatEnclosureSource.heat.enclosure.enclose_port_heat ops.normAllocation
                ops.tightenAllocation ops.float (closureInstance ops) replay gap forest
            match bounds with
            | .Err error => ok (.Err error)
            | .Ok steady =>
              MaxHeatEnclosureSource.heat.enclosure.finish_certificate ops.returnAllocation
                replay steady gap (reported solution)) := by
  simp only [enclose_with_ports, heat.forest.PortForest.seeded_witness, seeded,
    core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  cases totals : enclose_replay ops input solution witness <;> simp [totals]
  rename_i answer
  cases answer with
  | Err error => rfl
  | Ok pair =>
    rcases pair with ⟨replay, gap⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    cases steady : MaxHeatEnclosureSource.heat.enclosure.enclose_port_heat ops.normAllocation
        ops.tightenAllocation ops.float (closureInstance ops) replay gap forest <;> simp [steady]
    rename_i answer
    cases answer <;> rfl

end Max.HeatWireKernel

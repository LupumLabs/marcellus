import Max.Heat.HeatDispatchScan

/-! The public methods preserve the measured solve and choose the certificate
path using the same original-order port scan. -/

namespace Max.HeatDispatch

open Aeneas Aeneas.Std Result MaxHeatDispatchSource
open MaxHeatDispatchSource.heat.Circuit
  (certify_zero_port_heat solve_potential_with_heat_certificate solve_potential_with_port_heat_certificate)
open MaxHeatDispatchSource.heat (HeatCheckedSolution first_nonzero_port)
open MaxHeatDispatchSource.heat.forest (CheckedWitness PortForest)
open MaxHeatDispatchSource.solve (PotentialInputs PotentialSolution SolveOptions SolveError)

set_option autoImplicit false
set_option maxHeartbeats 1800000

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
  core.convert.FromSame bind_tc_ok

abbrev CertificateResult := HeatResult heat.HeatCertificate
abbrev PublicResult := SolveResult HeatCheckedSolution

theorem certify_zero_port_heat_execution (ops : DispatchOps) (circuit : circuit.Circuit)
    (input : PotentialInputs) (solution : PotentialSolution) :
    certify_zero_port_heat ops circuit input solution = (do
      let produced ← ops.zeroWitness solution.accounting.currents
      match produced with
      | .Err error => ok (.Err error)
      | .Ok witness => MaxHeatWireSource.heat.enclosure.enclose ops.wire input solution witness) := by
  unfold certify_zero_port_heat solve.PotentialSolution.currents heat.forest.witness
  cases produced : ops.zeroWitness solution.accounting.currents with
  | div | fail => simp [produced]
  | ok result =>
    cases result <;> simp [produced, heat.enclosure.enclose]

private def zeroAttempt (ops : DispatchOps) (circuit : circuit.Circuit)
    (input : PotentialInputs) (solution : PotentialSolution)
    (first : Option Usize) : Result CertificateResult :=
  match first with
  | none => certify_zero_port_heat ops circuit input solution
  | some cell => ok (.Err (.NonzeroPort cell))

private def portAttempt (ops : DispatchOps) (circuit : circuit.Circuit)
    (input : PotentialInputs) (solution : PotentialSolution)
    (first : Option Usize) : Result CertificateResult :=
  match first with
  | none => certify_zero_port_heat ops circuit input solution
  | some _ => do
    let built ← ops.portForest solution.accounting.currents input.boundary_inflow
    match built with
    | .Err error => ok (.Err error)
    | .Ok forest => MaxHeatWireSource.heat.enclosure.enclose_with_ports ops.wire input solution forest

private def runDispatch (ops : DispatchOps) (circuit : circuit.Circuit)
    (input : PotentialInputs) (options : SolveOptions)
    (attempt : PotentialSolution → Option Usize → Result CertificateResult) : Result PublicResult := do
  let measured ← ops.measured circuit input options
  match measured with
  | .Err error => ok (.Err error)
  | .Ok solution =>
    let first ← first_nonzero_port input.boundary_inflow
    let certificate ← attempt solution first
    ok (.Ok ⟨solution, certificate⟩)

private theorem zero_dispatch_execution (ops : DispatchOps) (circuit : circuit.Circuit)
    (input : PotentialInputs) (options : SolveOptions) :
    solve_potential_with_heat_certificate ops circuit input options =
      runDispatch ops circuit input options (zeroAttempt ops circuit input) := by
  unfold solve_potential_with_heat_certificate runDispatch solve.Circuit.solve_potential
  cases measured : ops.measured circuit input options with
  | div | fail => simp
  | ok result =>
    cases result with
    | Err error => simp
    | Ok solution =>
      cases scanned : first_nonzero_port input.boundary_inflow with
      | div | fail => simp
      | ok found => cases found <;> simp [zeroAttempt]

private theorem port_dispatch_execution (ops : DispatchOps) (circuit : circuit.Circuit)
    (input : PotentialInputs) (options : SolveOptions) :
    solve_potential_with_port_heat_certificate ops circuit input options =
      runDispatch ops circuit input options (portAttempt ops circuit input) := by
  unfold solve_potential_with_port_heat_certificate runDispatch solve.Circuit.solve_potential
  cases measured : ops.measured circuit input options with
  | div | fail => simp
  | ok result =>
    cases result with
    | Err error => simp
    | Ok solution =>
      cases scanned : first_nonzero_port input.boundary_inflow with
      | div | fail => simp
      | ok found =>
        cases found with
        | none => simp [portAttempt]
        | some index =>
          cases built : ops.portForest solution.accounting.currents input.boundary_inflow with
          | div | fail =>
            simp [portAttempt, solve.PotentialSolution.currents,
              heat.forest.PortForest.new, built]
          | ok forestResult =>
            cases forestResult <;>
              simp [portAttempt, solve.PotentialSolution.currents,
                heat.forest.PortForest.new, heat.enclosure.enclose_with_ports, built]

/-- Both methods propagate the same measured refusal before reaching the
certificate scan or either witness producer. -/
theorem measured_refusal {ops : DispatchOps} {circuit : circuit.Circuit} {input : PotentialInputs}
    {options : SolveOptions} {error : SolveError}
    (measured : ops.measured circuit input options = ok (.Err error)) :
    solve_potential_with_heat_certificate ops circuit input options = ok (.Err error) ∧
    solve_potential_with_port_heat_certificate ops circuit input options = ok (.Err error) := by
  simp [zero_dispatch_execution, port_dispatch_execution, runDispatch, measured]

private theorem accepted_path {ops : DispatchOps} {circuit : circuit.Circuit}
    {input : PotentialInputs} {options : SolveOptions}
    {attempt : PotentialSolution → Option Usize → Result CertificateResult} {out : HeatCheckedSolution}
    (ran : runDispatch ops circuit input options attempt = ok (.Ok out)) :
    ops.measured circuit input options = ok (.Ok out.solution) ∧
      ∃ first, first_nonzero_port input.boundary_inflow = ok first ∧
        attempt out.solution first = ok out.certificate := by
  unfold runDispatch at ran
  cases measured : ops.measured circuit input options with
  | div | fail => simp [measured] at ran
  | ok result =>
    cases result with
    | Err error => simp [measured] at ran
    | Ok solution =>
      cases scanned : first_nonzero_port input.boundary_inflow with
      | div | fail => simp [measured, scanned] at ran
      | ok first =>
        cases checked : attempt solution first with
        | div | fail => simp [measured, scanned, checked] at ran
        | ok certificate =>
          have same : (⟨solution, certificate⟩ : HeatCheckedSolution) = out := by
            simpa [measured, scanned, checked] using ran
          subst out
          exact ⟨rfl, first, rfl, checked⟩

/-- The zero-port entry point returns the original measured solution even
when a nonzero port causes certification refusal. -/
theorem zero_dispatch_outcome {ops : DispatchOps} {circuit : circuit.Circuit}
    {input : PotentialInputs} {options : SolveOptions} {out : HeatCheckedSolution}
    (ran : solve_potential_with_heat_certificate ops circuit input options = ok (.Ok out)) :
    ops.measured circuit input options = ok (.Ok out.solution) ∧
      ∃ first, FirstNonzeroFrom input.boundary_inflow 0 first ∧
        match first with
        | none => certify_zero_port_heat ops circuit input out.solution = ok out.certificate
        | some cell => out.certificate = .Err (.NonzeroPort cell) := by
  rw [zero_dispatch_execution] at ran
  obtain ⟨solution, first, scanned, checked⟩ := accepted_path ran
  refine ⟨solution, first, first_nonzero_port_report scanned, ?_⟩
  cases first with
  | none => exact checked
  | some cell =>
    change ok (.Err (.NonzeroPort cell)) = ok out.certificate at checked
    exact (Result.ok.inj checked).symm

/-- The loaded entry point shares the zero path exactly when the scan
finds all zeros. Otherwise its forest builder receives the measured
currents and original boundary slice. -/
theorem port_dispatch_outcome {ops : DispatchOps} {circuit : circuit.Circuit}
    {input : PotentialInputs} {options : SolveOptions} {out : HeatCheckedSolution}
    (ran : solve_potential_with_port_heat_certificate ops circuit input options = ok (.Ok out)) :
    ops.measured circuit input options = ok (.Ok out.solution) ∧
      ∃ first, FirstNonzeroFrom input.boundary_inflow 0 first ∧
        match first with
        | none => certify_zero_port_heat ops circuit input out.solution = ok out.certificate
        | some _ =>
          ∃ built, ops.portForest out.solution.accounting.currents input.boundary_inflow = ok built ∧
            match built with
            | .Err error => out.certificate = .Err error
            | .Ok forest =>
              MaxHeatWireSource.heat.enclosure.enclose_with_ports ops.wire input out.solution forest =
                ok out.certificate := by
  rw [port_dispatch_execution] at ran
  obtain ⟨solution, first, scanned, checked⟩ := accepted_path ran
  refine ⟨solution, first, first_nonzero_port_report scanned, ?_⟩
  cases first with
  | none => exact checked
  | some cell =>
    unfold portAttempt at checked
    cases built : ops.portForest out.solution.accounting.currents input.boundary_inflow with
    | div | fail => simp [built] at checked
    | ok outcome =>
      refine ⟨outcome, rfl, ?_⟩
      cases outcome with
      | Err error => exact (Result.ok.inj (by simpa [built] using checked)).symm
      | Ok forest => simpa [built] using checked

end Max.HeatDispatch

/-- info: 'Max.HeatDispatch.zero_dispatch_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.HeatDispatch.zero_dispatch_outcome

/-- info: 'Max.HeatDispatch.port_dispatch_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.HeatDispatch.port_dispatch_outcome

import Navier.FreeSurfaceResponseResidualSource.CompletedEvolutionTwoCell

/-! Closed two-cell owner theorem audit. -/

#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedEvolutionTwoCell.transportState
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedEvolutionTwoCell.cellAllowance
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedEvolutionTwoCell.candidateJoinDiscrepancy
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedEvolutionTwoCell.checked_right_initial
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedEvolutionTwoCell.charged_right_initial
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedEvolutionTwoCell.finish_two_cell_checked_bound
#print axioms Navier.FreeSurfaceResponseResidualSource.CompletedEvolutionTwoCell.finish_two_cell_charged_bound

run_cmd do
  let roots : Array Lean.Name := #[
    ``Navier.FreeSurfaceResponseResidualSource.CompletedEvolutionTwoCell.transportState,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedEvolutionTwoCell.cellAllowance,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedEvolutionTwoCell.candidateJoinDiscrepancy,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedEvolutionTwoCell.checked_right_initial,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedEvolutionTwoCell.charged_right_initial,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedEvolutionTwoCell.finish_two_cell_checked_bound,
    ``Navier.FreeSurfaceResponseResidualSource.CompletedEvolutionTwoCell.finish_two_cell_charged_bound
  ]
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for root in roots do
    let axioms ← Lean.collectAxioms root
    for dependency in axioms do
      unless allowed.contains dependency do
        throwError "Unexpected axiom {dependency} in {root}"
  Lean.logInfo m!"CHECKED_ROOT_COUNT {roots.size}"
  let env ← Lean.getEnv
  let modules := env.header.moduleNames.map fun module => Lean.Json.str module.toString
  Lean.logInfo m!"ACTUAL_IMPORTS_JSON {Lean.Json.compress (.arr modules)}"

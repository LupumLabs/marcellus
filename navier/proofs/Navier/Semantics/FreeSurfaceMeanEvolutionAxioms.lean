import Lean.Util.CollectAxioms
import Navier.Semantics.FreeSurfaceMeanEvolutionRegressions
import Navier.Semantics.FreeSurfaceFullEvolutionRestart

/-! Portable exact public axiom guards and exhaustive safety checks for the
455 declarations owned by the eleven mean/product semantic modules.
No environment variable, private output or inherited safety exemption is used.
The frozen full-closure audit and source custody remain separate evidence. -/
open Lean Elab Command
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

run_cmd do
  let publicNames : List Name := [
    ``Navier.Semantics.FreeSurfaceMeanEvolution.solution_exists,
    ``Navier.Semantics.FreeSurfaceMeanEvolution.solution_unique,
    ``Navier.Semantics.FreeSurfaceMeanEvolution.height_constant,
    ``Navier.Semantics.FreeSurfaceMeanEvolution.height_kinematic_equation,
    ``Navier.Semantics.FreeSurfaceMeanEvolution.energy_identity,
    ``Navier.Semantics.FreeSurfaceMeanEvolution.energy_bound,
    ``Navier.Semantics.FreeSurfaceMeanEvolution.pressureL2_normal_stress,
    ``Navier.Semantics.FreeSurfaceFullEvolution.physical_energy,
    ``Navier.Semantics.FreeSurfaceFullEvolution.solution_exists,
    ``Navier.Semantics.FreeSurfaceFullEvolution.solution_unique,
    ``Navier.Semantics.FreeSurfaceFullEvolution.truncation_preserves_mean,
    ``Navier.Semantics.FreeSurfaceFullEvolution.uniform_squared_tail,
    ``Navier.Semantics.FreeSurfaceFullEvolutionRestart.restricted_trace_exact,
    ``Navier.Semantics.FreeSurfaceFullEvolutionRestart.restart_same_history,
    ``Navier.Semantics.FreeSurfaceMeanEvolutionRegressions.constant_mean_height_equilibrium,
    ``Navier.Semantics.FreeSurfaceMeanEvolutionRegressions.zero_data_zero_energy,
    ``Navier.Semantics.FreeSurfaceMeanEvolutionRegressions.every_zero_data_solution_is_zero,
    ``Navier.Semantics.FreeSurfaceMeanEvolutionRegressions.steady_shear_work_dissipation,
    ``Navier.Semantics.FreeSurfaceMeanEvolutionRegressions.pressure_fixed_load_shift_fails,
    ``Navier.Semantics.FreeSurfaceMeanEvolutionRegressions.mean_height_energy_has_no_phase_duplication,
    ``Navier.Semantics.FreeSurfaceMeanEvolutionRegressions.ordinary_step_continuous_energy_entry]
  let expected : List Name := [``Classical.choice,``Quot.sound,``propext]
  unless publicNames.length == 21 do throwError "mean public axiom guard census drift"
  for constantName in publicNames do
    let actual ← Lean.collectAxioms constantName
    unless (actual.toList.mergeSort (·.toString ≤ ·.toString)) == expected do
      throwError "exact mean public axiom-set mismatch: {constantName}: {actual.toList} != {expected}"
  let modules : List String := [
    "Navier.Semantics.FreeSurfaceMeanState",
    "Navier.Semantics.FreeSurfaceMeanWeakEnergy",
    "Navier.Semantics.FreeSurfaceMeanEvolutionHistory",
    "Navier.Semantics.FreeSurfaceMeanForcingAverages",
    "Navier.Semantics.FreeSurfaceMeanWeakTraceFormula",
    "Navier.Semantics.FreeSurfaceMeanWeakSolution",
    "Navier.Semantics.FreeSurfaceMeanWeakUniqueness",
    "Navier.Semantics.FreeSurfaceMeanEvolution",
    "Navier.Semantics.FreeSurfaceFullEvolution",
    "Navier.Semantics.FreeSurfaceFullEvolutionRestart",
    "Navier.Semantics.FreeSurfaceMeanEvolutionRegressions"]
  let env ← getEnv
  for moduleName in modules do
    unless (env.header.moduleNames.toList.map Name.toString).contains moduleName do
      throwError "missing owned mean/product module: {moduleName}"
  let selectedModuleIndices := env.header.moduleNames.map fun moduleName =>
    modules.contains moduleName.toString
  let owned := (env.constants.toList.filterMap fun (constantName,constantInfo) => do
    let index ← env.getModuleIdxFor? constantName
    if selectedModuleIndices[index.toNat]! then some (constantName,constantInfo) else none).mergeSort
      (fun first last => first.1.toString ≤ last.1.toString)
  unless owned.length == 455 do
    throwError "owned mean/product declaration census drift: {owned.length} != 455"
  for (constantName,constantInfo) in owned do
    if constantInfo.isUnsafe || constantInfo.isPartial then
      throwError "unsafe or partial owned mean/product declaration: {constantName}"
    match constantInfo with
    | .axiomInfo _ => throwError "owned mean/product axiom: {constantName}"
    | _ => pure ()
    match constantInfo with
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
      unless (constantInfo.value? (allowOpaque:=true)).isSome do
        throwError "missing owned mean/product declaration value: {constantName}"
    | _ => pure ()
    let actual ← Lean.collectAxioms constantName
    for axiomName in actual do
      unless expected.contains axiomName do
        throwError "unapproved axiom {axiomName} reachable from {constantName}"
  logInfo m!"portable mean/product guards PASS: {modules.length} owned modules, {owned.length} safe total declarations, {publicNames.length} exact public standard axiom sets"

import Lean.Util.CollectAxioms
import Navier.CompleteWork.CellAccessors
import Navier.CompleteWork.CellPairedPhysical

/-! Portable exact public axiom checks and exhaustive safety inventory for
reusable whole-call proofs, named regressions and the source-paired bridge.
This audit requires no environment variable or private output path. Source
custody and native family qualification remain separate obligations. -/
open Lean Elab Command
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384

run_cmd do
  let publicNames : List Name := [
    ``Navier.CompleteWork.CellCorrectness.check_triad_cell_denotation,
    ``Navier.CompleteWork.CellCorrectness.success_iff_valid_clock,
    ``Navier.CompleteWork.CellCorrectness.below_tolerance_iff,
    ``Navier.CompleteWork.CellCorrectness.equality_is_inconclusive,
    ``Navier.CompleteWork.CellCorrectness.accepted_input_exact,
    ``Navier.CompleteWork.CellPhysical.actual_budget_real,
    ``Navier.CompleteWork.CellPhysical.actual_end_time,
    ``Navier.CompleteWork.CellPhysical.actual_duration_positive,
    ``Navier.CompleteWork.CellPhysical.actual_integrated_work_bound,
    ``Navier.CompleteWork.CellWeakPhysical.actual_majorant_integral,
    ``Navier.CompleteWork.CellWeakPhysical.actual_weak_work_bound,
    ``Navier.CompleteWork.CellWeakPhysical.actual_compatible_weak_work_bound,
    ``Navier.CompleteWork.CellRegressions.actual_nonzero_budget,
    ``Navier.CompleteWork.CellRegressions.actual_nonzero_success,
    ``Navier.CompleteWork.CellRegressions.actual_equal_tolerance_inconclusive,
    ``Navier.CompleteWork.CellRegressions.actual_zero_tolerance_inconclusive,
    ``Navier.CompleteWork.CellRegressions.actual_negative_zero_success_preserves_raw_input,
    ``Navier.CompleteWork.CellRegressions.actual_refusal_first_zero_denominator,
    ``Navier.CompleteWork.CellRegressions.actual_refusal_zero_duration,
    ``Navier.CompleteWork.CellRegressions.actual_refusal_absolute_clock_overflow,
    ``Navier.CompleteWork.CellPairedPhysical.actual_zero_pressure_budget,
    ``Navier.CompleteWork.CellPairedPhysical.actual_returned_interval_zero_pressure_budget,
    ``Navier.CompleteWork.CellAccessors.actual_input_call,
    ``Navier.CompleteWork.CellAccessors.end_time_observed,
    ``Navier.CompleteWork.CellAccessors.rate_observed,
    ``Navier.CompleteWork.CellAccessors.endpoint_observed,
    ``Navier.CompleteWork.CellAccessors.budget_observed,
    ``Navier.CompleteWork.CellAccessors.accuracy_observed,
    ``Navier.CompleteWork.CellAccessors.budget_physical_observed,
    ``Navier.CompleteWork.CellAccessors.clock_physical_observed,
    ``Navier.CompleteWork.CellAccessors.actual_nonzero_public_observations,
    ``Navier.CompleteWork.CellAccessors.actual_zero_public_observations,
    ``Navier.CompleteWork.CellAccessors.actual_equal_tolerance_public_observation]
  let expected : List Name := [``Classical.choice,``Quot.sound,``propext]
  for constantName in publicNames do
    let actual ← Lean.collectAxioms constantName
    unless (actual.toList.mergeSort (·.toString ≤ ·.toString)) == expected do
      throwError "exact whole-cell publicNames axiom-set mismatch: {constantName}: {actual.toList} != {expected}"
  let getterNames : List Name := [
    ``NavierCompleteWorkSource.free_surface.complete_work.WorkCell.impl.input,
    ``NavierCompleteWorkSource.free_surface.complete_work.WorkCell.impl.end_time,
    ``NavierCompleteWorkSource.free_surface.complete_work.WorkCell.impl.rate,
    ``NavierCompleteWorkSource.free_surface.complete_work.WorkCell.impl.endpoint,
    ``NavierCompleteWorkSource.free_surface.complete_work.WorkCell.impl.budget,
    ``NavierCompleteWorkSource.free_surface.complete_work.WorkCell.impl.accuracy]
  let projectionNames : List Name := [
    ``Navier.CompleteWork.CellAccessors.input_call,
    ``Navier.CompleteWork.CellAccessors.end_time_call,
    ``Navier.CompleteWork.CellAccessors.rate_call,
    ``Navier.CompleteWork.CellAccessors.endpoint_call,
    ``Navier.CompleteWork.CellAccessors.budget_call,
    ``Navier.CompleteWork.CellAccessors.accuracy_call]
  for constantName in getterNames++projectionNames do
    let info ← getConstInfo constantName
    if info.isUnsafe || info.isPartial then throwError "unsafe or partial emitted getter/projection: {constantName}"
    match info with
    | .axiomInfo _ => throwError "axiom emitted getter/projection: {constantName}"
    | _ => pure ()
    let actual ← Lean.collectAxioms constantName
    unless (actual.toList.mergeSort (·.toString ≤ ·.toString)) == expected do
      throwError "emitted getter/projection standard axiom-set mismatch: {constantName}: {actual}"
  let env ← getEnv

  let modules := [
    "Navier.CompleteWork.CellBudget",
    "Navier.CompleteWork.CellOutput",
    "Navier.CompleteWork.CellSourceLeaves",
    "Navier.CompleteWork.CellPrefix",
    "Navier.CompleteWork.CellForward",
    "Navier.CompleteWork.CellMeaning",
    "Navier.CompleteWork.CellDenotation",
    "Navier.CompleteWork.CellCorrectness",
    "Navier.CompleteWork.CellPhysical",
    "Navier.CompleteWork.CellWeakPhysical",
    "Navier.CompleteWork.CellRegressions",
    "Navier.CompleteWork.CellPairedPhysical",
    "Navier.CompleteWork.CellAccessors"]
  let selectedModuleIndices := env.header.moduleNames.map fun moduleName => modules.contains moduleName.toString
  let unsorted := env.constants.toList.filterMap fun (constantName, constantInfo) => do
    let index ← env.getModuleIdxFor? constantName
    if selectedModuleIndices[index.toNat]! then
      some (constantName,constantInfo)
    else none
  let owned := unsorted.mergeSort (fun first last => first.1.toString ≤ last.1.toString)
  unless !owned.isEmpty do throwError "empty whole-cell owned inventory"
  let allowed : List Name := [``propext,``Classical.choice,``Quot.sound]
  let mut rows : Array Json := #[]
  for (constantName,constantInfo) in owned do
    if constantInfo.isUnsafe || constantInfo.isPartial then
      throwError "unsafe or partial whole-cell declaration: {constantName}"
    match constantInfo with
    | .axiomInfo _ => throwError "new whole-cell axiom: {constantName}"
    | _ => pure ()
    match constantInfo with
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
      unless (constantInfo.value? (allowOpaque:=true)).isSome do
        throwError "missing whole-cell declaration value: {constantName}"
    | _ => pure ()
    let axioms ← Lean.collectAxioms constantName
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "unapproved axiom {axiomName} reachable from {constantName}"
    let some index := env.getModuleIdxFor? constantName |
      throwError "whole-cell declaration lost module index: {constantName}"
    let kind := match constantInfo with
      | .axiomInfo _ => "axiom"
      | .defnInfo _ => "definition"
      | .thmInfo _ => "theorem"
      | .opaqueInfo _ => "opaque"
      | .quotInfo _ => "quotient"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
    rows := rows.push <| Json.mkObj [
      ("constantName",toJson constantName.toString),
      ("owner",toJson env.header.moduleNames[index.toNat]!.toString),
      ("kind",toJson kind),
      ("universe_parameters",toJson (constantInfo.levelParams.map Name.toString)),
      ("unsafe",toJson constantInfo.isUnsafe),("partial",toJson constantInfo.isPartial),
      ("available_value",toJson (constantInfo.value? (allowOpaque:=true)).isSome),
      ("axioms",toJson ((axioms.toList.map Name.toString).mergeSort (· ≤ ·)))]
  logInfo m!"portable whole-cell six emitted getters/projections exact standard axioms PASS; exact public axiom sets PASS: {publicNames.length}; all-owned safe standard-axiom inventory PASS: {owned.length} declarations, {rows.size} rows"

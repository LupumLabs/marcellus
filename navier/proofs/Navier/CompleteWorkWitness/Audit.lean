import Lean.Util.CollectAxioms
import Navier.CompleteWorkWitness.Regressions

/-! Portable exact standard-axiom/safety inventory of the paired witness
proof slice, including out-of-namespace deriving helpers and getter equations.
This audit needs no environment variable or private output path.
Source custody and native family qualification remain separate obligations. -/
open Lean Elab Command
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

run_cmd do
  let env ← getEnv
  let modules : List String := [
    "Navier.CompleteWorkWitness.Accessors",
    "Navier.CompleteWorkWitness.ActualFields",
    "Navier.CompleteWorkWitness.AggregateLoops",
    "Navier.CompleteWorkWitness.AggregateModel",
    "Navier.CompleteWorkWitness.AllCalls",
    "Navier.CompleteWorkWitness.BaseCall",
    "Navier.CompleteWorkWitness.Bilinear",
    "Navier.CompleteWorkWitness.BudgetCalls",
    "Navier.CompleteWorkWitness.Budgets",
    "Navier.CompleteWorkWitness.CandidatePolynomial",
    "Navier.CompleteWorkWitness.ComponentCalls",
    "Navier.CompleteWorkWitness.Constructor",
    "Navier.CompleteWorkWitness.Denotation",
    "Navier.CompleteWorkWitness.EndpointCalls",
    "Navier.CompleteWorkWitness.EndpointCapacity",
    "Navier.CompleteWorkWitness.EndpointModel",
    "Navier.CompleteWorkWitness.EndpointPhysical",
    "Navier.CompleteWorkWitness.FixtureArithmetic",
    "Navier.CompleteWorkWitness.FixtureBridge",
    "Navier.CompleteWorkWitness.FixtureCandidateBridge",
    "Navier.CompleteWorkWitness.FixtureEdges",
    "Navier.CompleteWorkWitness.FixtureInputs",
    "Navier.CompleteWorkWitness.FixtureLowerArithmetic",
    "Navier.CompleteWorkWitness.FixtureLowerBridge",
    "Navier.CompleteWorkWitness.FixtureScalarBridge",
    "Navier.CompleteWorkWitness.FixtureTensorBridge",
    "Navier.CompleteWorkWitness.FixtureTest",
    "Navier.CompleteWorkWitness.Loops",
    "Navier.CompleteWorkWitness.MomentCalls",
    "Navier.CompleteWorkWitness.Moments",
    "Navier.CompleteWorkWitness.NormalizedMoments",
    "Navier.CompleteWorkWitness.PhysicalIntegrals",
    "Navier.CompleteWorkWitness.PhysicalMoments",
    "Navier.CompleteWorkWitness.RawMoments",
    "Navier.CompleteWorkWitness.Regressions",
    "Navier.CompleteWorkWitness.SourceControl",
    "Navier.CompleteWorkWitness.SourceEntry",
    "Navier.CompleteWorkWitness.SourceFactors",
    "Navier.CompleteWorkWitness.SourceInput",
    "Navier.CompleteWorkWitness.SourceTest",
    "Navier.CompleteWorkWitness.Synthesis",
    "Navier.CompleteWorkWitness.TensorMoments",
    "Navier.CompleteWorkWitness.TestFields",
    "Navier.CompleteWorkWitness.TestPolynomial",
    "Navier.CompleteWorkWitness.TimeClamp",
    "Navier.CompleteWorkWitness.TimeRows",
    "Navier.CompleteWorkWitness.Words"  ]
  unless modules.length == 47 do throwError "witness module census mismatch: {modules.length} != 47"
  let importedWitnessModules := (env.header.moduleNames.toList.map Name.toString).filter
    (·.startsWith "Navier.CompleteWorkWitness.")
  unless importedWitnessModules.mergeSort (· ≤ ·) == modules.mergeSort (· ≤ ·) do
    throwError "witness imported-module census mismatch: {importedWitnessModules}"
  for moduleName in modules do
    unless (env.header.moduleNames.toList.map Name.toString).contains moduleName do
      throwError "missing witness proof module: {moduleName}"
  let selectedModuleIndices:=env.header.moduleNames.map fun moduleName => modules.contains moduleName.toString
  let owned:=(env.constants.toList.filterMap fun (constantName,constantInfo) => do
    let index ← env.getModuleIdxFor? constantName
    if selectedModuleIndices[index.toNat]! then some (constantName,constantInfo) else none).mergeSort
      (fun a b => a.1.toString ≤ b.1.toString)
  unless owned.length == 817 do throwError "witness declaration census mismatch: {owned.length} != 817"
  unless !owned.isEmpty do throwError "empty witness proof inventory"
  let standard : List Name:=[``Classical.choice,``Quot.sound,``propext]
  for (constantName,constantInfo) in owned do
    if constantInfo.isUnsafe || constantInfo.isPartial then throwError "unsafe/partial witness proof declaration: {constantName}"
    match constantInfo with
    | .axiomInfo _ => throwError "axiom in witness proof source: {constantName}"
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
      unless (constantInfo.value? (allowOpaque:=true)).isSome do throwError "missing witness value: {constantName}"
    | _ => pure ()
    let collected ← Lean.collectAxioms constantName
    let axioms := collected.toList.mergeSort (·.toString ≤ ·.toString)
    unless axioms.all standard.contains do throwError "unexpected witness axiom closure: {constantName}: {axioms}"
  let frontier : List Name:=[
    ``Navier.CompleteWorkWitness.Constructor.construct_of_actual_base,
    ``Navier.CompleteWorkWitness.Denotation.construct_paired_witness_denotation,
    ``Navier.CompleteWorkWitness.EndpointPhysical.actual_upper,
    ``Navier.CompleteWorkWitness.EndpointPhysical.actual_lower,
    ``Navier.CompleteWorkWitness.EndpointPhysical.actual_paired_bounds]
  unless frontier.length == 5 do throwError "witness frontier census mismatch: {frontier.length} != 5"
  for constantName in frontier do
    let collected ← Lean.collectAxioms constantName
    let axioms := collected.toList.mergeSort (·.toString ≤ ·.toString)
    unless axioms==standard do throwError "frontier exact standard-axiom mismatch: {constantName}: {axioms}"
  let getters : List Name:=[
    ``Navier.CompleteWorkWitness.Accessors.cell_input,``Navier.CompleteWorkWitness.Accessors.cell_end_time,
    ``Navier.CompleteWorkWitness.Accessors.cell_rate,``Navier.CompleteWorkWitness.Accessors.cell_endpoint,
    ``Navier.CompleteWorkWitness.Accessors.cell_budget,``Navier.CompleteWorkWitness.Accessors.cell_accuracy,
    ``Navier.CompleteWorkWitness.Accessors.witness_base,``Navier.CompleteWorkWitness.Accessors.witness_test,
    ``Navier.CompleteWorkWitness.Accessors.witness_lower,``Navier.CompleteWorkWitness.Accessors.witness_upper]
  unless getters.length == 10 do throwError "witness getter census mismatch: {getters.length} != 10"
  for constantName in getters do
    let actual ← Lean.collectAxioms constantName
    unless actual.toList.mergeSort (·.toString ≤ ·.toString)==standard do
      throwError "getter exact standard-axiom mismatch: {constantName}: {actual.toList}"
  let sourceSubjectTypes : List Name := [
    ``NavierCompleteWorkSource.free_surface.complete_work.WorkCell,
    ``NavierCompleteWorkSource.free_surface.complete_work.paired_witness.PairedWitness]
  unless sourceSubjectTypes.length == 2 do throwError "witness subject-type census mismatch: {sourceSubjectTypes.length} != 2"
  for constantName in sourceSubjectTypes do
    let actual ← Lean.collectAxioms constantName
    unless actual.toList.mergeSort (·.toString ≤ ·.toString)==standard do
      throwError "source subject exact standard-axiom mismatch: {constantName}: {actual.toList}"
  logInfo m!"portable witness proof audit PASS: {modules.length} modules, {owned.length} safe declarations; {frontier.length} exact standard-axiom frontiers, {getters.length} getter equations, {sourceSubjectTypes.length} subject types"

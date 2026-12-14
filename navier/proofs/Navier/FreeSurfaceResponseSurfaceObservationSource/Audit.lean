import Lean.Util.CollectAxioms
import Navier.FreeSurfaceResponseSurfaceObservationSource.Producer

/-! Recursive type-and-value audit of every declaration owned by the new lane,
including the actual emitted producer and its finite full-torus observation consumer.
The audit itself uses finite environment-sized traversals rather than partial
metaprogram bodies. Native capture/provider custody is checked separately.
-/

namespace NavierSurfaceObservationSourceAudit

open Lean Elab Command

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private def typeValue (info : ConstantInfo) : NameSet :=
  info.type.getUsedConstantsAsSet ++ match info.value? (allowOpaque := true) with
    | some value => value.getUsedConstantsAsSet
    | none => {}

private def dependencyGraph (env : Environment) (roots : List Name) :
    Except String (NameSet × Std.HashMap Name (Array Name)) := Id.run do
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[]
  for root in roots do
    unless seen.contains root do
      seen := seen.insert root
      pending := pending.push root
  let mut graph : Std.HashMap Name (Array Name) := {}
  let mut cursor := 0
  let environmentSize := env.constants.fold (fun count _ _ => count + 1) 0
  for _ in [:environmentSize + 1] do
    if cursor = pending.size then return .ok (seen, graph)
    let constantName := pending[cursor]!
    let some info := env.find? constantName | return .error s!"missing dependency {constantName}"
    let direct := (typeValue info).toArray
    graph := graph.insert constantName direct
    for dependency in direct do
      unless seen.contains dependency do
        seen := seen.insert dependency
        pending := pending.push dependency
    cursor := cursor + 1
  return .error "dependency traversal exceeded the finite environment"

private def reachable (graph : Std.HashMap Name (Array Name)) (roots : List Name) :
    Except String NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[]
  for root in roots do
    unless seen.contains root do
      seen := seen.insert root
      pending := pending.push root
  let mut cursor := 0
  for _ in [:graph.size + 1] do
    if cursor = pending.size then return .ok seen
    let constantName := pending[cursor]!
    let some direct := graph[constantName]? | return .error s!"missing cached dependency {constantName}"
    for dependency in direct do
      unless seen.contains dependency do
        seen := seen.insert dependency
        pending := pending.push dependency
    cursor := cursor + 1
  return .error "reachability traversal exceeded the finite dependency graph"

private def namespacePrefix : String := "Navier.FreeSurfaceResponseSurfaceObservationSource."

private def localModules : List String := ["Types","FunsExternal","Funs","SharedArithmetic","OriginalWords",
  "EnergyValues","TimeValues","WordMeaning","Admission","TimeChart","Weights",
  "CapturedWords","HeightArithmetic","ReconstructionCalls","Reconstruction",
  "RootArithmetic","RootSearch","Roots","Energies","Evaluation","Returned","Producer"]

private def analyticModules : List String := ["Navier.FreeSurfaceResponse.CatalogueObservation.Pointwise",
  "Navier.FreeSurfaceResponse.CatalogueObservation.Mean",
  "Navier.FreeSurfaceResponse.CatalogueObservation.Spectral",
  "Navier.FreeSurfaceResponse.CatalogueObservation.Rounding",
  "Navier.FreeSurfaceResponse.CatalogueObservation.Temporal",
  "Navier.FreeSurfaceResponse.CatalogueObservation.TimeWord",
  "Navier.FreeSurfaceResponse.CatalogueObservation"]

private def semanticModules : List String := localModules.map (namespacePrefix ++ ·) ++ analyticModules

private def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

private def declaredInventory (env : Environment) : Except String (List (Name × ConstantInfo)) := do
  let moduleNames := env.header.moduleNames
  let moduleStrings := moduleNames.map Name.toString
  let ownedModules := moduleStrings.map semanticModules.contains
  let imported := (moduleNames.toList.map Name.toString).filter (·.startsWith namespacePrefix)
  unless imported.mergeSort (· ≤ ·) == (localModules.map (namespacePrefix ++ ·)).mergeSort (· ≤ ·) do
    throw s!"surface-observation imported-module census mismatch: {imported}"
  let importedAnalytic := moduleNames.toList.map Name.toString |>.filter
    (·.startsWith "Navier.FreeSurfaceResponse.CatalogueObservation")
  unless importedAnalytic.mergeSort (· ≤ ·) == analyticModules.mergeSort (· ≤ ·) do
    throw s!"catalogue analytic imported-module census mismatch: {importedAnalytic}"
  let owned := (env.constants.fold (fun selected constantName info =>
    match env.getModuleIdxFor? constantName with
    | some index => if ownedModules[index.toNat]! then (constantName, info) :: selected else selected
    | none => selected) []).mergeSort
      (fun left right => left.1.toString ≤ right.1.toString)
  unless !owned.isEmpty do throw "empty surface-observation declaration inventory"
  for moduleName in semanticModules do
    unless owned.any (fun (constantName, _) => match env.getModuleIdxFor? constantName with
      | some index => moduleStrings[index.toNat]! == moduleName
      | none => false) do throw s!"surface-observation module has no declaration: {moduleName}"
  return owned

private def checkReached (env : Environment) (all : NameSet) : Except String Unit := do
  for constantName in all.toList do
    let some info := env.find? constantName | throw s!"missing reached declaration {constantName}"
    unless !info.isUnsafe && !info.isPartial do throw s!"unsafe or partial logical dependency: {constantName}"
    match info with
    | .axiomInfo _ => unless allowed.contains constantName do throw s!"nonstandard axiom: {constantName}"
    | .opaqueInfo _ =>
      unless (info.value? (allowOpaque := true)).isSome do throw s!"opaque body unavailable: {constantName}"
    | _ => pure ()

private def ownedInventory (owned : List (Name × ConstantInfo)) : CommandElabM (Array Json) := do
  let mut inventory : Array Json := #[]
  for (constantName, info) in owned do
    match info with
    | .axiomInfo _ => throwError "axiom owned by surface-observation lane: {constantName}"
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
      unless (info.value? (allowOpaque := true)).isSome do throwError "owned body unavailable: {constantName}"
    | _ => pure ()
    let axioms := (← collectAxioms constantName).toList.mergeSort (·.toString ≤ ·.toString)
    unless axioms.all allowed.contains do throwError "nonstandard owned axiom closure: {constantName}: {axioms}"
    inventory := inventory.push (Json.mkObj [
      ("name", toJson constantName.toString), ("axioms", toJson (axioms.map Name.toString))])
  return inventory

private def contacts : List (Name × List Name) := [
    (``Navier.FreeSurfaceResponseSurfaceObservationSource.Producer.original_words_successful,
      [``Navier.FreeSurfaceResponseSurfaceObservationSource.Evaluation.successful,
       ``Navier.FreeSurfaceResponseSurfaceObservationSource.Admission.successful,
       ``Navier.FreeSurfaceResponseSurfaceObservationSource.TimeChart.successful,
       ``Navier.FreeSurfaceResponseSurfaceObservationSource.Reconstruction.successful,
       ``Navier.FreeSurfaceResponseSurfaceObservationSource.HeightArithmetic.numerator_successful,
       ``Navier.FreeSurfaceResponseSurfaceObservationSource.Energies.successful,
       ``Navier.FreeSurfaceResponseSurfaceObservationSource.Returned.energies_successful,
       ``Navier.FreeSurfaceResponseSurfaceObservationSource.Roots.inverse_root_successful,
       ``Navier.FreeSurfaceResponseSurfaceObservationSource.Roots.difference_root_successful,
       ``NavierFreeSurfaceResponseSurfaceObservationSource.free_surface.response.catalogue_observation.kernel.admit_words,
       ``NavierFreeSurfaceResponseSurfaceObservationSource.free_surface.response.catalogue_observation.kernel.time_chart,
       ``NavierFreeSurfaceResponseSurfaceObservationSource.free_surface.response.catalogue_observation.kernel.reconstruct,
       ``NavierFreeSurfaceResponseSurfaceObservationSource.free_surface.response.catalogue_observation.kernel.energies,
       ``NavierFreeSurfaceResponseSurfaceObservationSource.free_surface.response.catalogue_observation.kernel.lower_predicate,
       ``NavierFreeSurfaceResponseSurfaceObservationSource.free_surface.response.catalogue_observation.kernel.upper_predicate,
       ``NavierFreeSurfaceResponseSurfaceObservationSource.free_surface.response.catalogue_observation.kernel.evaluate]),
    (``Navier.FreeSurfaceResponseSurfaceObservationSource.Producer.captured_words_successful,
      [``Navier.FreeSurfaceResponseSurfaceObservationSource.Producer.original_words_successful,
       ``Navier.FreeSurfaceResponseSurfaceObservationSource.CapturedWords.original_capture,
       ``NavierFreeSurfaceResponseSource.free_surface.response.words.Receipt.capture]),
    (``Navier.FreeSurfaceResponseSurfaceObservationSource.Producer.catalogue_bounds_successful,
      [``Navier.FreeSurfaceResponseSurfaceObservationSource.Producer.captured_words_successful,
       ``Navier.FreeSurfaceResponse.CatalogueObservation.outward_bounds,
       ``Navier.FreeSurfaceResponse.CatalogueObservation.meanNz_bounds,
       ``Navier.FreeSurfaceResponse.CatalogueObservation.meanNz_retention]),
    (``Navier.FreeSurfaceResponseSurfaceObservationSource.Producer.physical_catalogue_bounds_successful,
      [``Navier.FreeSurfaceResponseSurfaceObservationSource.Producer.catalogue_bounds_successful,
       ``Navier.FreeSurfaceResponseSurfaceObservationSource.OriginalWords.physical_readout_contact,
       ``Navier.FreeSurfaceResponse.physicalSlope]),
    (``Navier.FreeSurfaceResponseSurfaceObservationSource.Producer.all_retained_successful,
      [``Navier.FreeSurfaceResponseSurfaceObservationSource.Producer.original_words_successful,
       ``Navier.FreeSurfaceResponseSurfaceObservationSource.Roots.difference_root_zero,
       ``Navier.FreeSurfaceResponse.CatalogueObservation.all_retained]),
    (``Navier.FreeSurfaceResponseSurfaceObservationSource.Producer.flat_successful,
      [``Navier.FreeSurfaceResponseSurfaceObservationSource.Producer.original_words_successful,
       ``Navier.FreeSurfaceResponseSurfaceObservationSource.Roots.inverse_root_zero,
       ``Navier.FreeSurfaceResponseSurfaceObservationSource.Roots.difference_root_zero]),
    (``Navier.FreeSurfaceResponseSurfaceObservationSource.Producer.canonical_zero_successful,
      [``Navier.FreeSurfaceResponseSurfaceObservationSource.Producer.original_words_successful,
       ``Navier.FreeSurfaceResponseSurfaceObservationSource.SharedArithmetic.signed_add_normalized_successful]),
    (``Navier.FreeSurfaceResponseSurfaceObservationSource.RootArithmetic.q64_endpoint,
      [``Navier.FreeSurfaceResponseSurfaceObservationSource.RootArithmetic.q64_register_successful,
       ``NavierFreeSurfaceResponseSurfaceObservationSource.free_surface.response.catalogue_observation.kernel.q64_register]),
    (``Navier.FreeSurfaceResponse.CatalogueObservation.TimeWord.not_one_third,
      [``Navier.FreeSurfaceResponse.CatalogueObservation.TimeWord.decoded_value])]

private def checkContacts (graph : Std.HashMap Name (Array Name)) : Except String Unit := do
  for (root, required) in contacts do
    let reached ← reachable graph [root]
    for contact in required do
      unless reached.contains contact do throw s!"missing source contact {root}: {contact}"

run_cmd do
  let env ← getEnv
  let owned ← match declaredInventory env with
    | .ok owned => pure owned
    | .error error => throwError error
  let (all, graph) ← match dependencyGraph env (owned.map Prod.fst) with
    | .ok result => pure result
    | .error error => throwError error
  match checkReached env all with
  | .ok () => pure ()
  | .error error => throwError error
  let inventory ← ownedInventory owned
  match checkContacts graph with
  | .ok () => pure ()
  | .error error => throwError error
  logInfo m!"SURFACE_OBSERVATION_SOURCE_AUDIT {(Json.mkObj [
    ("status", toJson "PASS"), ("modules", toJson semanticModules),
    ("owned_count", toJson owned.length), ("reached_count", toJson all.size),
    ("inventory", Json.arr inventory)]).compress}"

end NavierSurfaceObservationSourceAudit

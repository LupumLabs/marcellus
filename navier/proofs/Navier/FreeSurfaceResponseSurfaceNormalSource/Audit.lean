import Lean.Util.CollectAxioms
import Navier.FreeSurfaceResponseSurfaceNormalSource.Producer

/-! Recursive type-and-value audit of every declaration owned by the new lane,
including the actual emitted producer and its conditional observation consumer.
The audit itself uses finite environment-sized traversals rather than partial
metaprogram bodies. Native capture/provider custody is checked separately.
-/

namespace NavierSurfaceNormalSourceAudit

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
    Except String (NameSet × Std.HashMap Name (List Name)) := Id.run do
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[]
  for root in roots do
    unless seen.contains root do
      seen := seen.insert root
      pending := pending.push root
  let mut graph : Std.HashMap Name (List Name) := {}
  let mut cursor := 0
  for _ in [:env.constants.toList.length + 1] do
    if cursor = pending.size then return .ok (seen, graph)
    let constantName := pending[cursor]!
    let some info := env.find? constantName | return .error s!"missing dependency {constantName}"
    let direct := (typeValue info).toList
    graph := graph.insert constantName direct
    for dependency in direct do
      unless seen.contains dependency do
        seen := seen.insert dependency
        pending := pending.push dependency
    cursor := cursor + 1
  return .error "dependency traversal exceeded the finite environment"

private def reachable (graph : Std.HashMap Name (List Name)) (roots : List Name) :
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

run_cmd do
  let env ← getEnv
  let namespacePrefix := "Navier.FreeSurfaceResponseSurfaceNormalSource."
  let localModules := ["Types", "FunsExternal", "Funs", "OriginalWords", "Cleared",
    "Prefix", "Quotients", "SharedArithmetic", "WordMeaning", "ResultFacts", "LoopFacts",
    "Admission", "Context", "Rate", "Powers", "Assembly", "PhysicalAssembly",
    "ReconstructionCalls", "Reconstruction", "Evaluation", "CapturedWords", "Producer"]
  let modules := localModules.map (namespacePrefix ++ ·) ++ ["Navier.FreeSurfaceResponse.SurfaceNormalBalance"]
  let moduleNames := env.header.moduleNames
  let imported := (moduleNames.toList.map Name.toString).filter (·.startsWith namespacePrefix)
  unless imported.mergeSort (· ≤ ·) == (localModules.map (namespacePrefix ++ ·)).mergeSort (· ≤ ·) do
    throwError "surface-normal imported-module census mismatch: {imported}"
  let owned := (env.constants.toList.filterMap fun (constantName, info) => do
    let index ← env.getModuleIdxFor? constantName
    if modules.contains moduleNames[index.toNat]!.toString then some (constantName, info) else none).mergeSort
      (fun left right => left.1.toString ≤ right.1.toString)
  unless !owned.isEmpty do throwError "empty surface-normal declaration inventory"
  for moduleName in modules do
    unless owned.any (fun (constantName, _) => match env.getModuleIdxFor? constantName with
      | some index => moduleNames[index.toNat]!.toString == moduleName
      | none => false) do throwError "surface-normal module has no declaration: {moduleName}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let (all, graph) ← match dependencyGraph env (owned.map Prod.fst) with
    | .ok result => pure result
    | .error error => throwError error
  for constantName in all.toList do
    let some info := env.find? constantName | throwError "missing reached declaration {constantName}"
    unless !info.isUnsafe && !info.isPartial do throwError "unsafe or partial logical dependency: {constantName}"
    match info with
    | .axiomInfo _ => unless allowed.contains constantName do throwError "nonstandard axiom: {constantName}"
    | .opaqueInfo _ =>
      unless (info.value? (allowOpaque := true)).isSome do throwError "opaque body unavailable: {constantName}"
    | _ => pure ()
  let mut inventory : Array Json := #[]
  for (constantName, info) in owned do
    match info with
    | .axiomInfo _ => throwError "axiom owned by surface-normal lane: {constantName}"
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
      unless (info.value? (allowOpaque := true)).isSome do throwError "owned body unavailable: {constantName}"
    | _ => pure ()
    let axioms := (← collectAxioms constantName).toList.mergeSort (·.toString ≤ ·.toString)
    unless axioms.all allowed.contains do throwError "nonstandard owned axiom closure: {constantName}: {axioms}"
    inventory := inventory.push (Json.mkObj [
      ("name", toJson constantName.toString), ("axioms", toJson (axioms.map Name.toString))])
  let contacts : List (Name × List Name) := [
    (``Navier.FreeSurfaceResponseSurfaceNormalSource.Producer.original_words_successful,
      [``Navier.FreeSurfaceResponseSurfaceNormalSource.Evaluation.successful,
       ``Navier.FreeSurfaceResponseSurfaceNormalSource.Admission.successful,
       ``Navier.FreeSurfaceResponseSurfaceNormalSource.Reconstruction.successful,
       ``Navier.FreeSurfaceResponseSurfaceNormalSource.PhysicalAssembly.successful,
       ``Navier.FreeSurfaceResponseSurfaceNormalSource.Rate.call,
       ``NavierFreeSurfaceResponseSurfaceNormalSource.free_surface.response.surface_normal.kernel.admit_words,
       ``NavierFreeSurfaceResponseSurfaceNormalSource.free_surface.response.surface_normal.kernel.rate_numerator,
       ``NavierFreeSurfaceResponseSurfaceNormalSource.free_surface.response.surface_normal.kernel.reconstruct,
       ``NavierFreeSurfaceResponseSurfaceNormalSource.free_surface.response.surface_normal.kernel.assemble,
       ``NavierFreeSurfaceResponseSurfaceNormalSource.free_surface.response.surface_normal.kernel.evaluate]),
    (``Navier.FreeSurfaceResponseSurfaceNormalSource.Producer.continuum_bounds_successful,
      [``Navier.FreeSurfaceResponseSurfaceNormalSource.Producer.original_words_successful,
       ``Navier.FreeSurfaceResponseSurfaceNormalSource.Producer.current_readout_successful,
       ``Navier.FreeSurfaceResponseSurfaceNormalSource.OriginalWords.current_readout_denotation,
       ``Navier.FreeSurfaceResponse.SurfaceNormalBalance.balance_center_bound,
       ``Navier.FreeSurfaceResponse.SurfaceNormalBalance.bulk_reference_bound]),
    (``Navier.FreeSurfaceResponseSurfaceNormalSource.Producer.nonzero_sign_successful,
      [``Navier.FreeSurfaceResponseSurfaceNormalSource.Producer.original_words_successful,
       ``Navier.FreeSurfaceResponseSurfaceNormalSource.OriginalWords.row_diagnostic_sign])]
  for (root, required) in contacts do
    let reached ← match reachable graph [root] with
      | .ok result => pure result
      | .error error => throwError error
    for contact in required do
      unless reached.contains contact do throwError "missing source contact {root}: {contact}"
  logInfo m!"SURFACE_NORMAL_SOURCE_AUDIT {(Json.mkObj [
    ("status", toJson "PASS"), ("modules", toJson modules),
    ("owned_count", toJson owned.length), ("reached_count", toJson all.size),
    ("inventory", Json.arr inventory)]).compress}"

end NavierSurfaceNormalSourceAudit

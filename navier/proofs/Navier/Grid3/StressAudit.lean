import Lean.Util.CollectAxioms
import Navier.Grid3.StressWork

/-! Exhaustive mathematical stress inventory and transitive type/value audit.
The elaboration-time auditor is outside the logical roots. Source contacts below
are the existing Layout3 topology, not the pending stress-provider source lane. -/

namespace Navier.Grid3.StressAudit

open Lean Elab Command

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private def typeValue (info : ConstantInfo) : NameSet :=
  info.type.getUsedConstantsAsSet ++ match info.value? (allowOpaque := true) with
    | some value => value.getUsedConstantsAsSet
    | none => {}

private partial def dependencyGraph (env : Environment) (pending : List Name)
    (seen : NameSet := {}) (graph : Std.HashMap Name (List Name) := {}) :
    Except String (NameSet × Std.HashMap Name (List Name)) :=
  match pending with
  | [] => .ok (seen, graph)
  | constantName :: rest =>
    if seen.contains constantName then dependencyGraph env rest seen graph
    else match env.find? constantName with
      | none => .error s!"missing dependency {constantName}"
      | some info =>
        let direct := (typeValue info).toList
        dependencyGraph env (direct ++ rest) (seen.insert constantName) (graph.insert constantName direct)

private partial def reachable (graph : Std.HashMap Name (List Name)) (pending : List Name)
    (seen : NameSet := {}) : Except String NameSet :=
  match pending with
  | [] => .ok seen
  | constantName :: rest =>
    if seen.contains constantName then reachable graph rest seen
    else match graph[constantName]? with
      | none => .error s!"missing cached dependency {constantName}"
      | some direct => reachable graph (direct ++ rest) (seen.insert constantName)

run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let modules : List String := ["Navier.Grid3.StressFlux", "Navier.Grid3.StressWork"]
  let imported := (moduleNames.toList.map Name.toString).filter (·.startsWith "Navier.Grid3.Stress")
  unless imported.mergeSort (· ≤ ·) == modules.mergeSort (· ≤ ·) do
    throwError "mathematical stress imported-module census mismatch: {imported}"
  let owned := (env.constants.toList.filterMap fun (constantName, info) => do
    let index ← env.getModuleIdxFor? constantName
    if modules.contains moduleNames[index.toNat]!.toString then some (constantName, info) else none).mergeSort
      (fun left right => left.1.toString ≤ right.1.toString)
  unless !owned.isEmpty do throwError "empty mathematical stress inventory"
  for moduleName in modules do
    unless owned.any (fun (constantName, _) => match env.getModuleIdxFor? constantName with
      | some index => moduleNames[index.toNat]!.toString == moduleName
      | none => false) do throwError "owned module absent: {moduleName}"
  let allowed : List Name := [``Classical.choice, ``Quot.sound, ``propext]
  let (all, graph) ← match dependencyGraph env (owned.map Prod.fst) with
    | .ok result => pure result
    | .error error => throwError error
  for constantName in all.toList do
    let some info := env.find? constantName | throwError "missing reached declaration {constantName}"
    unless !info.isUnsafe && !info.isPartial do
      throwError "unsafe or partial logical dependency: {constantName}"
    match info with
    | .axiomInfo _ => unless allowed.contains constantName do throwError "nonstandard axiom: {constantName}"
    | .opaqueInfo _ =>
      unless (info.value? (allowOpaque := true)).isSome do throwError "opaque body unavailable: {constantName}"
    | _ => pure ()
  let mut inventory : Array Json := #[]
  for (constantName, info) in owned do
    match info with
    | .axiomInfo _ => throwError "axiom in mathematical stress modules: {constantName}"
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
      unless (info.value? (allowOpaque := true)).isSome do throwError "owned value unavailable: {constantName}"
    | _ => pure ()
    let axioms := (← collectAxioms constantName).toList.mergeSort (·.toString ≤ ·.toString)
    unless axioms.all allowed.contains do throwError "nonstandard owned axiom closure: {constantName}: {axioms}"
    let principal ← liftTermElabM <| withOptions (fun options => options.setBool `pp.fullNames true)
      (Meta.ppExpr info.type)
    inventory := inventory.push (Json.mkObj [
      ("name", toJson constantName.toString), ("principal_type", toJson principal.pretty),
      ("axioms", toJson (axioms.map Name.toString)),
      ("direct_type_value_constants", toJson ((graph[constantName]!).map Name.toString))])
  let contacts : List (Name × List Name) := [
    (``Navier.Grid3.StressFlux.force_closure,
      [``Navier.Grid3.StressFlux.force_compatible_component,
       ``Navier.Grid3.PeriodicCurlHodge.mixed_commute,
       ``Navier.Grid3.Translations.neighbor_commute,
       ``Navier.Grid3.Stencils.viscosity_rhs_encode,
       ``Navier.Grid3.Stencils.gradient_encode,
       ``NavierGrid3Source.cartesian.grid3.layout.Layout3.neighbor]),
    (``Navier.Grid3.StressWork.strain_identity,
      [``Navier.Grid3.PeriodicCurlHodge.mixed_product,
       ``Navier.Grid3.PeriodicCurlHodge.difference_norm,
       ``Navier.Grid3.Stencils.divergence_stencil]),
    (``Navier.Grid3.StressWork.dissipation_decomposition,
      [``Navier.Grid3.StressWork.stored_coefficient_split,
       ``Navier.Grid3.StressFlux.coefficient,
       ``Navier.Grid3.Viscosity.dissipation_components,
       ``Navier.Grid3.StressWork.strain_identity]),
    (``Navier.Grid3.StressWork.work_identity,
      [``Navier.Grid3.StressFlux.force_closure,
       ``Navier.Grid3.StressWork.centered_work,
       ``Navier.Grid3.Viscosity.work,
       ``Navier.Grid3.FaceTable.model_pairing,
       ``Navier.Grid3.StressWork.dissipation_decomposition]),
    (``Navier.Grid3.StressWork.pressurePower_gauge,
      [``Navier.Grid3.FaceTable.model_divergence_total])]
  for (root, required) in contacts do
    unless owned.any (fun row => row.1 == root) do throwError "unowned contact root: {root}"
    let reached ← match reachable graph [root] with
      | .ok result => pure result
      | .error error => throwError error
    for contact in required do
      unless reached.contains contact do throwError "missing source contact {root}: {contact}"
  let auditor := env.constants.toList.filter (fun (constantName, _) => !env.isImportedConst constantName)
  for (constantName, _) in auditor do
    if all.contains constantName then throwError "logical root reaches auditor: {constantName}"
  let report := Json.mkObj [
    ("status", toJson "PASS"), ("modules", toJson modules),
    ("scope", toJson "exact-real arbitrary fields on existing admitted Layout3; no native rounded stress or new source-provider claim"),
    ("owned_count", toJson owned.length), ("reached_count", toJson all.size),
    ("inventory", Json.arr inventory),
    ("contacts", toJson (contacts.map fun (root, targets) => (root.toString, targets.map Name.toString))),
    ("auditor_outside_logical_roots", toJson (auditor.map (fun row => row.1.toString)))]
  logInfo m!"GRID3_STRESS_AUDIT {report.compress}"

end Navier.Grid3.StressAudit

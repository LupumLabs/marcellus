import Lean.Util.CollectAxioms
import Navier.FreeSurfaceResponseDetail.Regressions

/-! Complete new-consumer value/type and axiom closure, with source contacts.
This auditor establishes logical closure, not live native source qualification.
-/

namespace NavierDetailPhysicalAudit

open Lean Elab Command

set_option autoImplicit false
set_option warningAsError true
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
  let modules := ["Navier.FreeSurfaceResponseDetail.Polynomial",
    "Navier.FreeSurfaceResponseDetail.Observation", "Navier.FreeSurfaceResponseDetail.Regressions"]
  let moduleNames := env.header.moduleNames
  let imported := (moduleNames.toList.map Name.toString).filter
    (fun constantName => constantName.startsWith "Navier.FreeSurfaceResponseDetail.")
  unless imported.mergeSort (· ≤ ·) == modules.mergeSort (· ≤ ·) do
    throwError "physical consumer module census mismatch: {imported}"
  let owned := env.constants.toList.filterMap fun (constantName, info) => do
    let index ← env.getModuleIdxFor? constantName
    if modules.contains moduleNames[index.toNat]!.toString then some (constantName, info) else none
  unless !owned.isEmpty do throwError "empty physical consumer inventory"
  let allowed : List Name := [``Classical.choice, ``Quot.sound, ``propext]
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
    | .axiomInfo _ => throwError "axiom in physical consumer: {constantName}"
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
      unless (info.value? (allowOpaque := true)).isSome do throwError "owned body unavailable: {constantName}"
    | _ => pure ()
    let axioms := (← collectAxioms constantName).toList.mergeSort (·.toString ≤ ·.toString)
    unless axioms.all allowed.contains do throwError "nonstandard axiom closure: {constantName}: {axioms}"
    inventory := inventory.push (Json.mkObj [
      ("name", toJson constantName.toString), ("axioms", toJson (axioms.map Name.toString))])
  let contacts : List (Name × List Name) := [
    (``Navier.FreeSurfaceResponseDetail.actual_capture_endpoint,
      [``Navier.FreeSurfaceResponseDetailSource.Capture.capture_call,
       ``NavierFreeSurfaceResponseDetailSource.free_surface.response.detail.DetailTransfer.capture,
       ``Navier.FreeSurfaceResponseDetailSource.WordPartition.retained]),
    (``Navier.FreeSurfaceResponseDetail.poloidal_contact,
      [``Navier.FreeSurfaceResponse.FiniteObservation.polynomial,
       ``Navier.FreeSurfaceResponse.IntegratedLegendre.poloidal_first_eight]),
    (``Navier.FreeSurfaceResponseDetail.captured_switch,
      [``Navier.FreeSurfaceResponseDetailSource.Capture.capture_call,
       ``Navier.FreeSurfaceResponseSource.Capture.receipt_call,
       ``Navier.FreeSurfaceResponseResidualSource.StoredPressureObservation.same_state_unequal_rates,
       ``Navier.FreeSurfaceResponseDetail.copied_pressure_partition,
       ``Navier.FreeSurfaceResponseDetail.successor_same_state]),
    (``Navier.FreeSurfaceResponseDetail.switch_radius,
      [``Navier.FreeSurfaceResponseDetail.switch_identity,
       ``Navier.FreeSurfaceResponseResidualSource.StoredPressureObservation.rawPressure,
       ``Navier.FreeSurfaceResponseResidualSource.StoredPressureObservation.rawNormalStress])]
  for (root, required) in contacts do
    let reached ← match reachable graph [root] with
      | .ok result => pure result
      | .error error => throwError error
    for contact in required do
      unless reached.contains contact do throwError "missing physical/source contact {root}: {contact}"
  logInfo m!"DETAIL_PHYSICAL_AUDIT {(Json.mkObj [
    ("status", toJson "PASS"), ("modules", toJson modules),
    ("owned_count", toJson owned.length), ("reached_count", toJson all.size),
    ("inventory", Json.arr inventory)]).compress}"

end NavierDetailPhysicalAudit

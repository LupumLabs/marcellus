import Lean.Util.CollectAxioms
import Navier.FreeSurfaceResponseDetailSource.Capture
import Navier.FreeSurfaceResponseDetailSource.MaskComposition
import Navier.FreeSurfaceResponseDetailSource.HistoryMatch

/-! Exhaustive type/value, axiom and source-contact audit of this selected slice.
The elaboration-time auditor is outside the logical source and consumer roots. -/

namespace NavierDetailSourceAudit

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
  let moduleNames := env.header.moduleNames
  let modules : List String := [
    "Navier.FreeSurfaceResponseDetailSource.TypesExternal",
    "Navier.FreeSurfaceResponseDetailSource.Types",
    "Navier.FreeSurfaceResponseDetailSource.FunsExternal",
    "Navier.FreeSurfaceResponseDetailSource.Funs",
    "Navier.FreeSurfaceResponseDetailSource.ArrayFacts",
    "Navier.FreeSurfaceResponseDetailSource.WordPartition",
    "Navier.FreeSurfaceResponseDetailSource.Commit",
    "Navier.FreeSurfaceResponseDetailSource.Capture",
    "Navier.FreeSurfaceResponseDetailSource.MaskComposition",
    "Navier.FreeSurfaceResponseDetailSource.HistoryMatch"]
  let imported := (moduleNames.toList.map Name.toString).filter
    (·.startsWith "Navier.FreeSurfaceResponseDetailSource.")
  unless imported.mergeSort (· ≤ ·) == modules.mergeSort (· ≤ ·) do
    throwError "selected source imported-module census mismatch: {imported}"
  let owned := (env.constants.toList.filterMap fun (constantName, info) => do
    let index ← env.getModuleIdxFor? constantName
    if modules.contains moduleNames[index.toNat]!.toString then some (constantName, info) else none).mergeSort
      (fun left right => left.1.toString ≤ right.1.toString)
  unless !owned.isEmpty do throwError "empty selected source inventory"
  for moduleName in modules do
    unless owned.any (fun (constantName, _) => match env.getModuleIdxFor? constantName with
      | some index => moduleNames[index.toNat]!.toString == moduleName
      | none => false) do throwError "selected module has no owned declaration: {moduleName}"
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
    | .axiomInfo _ => throwError "axiom in selected source or consumers: {constantName}"
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
      unless (info.value? (allowOpaque := true)).isSome do throwError "owned value unavailable: {constantName}"
    | _ => pure ()
    let axioms := (← collectAxioms constantName).toList.mergeSort (·.toString ≤ ·.toString)
    unless axioms.all allowed.contains do throwError "nonstandard owned axiom closure: {constantName}: {axioms}"
    inventory := inventory.push (Json.mkObj [
      ("name", toJson constantName.toString), ("axioms", toJson (axioms.map Name.toString))])
  let contacts : List (Name × List Name) := [
    (``Navier.FreeSurfaceResponseDetailSource.WordPartition.split_call,
      [``NavierFreeSurfaceResponseDetailSource.free_surface.response.detail.words.split_vertical_words]),
    (``Navier.FreeSurfaceResponseDetailSource.Capture.capture_call,
      [``NavierFreeSurfaceResponseDetailSource.free_surface.response.detail.DetailTransfer.capture,
       ``NavierFreeSurfaceResponseDetailSource.free_surface.response.words.Receipt.capture,
       ``Navier.FreeSurfaceResponseDetailSource.WordPartition.split_call]),
    (``Navier.FreeSurfaceResponseDetailSource.Commit.history_call,
      [``NavierFreeSurfaceResponseDetailSource.free_surface.response.detail.CommitHistory.new]),
    (``Navier.FreeSurfaceResponseDetailSource.Commit.commit_call,
      [``NavierFreeSurfaceResponseDetailSource.free_surface.response.Prepared.commit,
       ``NavierFreeSurfaceResponseDetailSource.free_surface.response.detail.CommitHistory.new]),
    (``Navier.FreeSurfaceResponseDetailSource.HistoryMatch.matches_true_iff,
      [``NavierFreeSurfaceResponseDetailSource.free_surface.response.detail.CommitHistory.matches,
       ``NavierFreeSurfaceResponseDetailSource.free_surface.response.detail.same_values,
       ``NavierFreeSurfaceResponseDetailSource.free_surface.response.detail.same_loads])]
  for (root, required) in contacts do
    let reached ← match reachable graph [root] with
      | .ok result => pure result
      | .error error => throwError error
    for contact in required do
      unless reached.contains contact do throwError "missing source contact {root}: {contact}"
  let report := Json.mkObj [
    ("status", toJson "PASS"), ("modules", toJson modules),
    ("owned_count", toJson owned.length), ("reached_count", toJson all.size),
    ("inventory", Json.arr inventory),
    ("contacts", toJson (contacts.map fun (root, targets) => (root.toString, targets.map Name.toString)))]
  logInfo m!"DETAIL_SOURCE_AUDIT {report.compress}"

end NavierDetailSourceAudit

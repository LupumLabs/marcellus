import Lean.Util.CollectAxioms
import Navier.FreeSurfaceResponseDetailBoundSource.Producer

/-! Complete new-lane value/type closure and actual source-contact census.
Native custody and the finite-model boundary are recorded separately. -/

namespace NavierDetailBoundSourceAudit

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
  | [] => .ok (seen,graph)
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
  let namespacePrefix := "Navier.FreeSurfaceResponseDetailBoundSource."
  let localModules := ["Types","FunsExternal","Funs","ResultFacts","Quotients",
    "SharedArithmetic","WordMeaning","Powers","ScaledShape","Context","Admission",
    "Assembly","Monomials","ReconstructionTerms","JetPhysical","Evaluation",
    "CapturedWords","ShapeJets","LoopFacts","Rate","Reconstruction","PhysicalAssembly","Producer"]
  let modules := localModules.map (namespacePrefix ++ ·) ++ ["Navier.FreeSurfaceResponseDetail.ExactComponents"]
  let moduleNames := env.header.moduleNames
  let imported := (moduleNames.toList.map Name.toString).filter (·.startsWith namespacePrefix)
  unless imported.mergeSort (· ≤ ·) == (localModules.map (namespacePrefix ++ ·)).mergeSort (· ≤ ·) do
    throwError "detail-bound imported-module census mismatch: {imported}"
  let owned := (env.constants.toList.filterMap fun (constantName,info) => do
    let index ← env.getModuleIdxFor? constantName
    if modules.contains moduleNames[index.toNat]!.toString then some (constantName,info) else none).mergeSort
      (fun left right => left.1.toString ≤ right.1.toString)
  unless !owned.isEmpty do throwError "empty detail-bound declaration inventory"
  for moduleName in modules do
    unless owned.any (fun (constantName,_) => match env.getModuleIdxFor? constantName with
      | some index => moduleNames[index.toNat]!.toString == moduleName
      | none => false) do throwError "detail-bound module has no owned declaration: {moduleName}"
  let allowed : List Name := [``Classical.choice,``Quot.sound,``propext]
  let (all,graph) ← match dependencyGraph env (owned.map Prod.fst) with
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
  for (constantName,info) in owned do
    match info with
    | .axiomInfo _ => throwError "axiom owned by detail-bound lane: {constantName}"
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
      unless (info.value? (allowOpaque := true)).isSome do throwError "owned body unavailable: {constantName}"
    | _ => pure ()
    let axioms := (← collectAxioms constantName).toList.mergeSort (·.toString ≤ ·.toString)
    unless axioms.all allowed.contains do throwError "nonstandard owned axiom closure: {constantName}: {axioms}"
    inventory := inventory.push (Json.mkObj [
      ("name",toJson constantName.toString),("axioms",toJson (axioms.map Name.toString))])
  let contacts : List (Name × List Name) := [
    (``Navier.FreeSurfaceResponseDetailBoundSource.Producer.components_successful,
      [``Navier.FreeSurfaceResponseDetailBoundSource.Evaluation.successful,
       ``Navier.FreeSurfaceResponseDetailBoundSource.Admission.successful,
       ``Navier.FreeSurfaceResponseDetailBoundSource.Reconstruction.successful,
       ``Navier.FreeSurfaceResponseDetailBoundSource.PhysicalAssembly.assembled_captured,
       ``Navier.FreeSurfaceResponseDetailBoundSource.JetPhysical.captured,
       ``Navier.FreeSurfaceResponseDetail.captured_discarded]),
    (``Navier.FreeSurfaceResponseDetailBoundSource.Producer.switch_radius_successful,
      [``Navier.FreeSurfaceResponseDetailBoundSource.Producer.component_radii_successful,
       ``Navier.FreeSurfaceResponseDetail.switch_radius,
       ``Navier.FreeSurfaceResponseDetailBoundSource.Assembly.assemble_radii,
       ``Navier.FreeSurfaceResponseDetailBoundSource.ShapeJets.shape_jets_successful,
       ``Navier.FreeSurfaceResponseDetailBoundSource.Rate.successful,
       ``Navier.FreeSurfaceResponseDetailBoundSource.ScaledShape.coefficient_integral_successful,
       ``Navier.FreeSurfaceResponseDetailBoundSource.SharedArithmetic.signed_multiply_call,
       ``NavierFreeSurfaceResponseDetailBoundSource.free_surface.response.observation_bound.DetailDepth.from_bits,
       ``NavierFreeSurfaceResponseDetailBoundSource.free_surface.response.observation_bound.kernel.admit_words,
       ``NavierFreeSurfaceResponseDetailBoundSource.free_surface.response.observation_bound.kernel.rate_numerator,
       ``NavierFreeSurfaceResponseDetailBoundSource.free_surface.response.observation_bound.kernel.shape_jets,
       ``NavierFreeSurfaceResponseDetailBoundSource.free_surface.response.observation_bound.kernel.reconstruct,
       ``NavierFreeSurfaceResponseDetailBoundSource.free_surface.response.observation_bound.kernel.assemble,
       ``NavierFreeSurfaceResponseDetailBoundSource.free_surface.response.observation_bound.kernel.evaluate]),
    (``Navier.FreeSurfaceResponseDetailBoundSource.Producer.signed_switch_successful,
      [``Navier.FreeSurfaceResponseDetail.switch_identity,
       ``Navier.FreeSurfaceResponseDetailBoundSource.Assembly.assemble_jumps])]
  for (root,required) in contacts do
    let reached ← match reachable graph [root] with
      | .ok result => pure result
      | .error error => throwError error
    for contact in required do
      unless reached.contains contact do throwError "missing source contact {root}: {contact}"
  logInfo m!"DETAIL_BOUND_SOURCE_AUDIT {(Json.mkObj [
    ("status",toJson "PASS"),("modules",toJson modules),
    ("owned_count",toJson owned.length),("reached_count",toJson all.size),
    ("inventory",Json.arr inventory)]).compress}"

end NavierDetailBoundSourceAudit

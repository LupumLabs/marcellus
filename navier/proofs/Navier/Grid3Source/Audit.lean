import Lean.Util.CollectAxioms
import Navier.Grid3Source.StressCoefficients
import Navier.Channel3.Admission
import Navier.Channel3.SourceBridge
import Navier.Channel3.Certificate.SourceGeometry

/-! Exhaustive source/consumer type-and-value closure. The elaboration-time
auditor is outside the logical roots; source custody is checked separately. -/

namespace Navier.Grid3Source.Audit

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
  let modules : List String := [
    "Navier.Grid3Source.Types", "Navier.Grid3Source.Funs", "Navier.Grid3.Indexing",
    "Navier.Grid3.Admission", "Navier.Grid3.FaceTable", "Navier.Grid3.PressureKernel",
    "Navier.Grid3.Viscosity", "Navier.Grid3.Translations", "Navier.Grid3.Stencils",
    "Navier.Grid3.MomentumStencil", "Navier.Grid3.MomentumTransport", "Navier.Grid3.PeriodicCurlHodge",
    "Navier.Grid3.StressFlux", "Navier.Grid3.StressWork",
    "Navier.Arithmetic.FiniteDecoding", "Navier.Arithmetic.ShiftedLimb",
    "Navier.Arithmetic.DecodedProduct", "Navier.Arithmetic.Subtract", "Navier.Arithmetic.Signed",
    "Navier.Arithmetic.TripleCapacity", "Navier.Arithmetic.TripleAdmission",
    "Navier.Arithmetic.TripleProduct", "Navier.Arithmetic.TripleSigned",
    "Navier.Arithmetic.TripleRow", "Navier.Arithmetic.MomentumAssembly",
    "Navier.Channel3AccuracySource.TypesExternal", "Navier.Channel3AccuracySource.Types",
    "Navier.Channel3AccuracySource.FunsExternal", "Navier.Channel3AccuracySource.Funs",
    "Navier.Channel3.Indexing", "Navier.Channel3.Admission", "Navier.Channel3.SourceBridge",
    "Navier.Channel3.Certificate.SourceGeometry",
    "Navier.Grid3Source.StressIncidence", "Navier.Grid3Source.StressCoefficients"]
  let sourceModules : List String := ["Navier.Grid3Source.Types", "Navier.Grid3Source.Funs",
    "Navier.Grid3Source.StressIncidence", "Navier.Grid3Source.StressCoefficients",
    "Navier.Grid3.StressFlux", "Navier.Grid3.StressWork"]
  let imported := (moduleNames.toList.map Name.toString).filter (fun moduleName =>
    moduleName.startsWith "Navier.Grid3Source." || moduleName.startsWith "Navier.Grid3.Stress")
  unless imported.mergeSort (· ≤ ·) == sourceModules.mergeSort (· ≤ ·) do
    throwError "stress source imported-module census mismatch: {imported}"
  let owned := (env.constants.toList.filterMap fun (constantName, info) => do
    let index ← env.getModuleIdxFor? constantName
    if modules.contains moduleNames[index.toNat]!.toString then some (constantName, info) else none).mergeSort
      (fun left right => left.1.toString ≤ right.1.toString)
  unless !owned.isEmpty do throwError "empty stress source inventory"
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
    | .axiomInfo _ => throwError "axiom in stress source modules: {constantName}"
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
      unless (info.value? (allowOpaque := true)).isSome do throwError "owned value unavailable: {constantName}"
    | _ => pure ()
    let axioms := (← collectAxioms constantName).toList.mergeSort (·.toString ≤ ·.toString)
    unless axioms.all allowed.contains do throwError "nonstandard owned axiom closure: {constantName}: {axioms}"
    let direct := ((graph[constantName]!).map Name.toString).mergeSort (· ≤ ·)
    inventory := inventory.push (Json.mkObj [
      ("name", toJson constantName.toString),
      ("type_hash", toJson (toString info.type.hash)),
      ("value_hash", toJson ((info.value? (allowOpaque := true)).map (fun value => toString value.hash))),
      ("axioms", toJson (axioms.map Name.toString)),
      ("direct_type_value_count", toJson direct.length),
      ("direct_type_value_hash", toJson (toString (hash direct)))])
  let sourceRoots : List Name := [
    ``NavierGrid3Source.cartesian.grid3.layout.Layout3.cell_index,
    ``NavierGrid3Source.cartesian.grid3.layout.Layout3.coordinates,
    ``NavierGrid3Source.cartesian.grid3.layout.Layout3.neighbor,
    ``NavierGrid3Source.cartesian.grid3.layout.Layout3.face_index,
    ``NavierGrid3Source.cartesian.grid3.layout.Layout3.new,
    ``NavierGrid3Source.cartesian.grid3.stencil.MomentumStencil3.new,
    ``NavierGrid3Source.cartesian.grid3.stencil.MomentumStencil3.impl.face,
    ``NavierGrid3Source.cartesian.grid3.stencil.MomentumStencil3.impl.component,
    ``NavierGrid3Source.cartesian.grid3.stencil.MomentumStencil3.impl.tail,
    ``NavierGrid3Source.cartesian.grid3.stencil.MomentumStencil3.impl.head,
    ``NavierGrid3Source.cartesian.grid3.stencil.MomentumStencil3.impl.ahead,
    ``NavierGrid3Source.cartesian.grid3.stencil.MomentumStencil3.impl.back,
    ``NavierGrid3Source.cartesian.grid3.stress.velocity_pair,
    ``NavierGrid3Source.cartesian.grid3.stress.force_sites,
    ``NavierGrid3Source.cartesian.grid3.stress.StressDifference3.impl.positive,
    ``NavierGrid3Source.cartesian.grid3.stress.StressDifference3.impl.negative,
    ``NavierGrid3Source.cartesian.grid3.stress.StressForceSites3.impl.component,
    ``NavierGrid3Source.cartesian.grid3.stress.StressForceSites3.impl.tail,
    ``NavierGrid3Source.cartesian.grid3.stress.StressForceSites3.impl.head,
    ``NavierGrid3Source.cartesian.grid3.stress.StressForceSites3.impl.back,
    ``NavierGrid3Source.cartesian.stokes3.stress.words.coefficient_terms]
  let retainedRoots : List Name := [
    ``NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.new,
    ``NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.impl.shape,
    ``NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.impl.cells,
    ``NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.impl.normal_faces,
    ``NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face_count,
    ``NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.cell_index,
    ``NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.coordinates,
    ``NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face_index,
    ``NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face,
    ``NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.component_neighbor,
    ``NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.wall,
    ``NavierGrid3Source.cartesian.channel3.layout.ChannelFace3.impl.axis,
    ``NavierGrid3Source.cartesian.channel3.layout.ChannelFace3.impl.tail,
    ``NavierGrid3Source.cartesian.channel3.layout.ChannelFace3.impl.head,
    ``NavierGrid3Source.cartesian.channel3.advection_layout.ChannelLayout3.centered_boundary]
  let contacts : List (Name × List Name) := [
    (``Navier.Grid3.cell_index_spec, [``NavierGrid3Source.cartesian.grid3.layout.Layout3.cell_index]),
    (``Navier.Grid3.coordinates_spec, [``NavierGrid3Source.cartesian.grid3.layout.Layout3.coordinates]),
    (``Navier.Grid3.neighbor_spec, [``NavierGrid3Source.cartesian.grid3.layout.Layout3.neighbor]),
    (``Navier.Grid3.face_index_spec, [``NavierGrid3Source.cartesian.grid3.layout.Layout3.face_index]),
    (``Navier.Grid3.layout_new_total, [``NavierGrid3Source.cartesian.grid3.layout.Layout3.new]),
    (``Navier.Grid3.MomentumStencil.new_spec, [``NavierGrid3Source.cartesian.grid3.stencil.MomentumStencil3.new]),
    (``Navier.Grid3.MomentumStencil.getters_retain, [``NavierGrid3Source.cartesian.grid3.stencil.MomentumStencil3.impl.face]),
    (``Navier.Grid3.MomentumStencil.getters_retain, [``NavierGrid3Source.cartesian.grid3.stencil.MomentumStencil3.impl.component]),
    (``Navier.Grid3.MomentumStencil.getters_retain, [``NavierGrid3Source.cartesian.grid3.stencil.MomentumStencil3.impl.tail]),
    (``Navier.Grid3.MomentumStencil.getters_retain, [``NavierGrid3Source.cartesian.grid3.stencil.MomentumStencil3.impl.head]),
    (``Navier.Grid3.MomentumStencil.getters_retain, [``NavierGrid3Source.cartesian.grid3.stencil.MomentumStencil3.impl.ahead]),
    (``Navier.Grid3.MomentumStencil.getters_retain, [``NavierGrid3Source.cartesian.grid3.stencil.MomentumStencil3.impl.back]),
    (``Navier.Grid3Source.StressIncidence.velocity_pair_source, [``NavierGrid3Source.cartesian.grid3.stress.velocity_pair]),
    (``Navier.Grid3Source.StressIncidence.force_sites_source, [``NavierGrid3Source.cartesian.grid3.stress.force_sites]),
    (``Navier.Grid3Source.StressIncidence.pair_getters, [``NavierGrid3Source.cartesian.grid3.stress.StressDifference3.impl.positive]),
    (``Navier.Grid3Source.StressIncidence.pair_getters, [``NavierGrid3Source.cartesian.grid3.stress.StressDifference3.impl.negative]),
    (``Navier.Grid3Source.StressIncidence.sites_getters, [``NavierGrid3Source.cartesian.grid3.stress.StressForceSites3.impl.component]),
    (``Navier.Grid3Source.StressIncidence.sites_getters, [``NavierGrid3Source.cartesian.grid3.stress.StressForceSites3.impl.tail]),
    (``Navier.Grid3Source.StressIncidence.sites_getters, [``NavierGrid3Source.cartesian.grid3.stress.StressForceSites3.impl.head]),
    (``Navier.Grid3Source.StressIncidence.sites_getters, [``NavierGrid3Source.cartesian.grid3.stress.StressForceSites3.impl.back]),
    (``Navier.Grid3Source.StressCoefficients.coefficient_terms_source, [``NavierGrid3Source.cartesian.stokes3.stress.words.coefficient_terms]),
    (``Navier.Grid3Source.StressIncidence.source_force_closure,
      [``NavierGrid3Source.cartesian.grid3.stress.velocity_pair,
       ``NavierGrid3Source.cartesian.grid3.stress.force_sites,
       ``Navier.Grid3.StressFlux.force_closure,
       ``Navier.Grid3.Translations.neighbor_commute]),
    (``Navier.Grid3Source.StressIncidence.source_work_identity,
      [``Navier.Grid3Source.StressIncidence.sourceForce_eq,
       ``Navier.Grid3.StressWork.work_identity,
       ``Navier.Grid3.FaceTable.model_pairing]),
    (``Navier.Grid3Source.StressCoefficients.evaluation_success,
      [``NavierGrid3Source.cartesian.stokes3.stress.words.coefficient_terms,
       ``Navier.SourceProofs.Arithmetic.TripleRow.evaluate_admitted,
       ``Navier.SourceProofs.Arithmetic.TripleRow.successful_rational]),
    (``Navier.Grid3Source.StressCoefficients.source_force_with_original_coefficients,
      [``Navier.Grid3Source.StressIncidence.source_force_closure,
       ``Navier.Grid3Source.StressCoefficients.wordCoefficient_eq,
       ``NavierGrid3Source.cartesian.stokes3.stress.words.coefficient_terms]),
    (``Navier.Grid3Source.StressCoefficients.source_work_with_original_coefficients,
      [``Navier.Grid3Source.StressIncidence.source_signed_work,
       ``Navier.Grid3.StressWork.signed_work_account,
       ``Navier.Grid3Source.StressCoefficients.wordCoefficient_eq,
       ``NavierGrid3Source.cartesian.stokes3.stress.words.coefficient_terms]),
    (``Navier.Grid3Source.StressCoefficients.source_dissipation_decomposition,
      [``Navier.Grid3.StressWork.dissipation_decomposition,
       ``Navier.Grid3.StressWork.strain_identity,
       ``Navier.Grid3Source.StressCoefficients.wordCoefficient_eq]),
    (``Navier.Channel3.layout_new_total,
      [``NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.new]),
    (``Navier.Channel3.SourceBridge.layout_getters,
      [``NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.impl.shape]),
    (``Navier.Channel3.SourceBridge.layout_getters,
      [``NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.impl.cells]),
    (``Navier.Channel3.SourceBridge.layout_getters,
      [``NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.impl.normal_faces]),
    (``Navier.Channel3.SourceBridge.layout_getters,
      [``NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face_count]),
    (``Navier.Channel3.cell_index_spec,
      [``NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.cell_index]),
    (``Navier.Channel3.coordinates_spec,
      [``NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.coordinates]),
    (``Navier.Channel3.Certificate.SourceGeometry.face_index_call,
      [``NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face_index]),
    (``Navier.Channel3.Certificate.SourceGeometry.face_call,
      [``NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face]),
    (``Navier.Channel3.Certificate.SourceGeometry.component_neighbor_call,
      [``NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.component_neighbor]),
    (``Navier.Channel3.Certificate.SourceGeometry.wall_call,
      [``NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.wall]),
    (``Navier.Channel3.SourceBridge.face_getters,
      [``NavierGrid3Source.cartesian.channel3.layout.ChannelFace3.impl.axis]),
    (``Navier.Channel3.SourceBridge.face_getters,
      [``NavierGrid3Source.cartesian.channel3.layout.ChannelFace3.impl.tail]),
    (``Navier.Channel3.SourceBridge.face_getters,
      [``NavierGrid3Source.cartesian.channel3.layout.ChannelFace3.impl.head]),
    (``Navier.Channel3.Certificate.SourceGeometry.centered_boundary_call,
      [``NavierGrid3Source.cartesian.channel3.advection_layout.ChannelLayout3.centered_boundary]),
    (``Navier.Channel3.SourceBridge.equality_contact,
      [``NavierGrid3Source.cartesian.grid3.Axis3.Insts.CoreCmpPartialEqAxis3.eq])]
  for sourceRoot in sourceRoots ++ retainedRoots do
    unless contacts.any (fun (_, required) => required.contains sourceRoot) do
      throwError "selected source root has no proof contact: {sourceRoot}"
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
    ("scope", toJson "actual integer-provider and original-word coefficient calls composed with arbitrary-field exact-real force/work; native floating and continuum outputs excluded"),
    ("compatibility_scope", toJson "retained Channel3 source with fresh constructor, indexing and source-bridge checks; no claim that all downstream Channel3 modules were rechecked"),
    ("owned_count", toJson owned.length), ("reached_count", toJson all.size),
    ("inventory_encoding", toJson "complete owned-name/axiom census with pinned-Lean type, value and sorted dependency-list hashes; these diagnostic hashes are not proof authority; source/object SHA256 custody is separate"),
    ("inventory", Json.arr inventory), ("source_roots", toJson (sourceRoots.map Name.toString)),
    ("retained_roots", toJson (retainedRoots.map Name.toString)),
    ("contacts", toJson (contacts.map fun (root, targets) => (root.toString, targets.map Name.toString))),
    ("auditor_outside_logical_roots", toJson (auditor.map (fun row => row.1.toString)))]
  logInfo m!"GRID3_STRESS_SOURCE_AUDIT {report.compress}"

end Navier.Grid3Source.Audit

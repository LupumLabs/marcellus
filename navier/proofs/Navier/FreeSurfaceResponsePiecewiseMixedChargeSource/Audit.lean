import Lean.Util.CollectAxioms
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Types
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.FunsExternal
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Funs
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CommonCalls
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Interface
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCalls
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCharges
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.AlphaCalls
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.AlphaCharges
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellCalls
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellEvaluation
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeCalls
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeEvaluation
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ChargeNormalization
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusCalls
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusMeaning
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.HistoryConsumer
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Producer
import Navier.FreeSurface.PiecewiseMixedCharge.Charges
import Navier.FreeSurface.PiecewiseMixedCharge.NormalKinetic
import Navier.FreeSurface.PiecewiseMixedCharge.WeakStability
import Navier.FreeSurface.PiecewiseMixedCharge.ModalBounds
import Navier.FreeSurface.PiecewiseMixedCharge.EnergyHistory
import Navier.FreeSurface.PiecewiseMixedCharge.History
import Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra

/-! Complete module-origin inventory and recursive logical type-and-value audit.
Every owned declaration is a traversal root, including private declarations,
concrete external models, unused helpers and emitted functions. Opaque bodies
are inspected. Native capture and provider custody remain separate. -/

namespace NavierPiecewiseMixedChargeSourceAudit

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
  let environmentSize := env.constants.fold (fun count _ _ => count+1) 0
  for _ in [:environmentSize+1] do
    if cursor=pending.size then return .ok (seen,graph)
    let constantName := pending[cursor]!
    let some info := env.find? constantName | return .error s!"missing dependency {constantName}"
    let direct := (typeValue info).toArray
    graph := graph.insert constantName direct
    for dependency in direct do
      unless seen.contains dependency do
        seen := seen.insert dependency
        pending := pending.push dependency
    cursor := cursor+1
  return .error "dependency traversal exceeded the finite environment"

private def reachable (graph : Std.HashMap Name (Array Name)) (root : Name) :
    Except String NameSet := Id.run do
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut pending : Array Name := #[root]
  let mut cursor := 0
  for _ in [:graph.size+1] do
    if cursor=pending.size then return .ok seen
    let constantName := pending[cursor]!
    let some direct := graph[constantName]? | return .error s!"missing cached dependency {constantName}"
    for dependency in direct do
      unless seen.contains dependency do
        seen := seen.insert dependency
        pending := pending.push dependency
    cursor := cursor+1
  return .error "reachability traversal exceeded the finite dependency graph"

private def sourcePrefix : String := "Navier.FreeSurfaceResponsePiecewiseMixedChargeSource."
private def analyticPrefix : String := "Navier.FreeSurface.PiecewiseMixedCharge."

private def sourceModules : List String := [
  "Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Types",
  "Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.FunsExternal",
  "Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Funs",
  "Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CommonCalls",
  "Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Interface",
  "Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCalls",
  "Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCharges",
  "Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.AlphaCalls",
  "Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.AlphaCharges",
  "Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellCalls",
  "Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellEvaluation",
  "Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeCalls",
  "Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeEvaluation",
  "Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ChargeNormalization",
  "Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusCalls",
  "Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusMeaning",
  "Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.HistoryConsumer",
  "Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Producer"
]

private def analyticModules : List String := [
  "Navier.FreeSurface.PiecewiseMixedCharge.Charges",
  "Navier.FreeSurface.PiecewiseMixedCharge.NormalKinetic",
  "Navier.FreeSurface.PiecewiseMixedCharge.WeakStability",
  "Navier.FreeSurface.PiecewiseMixedCharge.ModalBounds",
  "Navier.FreeSurface.PiecewiseMixedCharge.EnergyHistory",
  "Navier.FreeSurface.PiecewiseMixedCharge.History",
  "Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra"
]

private def semanticModules : List String := sourceModules++analyticModules

private def namePrefixes : List String :=
  ["","Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.","Navier.FreeSurface.PiecewiseMixedCharge.",
   "NavierFreeSurfaceResponsePiecewiseMixedChargeSource.",
   "NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge."]++
  semanticModules.map (fun moduleName => "_private."++moduleName++".0.")++
  sourceModules.map (fun moduleName => "_private."++moduleName++".0."++moduleName++".")

/-- Lossless string-prefix compression; the empty prefix handles every name. -/
private def encodedName (constantName : Name) : Except String Json := do
  let full := constantName.toString
  let mut selected := 0
  let mut chosenPrefix := ""
  for index in [:namePrefixes.length] do
    let candidate := namePrefixes[index]!
    if full.startsWith candidate && chosenPrefix.length<candidate.length then
      selected := index
      chosenPrefix := candidate
  let suffix := String.ofList (full.toList.drop chosenPrefix.length)
  unless chosenPrefix++suffix==full do throw s!"name encoding changed {constantName}"
  return Json.arr #[toJson selected,toJson suffix]

private def allowed : List Name := [``propext,``Classical.choice,``Quot.sound]

private def declaredInventory (env : Environment) : Except String (List (Name × ConstantInfo)) := do
  let moduleNames := env.header.moduleNames
  let moduleStrings := moduleNames.map Name.toString
  let ownedModules := moduleStrings.map semanticModules.contains
  let importedSource := moduleNames.toList.map Name.toString |>.filter (·.startsWith sourcePrefix)
  unless importedSource.mergeSort (· ≤ ·)==sourceModules.mergeSort (· ≤ ·) do
    throw s!"piecewise-mixed-charge source module census mismatch: {importedSource}"
  let importedAnalytic := moduleNames.toList.map Name.toString |>.filter (·.startsWith analyticPrefix)
  unless importedAnalytic.mergeSort (· ≤ ·)==analyticModules.mergeSort (· ≤ ·) do
    throw s!"piecewise-mixed-charge analytic module census mismatch: {importedAnalytic}"
  let owned := (env.constants.fold (fun selected constantName info =>
    match env.getModuleIdxFor? constantName with
    | some index => if ownedModules[index.toNat]! then (constantName,info)::selected else selected
    | none => selected) []).mergeSort (fun left right => left.1.toString ≤ right.1.toString)
  unless !owned.isEmpty do throw "empty piecewise-mixed-charge declaration inventory"
  for moduleName in semanticModules do
    unless owned.any (fun (constantName,_) => match env.getModuleIdxFor? constantName with
      | some index => moduleStrings[index.toNat]! == moduleName
      | none => false) do throw s!"piecewise-mixed-charge module has no declarations: {moduleName}"
  return owned

private def checkReached (env : Environment) (all : NameSet) : Except String (List Name) := do
  let mut axioms := []
  for constantName in all.toList do
    let some info := env.find? constantName | throw s!"missing reached declaration {constantName}"
    unless !info.isUnsafe && !info.isPartial do
      throw s!"unsafe or partial logical dependency: {constantName}"
    match info with
    | .axiomInfo _ =>
      unless allowed.contains constantName do throw s!"nonstandard axiom: {constantName}"
      axioms := constantName::axioms
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
      unless (info.value? (allowOpaque := true)).isSome do
        throw s!"logical body unavailable: {constantName}"
    | _ => pure ()
  return axioms.mergeSort (·.toString ≤ ·.toString)

private def kind (info : ConstantInfo) : String := match info with
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .ctorInfo _ => "constructor"
  | .inductInfo _ => "inductive"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

private def ownedInventory (env : Environment) (owned : List (Name × ConstantInfo)) :
    Except String (Array Json) := do
  let mut inventory : Array Json := #[]
  for (constantName,info) in owned do
    match info with
    | .axiomInfo _ => throw s!"axiom owned by piecewise-mixed-charge modules: {constantName}"
    | _ => pure ()
    let some index := env.getModuleIdxFor? constantName |
      throw s!"owned declaration origin unavailable: {constantName}"
    let moduleIndex := semanticModules.idxOf env.header.moduleNames[index.toNat]!.toString
    unless moduleIndex<semanticModules.length do
      throw s!"owned module missing from encoding dictionary: {constantName}"
    let encodedConstant ← encodedName constantName
    inventory := inventory.push (Json.mkObj [
      ("name",encodedConstant),("module",toJson moduleIndex),
      ("kind",toJson (kind info))])
  return inventory

private def contacts : List (Name × List Name) := [
  (``Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Producer.original_words_successful,
    [``Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ChargeNormalization.evaluate_cell_successful,
     ``Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeEvaluation.modes_normalized,
     ``Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellEvaluation.evaluate_phase_successful,
     ``Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.momentum_block,
     ``Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.j_block,
     ``NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mixed.evaluate_cell]),
  (``Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Producer.original_cell_valid,
    [``Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ChargeNormalization.evaluate_cell_successful,
     ``Navier.FreeSurfaceResponsePiecewiseChargeSource.Admission.admission_successful,
     ``NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mixed.evaluate_cell]),
  (``Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Producer.radius_successful,
    [``Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusMeaning.evaluate_radius_successful,
     ``Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusCalls.evaluate_radius_successful,
     ``NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.mixed.evaluate_radius]),
  (``Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Producer.finite_physical_history,
    [``Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.HistoryConsumer.finite_physical_history,
     ``Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.HistoryConsumer.Accepted.outward,
     ``Navier.FreeSurface.PiecewiseMixedCharge.History.finite_physical_history,
     ``NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mixed.evaluate_cell,
     ``NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.mixed.evaluate_radius]),
  (``Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Producer.semantic_horizon,
    [``Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.HistoryConsumer.semantic_horizon,
     ``Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryWords.semantic_start_original,
     ``Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryWords.Sequence.originalDuration,
     ``Navier.FreeSurfaceResponsePiecewiseChargeSource.OriginalWords.wordRational,
     ``NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mixed.evaluate_cell,
     ``NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.mixed.evaluate_radius])]

private def checkContacts (graph : Std.HashMap Name (Array Name)) : Except String (Array Json) := do
  let mut results := #[]
  for (root,required) in contacts do
    let all ← reachable graph root
    let missing := required.filter (!all.contains ·)
    unless missing.isEmpty do throw s!"missing source contacts {root}: {missing}"
    results := results.push (Json.mkObj [
      ("root",toJson root.toString),("required",toJson (required.map Name.toString)),
      ("missing",toJson (missing.map Name.toString))])
  return results

run_cmd do
  let env ← getEnv
  let owned ← match declaredInventory env with
    | .ok owned => pure owned
    | .error error => throwError error
  let (all,graph) ← match dependencyGraph env (owned.map Prod.fst) with
    | .ok result => pure result
    | .error error => throwError error
  let axioms ← match checkReached env all with
    | .ok axioms => pure axioms
    | .error error => throwError error
  let inventory ← match ownedInventory env owned with
    | .ok inventory => pure inventory
    | .error error => throwError error
  let checkedContacts ← match checkContacts graph with
    | .ok result => pure result
    | .error error => throwError error
  logInfo m!"PIECEWISE_MIXED_CHARGE_SOURCE_AUDIT {(Json.mkObj [
    ("schema",toJson "piecewise-mixed-charge-source-audit-v1"),("status",toJson "PASS"),
    ("modules",toJson semanticModules),("owned_count",toJson owned.length),
    ("reached_count",toJson all.size),("axioms",toJson (axioms.map Name.toString)),
    ("namePrefixes",toJson namePrefixes),("inventoryEncoding",Json.mkObj [
      ("version",toJson "prefix-module-index-v1"),
      ("name",toJson "namePrefixes[name[0]]+name[1]"),
      ("module",toJson "modules[module]"),("kind",toJson "literal")]),
    ("inventory",Json.arr inventory),("traversal",Json.mkObj [
      ("types",toJson true),("values",toJson true),("opaqueValues",toJson true)]),
    ("contacts",Json.arr checkedContacts)]).compress}"

end NavierPiecewiseMixedChargeSourceAudit

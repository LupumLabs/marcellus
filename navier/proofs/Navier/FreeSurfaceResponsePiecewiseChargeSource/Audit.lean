import Lean.Util.CollectAxioms
import Navier.FreeSurfaceResponsePiecewiseChargeSource.Admission
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ArithmeticCalls
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ArithmeticFacts
import Navier.FreeSurfaceResponsePiecewiseChargeSource.BlockMoments
import Navier.FreeSurfaceResponsePiecewiseChargeSource.CellCharges
import Navier.FreeSurfaceResponsePiecewiseChargeSource.CellResults
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ChargeCalls
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ChargeNormalization
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartBuild
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartCalls
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartConstruction
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartMeaning
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartResults
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementCalls
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementCharges
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementMoments
import Navier.FreeSurfaceResponsePiecewiseChargeSource.EnergyFactors
import Navier.FreeSurfaceResponsePiecewiseChargeSource.Evaluation
import Navier.FreeSurfaceResponsePiecewiseChargeSource.FactorCalls
import Navier.FreeSurfaceResponsePiecewiseChargeSource.Factors
import Navier.FreeSurfaceResponsePiecewiseChargeSource.FieldCalls
import Navier.FreeSurfaceResponsePiecewiseChargeSource.FieldReconstruction
import Navier.FreeSurfaceResponsePiecewiseChargeSource.FieldResults
import Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCalls
import Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges
import Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxInterface
import Navier.FreeSurfaceResponsePiecewiseChargeSource.Funs
import Navier.FreeSurfaceResponsePiecewiseChargeSource.FunsExternal
import Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryConsumer
import Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryWords
import Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCalls
import Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCharges
import Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadCalls
import Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadReconstruction
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeCharges
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeFactors
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeInputs
import Navier.FreeSurfaceResponsePiecewiseChargeSource.MomentCalls
import Navier.FreeSurfaceResponsePiecewiseChargeSource.MomentResults
import Navier.FreeSurfaceResponsePiecewiseChargeSource.Moments
import Navier.FreeSurfaceResponsePiecewiseChargeSource.OriginalWords
import Navier.FreeSurfaceResponsePiecewiseChargeSource.PhaseCharges
import Navier.FreeSurfaceResponsePiecewiseChargeSource.PhaseInputs
import Navier.FreeSurfaceResponsePiecewiseChargeSource.PhysicalFactors
import Navier.FreeSurfaceResponsePiecewiseChargeSource.PolynomialOps
import Navier.FreeSurfaceResponsePiecewiseChargeSource.Producer
import Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls
import Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusMeaning
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ReconstructionInterface
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ReconstructionOperations
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ShapeCalls
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ShapeReconstruction
import Navier.FreeSurfaceResponsePiecewiseChargeSource.SharedArithmetic
import Navier.FreeSurfaceResponsePiecewiseChargeSource.Types
import Navier.FreeSurfaceResponsePiecewiseChargeSource.WordMeaning
import Navier.FreeSurface.PiecewiseCharge.Charges
import Navier.FreeSurface.PiecewiseCharge.ChartAlgebra
import Navier.FreeSurface.PiecewiseCharge.ChartMoments
import Navier.FreeSurface.PiecewiseCharge.Degrees
import Navier.FreeSurface.PiecewiseCharge.DirectFlux
import Navier.FreeSurface.PiecewiseCharge.EndpointEnergy
import Navier.FreeSurface.PiecewiseCharge.EnergyHistory
import Navier.FreeSurface.PiecewiseCharge.History
import Navier.FreeSurface.PiecewiseCharge.Interfaces
import Navier.FreeSurface.PiecewiseCharge.ModalBounds
import Navier.FreeSurface.PiecewiseCharge.ModalCandidate
import Navier.FreeSurface.PiecewiseCharge.ModalMoments
import Navier.FreeSurface.PiecewiseCharge.MomentBridge
import Navier.FreeSurface.PiecewiseCharge.PhysicalModeAdapter
import Navier.FreeSurface.PiecewiseCharge.Regressions
import Navier.FreeSurface.PiecewiseCharge.T9Coordinates
import Navier.FreeSurface.PiecewiseCharge.TensorCell
import Navier.FreeSurface.PiecewiseCharge.TensorMoments
import Navier.FreeSurface.PiecewiseCharge.TestAdapters
import Navier.FreeSurface.PiecewiseCharge.TrajectoryEndpoints
import Navier.FreeSurface.PiecewiseCharge.WholeMesh

/-! Complete module-origin inventory and recursive logical type-and-value audit.
Every owned declaration is a traversal root, including private declarations,
concrete external models, unused helpers and emitted functions. Opaque bodies
are inspected. Native capture and provider custody remain separate. -/

namespace NavierPiecewiseChargeSourceAudit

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

private def sourcePrefix : String := "Navier.FreeSurfaceResponsePiecewiseChargeSource."
private def analyticPrefix : String := "Navier.FreeSurface.PiecewiseCharge."

private def sourceModules : List String := [
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.Admission",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.ArithmeticCalls",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.ArithmeticFacts",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.BlockMoments",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.CellCharges",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.CellResults",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.ChargeCalls",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.ChargeNormalization",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartBuild",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartCalls",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartConstruction",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartMeaning",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartResults",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementCalls",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementCharges",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementMoments",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.EnergyFactors",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.Evaluation",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.FactorCalls",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.Factors",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.FieldCalls",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.FieldReconstruction",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.FieldResults",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCalls",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxInterface",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.Funs",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.FunsExternal",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryConsumer",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryWords",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCalls",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCharges",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadCalls",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadReconstruction",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeCharges",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeFactors",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeInputs",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.MomentCalls",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.MomentResults",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.Moments",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.OriginalWords",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.PhaseCharges",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.PhaseInputs",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.PhysicalFactors",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.PolynomialOps",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.Producer",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusMeaning",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.ReconstructionInterface",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.ReconstructionOperations",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.ShapeCalls",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.ShapeReconstruction",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.SharedArithmetic",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.Types",
  "Navier.FreeSurfaceResponsePiecewiseChargeSource.WordMeaning"]

private def analyticModules : List String := [
  "Navier.FreeSurface.PiecewiseCharge.Charges",
  "Navier.FreeSurface.PiecewiseCharge.ChartAlgebra",
  "Navier.FreeSurface.PiecewiseCharge.ChartMoments",
  "Navier.FreeSurface.PiecewiseCharge.Degrees",
  "Navier.FreeSurface.PiecewiseCharge.DirectFlux",
  "Navier.FreeSurface.PiecewiseCharge.EndpointEnergy",
  "Navier.FreeSurface.PiecewiseCharge.EnergyHistory",
  "Navier.FreeSurface.PiecewiseCharge.History",
  "Navier.FreeSurface.PiecewiseCharge.Interfaces",
  "Navier.FreeSurface.PiecewiseCharge.ModalBounds",
  "Navier.FreeSurface.PiecewiseCharge.ModalCandidate",
  "Navier.FreeSurface.PiecewiseCharge.ModalMoments",
  "Navier.FreeSurface.PiecewiseCharge.MomentBridge",
  "Navier.FreeSurface.PiecewiseCharge.PhysicalModeAdapter",
  "Navier.FreeSurface.PiecewiseCharge.Regressions",
  "Navier.FreeSurface.PiecewiseCharge.T9Coordinates",
  "Navier.FreeSurface.PiecewiseCharge.TensorCell",
  "Navier.FreeSurface.PiecewiseCharge.TensorMoments",
  "Navier.FreeSurface.PiecewiseCharge.TestAdapters",
  "Navier.FreeSurface.PiecewiseCharge.TrajectoryEndpoints",
  "Navier.FreeSurface.PiecewiseCharge.WholeMesh"]

private def semanticModules : List String := sourceModules++analyticModules

private def namePrefixes : List String :=
  ["","Navier.FreeSurfaceResponsePiecewiseChargeSource.","Navier.FreeSurface.PiecewiseCharge.",
   "NavierFreeSurfaceResponsePiecewiseChargeSource.",
   "NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge."]++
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
    throw s!"piecewise-charge source module census mismatch: {importedSource}"
  let importedAnalytic := moduleNames.toList.map Name.toString |>.filter (·.startsWith analyticPrefix)
  unless importedAnalytic.mergeSort (· ≤ ·)==analyticModules.mergeSort (· ≤ ·) do
    throw s!"piecewise-charge analytic module census mismatch: {importedAnalytic}"
  let owned := (env.constants.fold (fun selected constantName info =>
    match env.getModuleIdxFor? constantName with
    | some index => if ownedModules[index.toNat]! then (constantName,info)::selected else selected
    | none => selected) []).mergeSort (fun left right => left.1.toString ≤ right.1.toString)
  unless !owned.isEmpty do throw "empty piecewise-charge declaration inventory"
  for moduleName in semanticModules do
    unless owned.any (fun (constantName,_) => match env.getModuleIdxFor? constantName with
      | some index => moduleStrings[index.toNat]! == moduleName
      | none => false) do throw s!"piecewise-charge module has no declarations: {moduleName}"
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
    | .axiomInfo _ => throw s!"axiom owned by piecewise-charge modules: {constantName}"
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
  (``Navier.FreeSurfaceResponsePiecewiseChargeSource.Producer.original_words_successful,
    [``Navier.FreeSurfaceResponsePiecewiseChargeSource.Evaluation.original_words_successful,
     ``Navier.FreeSurfaceResponsePiecewiseChargeSource.CellResults.modes_normalized,
     ``NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.evaluate_cell]),
  (``Navier.FreeSurfaceResponsePiecewiseChargeSource.Producer.original_cell_valid,
    [``Navier.FreeSurfaceResponsePiecewiseChargeSource.Evaluation.original_cell_valid,
     ``Navier.FreeSurfaceResponsePiecewiseChargeSource.Admission.admission_successful,
     ``NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.evaluate_cell]),
  (``Navier.FreeSurfaceResponsePiecewiseChargeSource.Producer.radius_successful,
    [``Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusMeaning.evaluate_radius_successful,
     ``Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.evaluate_radius_successful,
     ``NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.evaluate_radius]),
  (``Navier.FreeSurfaceResponsePiecewiseChargeSource.Producer.finite_physical_history,
    [``Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryConsumer.finite_physical_history,
     ``Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryConsumer.Accepted.outward,
     ``Navier.FreeSurface.PiecewiseCharge.History.finite_physical_history,
     ``NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.evaluate_cell,
     ``NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.evaluate_radius]),
  (``Navier.FreeSurfaceResponsePiecewiseChargeSource.Producer.semantic_horizon,
    [``Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryConsumer.semantic_horizon,
     ``Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryWords.semantic_start_original,
     ``Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryWords.Sequence.originalDuration,
     ``Navier.FreeSurfaceResponsePiecewiseChargeSource.OriginalWords.wordRational,
     ``NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.evaluate_cell,
     ``NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.evaluate_radius])]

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
  logInfo m!"PIECEWISE_CHARGE_SOURCE_AUDIT {(Json.mkObj [
    ("schema",toJson "piecewise-charge-source-audit-v1"),("status",toJson "PASS"),
    ("modules",toJson semanticModules),("owned_count",toJson owned.length),
    ("reached_count",toJson all.size),("axioms",toJson (axioms.map Name.toString)),
    ("namePrefixes",toJson namePrefixes),("inventoryEncoding",Json.mkObj [
      ("version",toJson "prefix-module-index-v1"),
      ("name",toJson "namePrefixes[name[0]]+name[1]"),
      ("module",toJson "modules[module]"),("kind",toJson "literal")]),
    ("inventory",Json.arr inventory),("traversal",Json.mkObj [
      ("types",toJson true),("values",toJson true),("opaqueValues",toJson true)]),
    ("contacts",Json.arr checkedContacts)]).compress}"

end NavierPiecewiseChargeSourceAudit

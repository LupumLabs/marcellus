import Lean.Util.CollectAxioms
import Navier.FreeSurface.PiecewiseMixedCharge.Charges
import Navier.FreeSurface.PiecewiseMixedCharge.NormalKinetic
import Navier.FreeSurface.PiecewiseMixedCharge.WeakStability
import Navier.FreeSurface.PiecewiseMixedCharge.ModalBounds
import Navier.FreeSurface.PiecewiseMixedCharge.EnergyHistory
import Navier.FreeSurface.PiecewiseMixedCharge.History
import Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra

/-! Complete module-origin inventory and recursive logical type-and-value audit.
Every owned declaration is a traversal root, including private declarations,
generated declarations and unused helpers. Imported logical dependencies and
opaque bodies are inspected. Native capture and provider custody remain separate. -/

namespace NavierPiecewiseMixedChargeAnalyticAudit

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

private def sourcePrefix : String := "Navier.FreeSurface.PiecewiseMixedCharge."

private def sourceModules : List String := [
  "Navier.FreeSurface.PiecewiseMixedCharge.Charges",
  "Navier.FreeSurface.PiecewiseMixedCharge.NormalKinetic",
  "Navier.FreeSurface.PiecewiseMixedCharge.WeakStability",
  "Navier.FreeSurface.PiecewiseMixedCharge.ModalBounds",
  "Navier.FreeSurface.PiecewiseMixedCharge.EnergyHistory",
  "Navier.FreeSurface.PiecewiseMixedCharge.History",
  "Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra"]

private def semanticModules : List String := sourceModules

private def namePrefixes : List String :=
  ["",sourcePrefix]++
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
  (``Navier.FreeSurface.PiecewiseMixedCharge.poloidal_remainder_all_tests,
    [``Navier.FreeSurface.PiecewiseCharge.BlockData.poloidal_all_tests,
     ``Navier.FreeSurface.PiecewiseCharge.poloidal_all_tests]),
  (``Navier.FreeSurface.PiecewiseMixedCharge.NormalKinetic.normal_kinetic_norm_sq,
    [``Navier.Semantics.FreeSurfaceModeTraction.normalKineticInsert,
     ``Navier.Semantics.FreeSurfacePrimitive.trace_bound]),
  (``Navier.FreeSurface.PiecewiseMixedCharge.WeakStability.weak_stability,
    [``Navier.Semantics.FreeSurfaceHilbertWeakEnergy.weak_energy_representative,
     ``Navier.Semantics.FreeSurfaceWeakStability.scalar_mixed_comparison]),
  (``Navier.FreeSurface.PiecewiseMixedCharge.ModalBounds.actual_error_equation,
    [``Navier.FreeSurface.PiecewiseCharge.ModalCandidate.reference_subtraction,
     ``Navier.FreeSurface.PiecewiseMixedCharge.NormalKinetic.normal_momentum_pivot,
     ``Navier.FreeSurface.PiecewiseMixedCharge.ModalBounds.forcing]),
  (``Navier.FreeSurface.PiecewiseMixedCharge.ModalBounds.remainder_norm_sq,
    [``Navier.FreeSurface.PiecewiseCharge.ModalCandidate.testVelocity_surjective,
     ``Navier.FreeSurface.PiecewiseCharge.poloidal_all_tests]),
  (``Navier.FreeSurface.PiecewiseMixedCharge.EnergyHistory.cell_bound,
    [``Navier.FreeSurface.PiecewiseMixedCharge.WeakStability.weak_stability,
     ``Navier.FreeSurface.PiecewiseMixedCharge.ModalBounds.actual_error_equation,
     ``Navier.FreeSurface.PiecewiseMixedCharge.EnergyHistory.forcing_prefix_charge]),
  (``Navier.FreeSurface.PiecewiseMixedCharge.History.finite_physical_history,
    [``Navier.FreeSurface.PiecewiseMixedCharge.EnergyHistory.cell_bound,
     ``Navier.FreeSurface.PiecewiseCharge.History.source_join,
     ``Navier.FreeSurface.PiecewiseCharge.History.reference_at_end]),
  (``Navier.FreeSurface.PiecewiseMixedCharge.History.semantic_horizon,
    [``Navier.FreeSurface.PiecewiseMixedCharge.History.finite_physical_history,
     ``Navier.FreeSurface.PiecewiseCharge.History.semantic_cell_cover]),
  (``Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.alpha_mix_scaled,
    [``Navier.FreeSurface.PiecewiseCharge.ChartAlgebra.factor_ratio,
     ``Navier.FreeSurface.PiecewiseMixedCharge.alphaMix,
     ``Navier.FreeSurface.PiecewiseMixedCharge.lambdaPowers,
     ``Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.splitL]),
  (``Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.j_normalizer,
    [``Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.jNumerator,
     ``Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.jDenominator,
     ``Navier.FreeSurface.PiecewiseCharge.ChartAlgebra.kDenominator,
     ``Navier.FreeSurface.PiecewiseCharge.ChartAlgebra.Chart.duration]),
  (``Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.j_cell,
    [``Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.j_block,
     ``Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.normal_weight_ratio,
     ``Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.lambda_moment_from_split,
     ``Navier.FreeSurface.PiecewiseCharge.ChartMoments.time_square_normalized,
     ``Navier.FreeSurface.PiecewiseCharge.ChartAlgebra.kinematic_block,
     ``Navier.FreeSurface.PiecewiseMixedCharge.cellJ]),
  (``Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.momentum_cell,
    [``Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.momentum_block,
     ``Navier.FreeSurface.PiecewiseCharge.ChartAlgebra.momentum_normalizer,
     ``Navier.FreeSurface.PiecewiseCharge.ChartAlgebra.weight_ratio,
     ``Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.mixedBlockMoments,
     ``Navier.FreeSurface.PiecewiseMixedCharge.cellIMix])]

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
  logInfo m!"PIECEWISE_MIXED_CHARGE_ANALYTIC_AUDIT {(Json.mkObj [
    ("schema",toJson "piecewise-mixed-charge-analytic-audit-v1"),("status",toJson "PASS"),
    ("modules",toJson semanticModules),("owned_count",toJson owned.length),
    ("reached_count",toJson all.size),("axioms",toJson (axioms.map Name.toString)),
    ("namePrefixes",toJson namePrefixes),("inventoryEncoding",Json.mkObj [
      ("version",toJson "prefix-module-index-v1"),
      ("name",toJson "namePrefixes[name[0]]+name[1]"),
      ("module",toJson "modules[module]"),("kind",toJson "literal")]),
    ("inventory",Json.arr inventory),("traversal",Json.mkObj [
      ("types",toJson true),("values",toJson true),("opaqueValues",toJson true)]),
    ("contacts",Json.arr checkedContacts)]).compress}"

end NavierPiecewiseMixedChargeAnalyticAudit

/-- info: 'Navier.FreeSurface.PiecewiseMixedCharge.poloidal_remainder_all_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseMixedCharge.poloidal_remainder_all_tests

/-- info: 'Navier.FreeSurface.PiecewiseMixedCharge.NormalKinetic.normal_kinetic_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseMixedCharge.NormalKinetic.normal_kinetic_norm_sq

/-- info: 'Navier.FreeSurface.PiecewiseMixedCharge.WeakStability.weak_stability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseMixedCharge.WeakStability.weak_stability

/-- info: 'Navier.FreeSurface.PiecewiseMixedCharge.ModalBounds.actual_error_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseMixedCharge.ModalBounds.actual_error_equation

/-- info: 'Navier.FreeSurface.PiecewiseMixedCharge.ModalBounds.remainder_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseMixedCharge.ModalBounds.remainder_norm_sq

/-- info: 'Navier.FreeSurface.PiecewiseMixedCharge.EnergyHistory.cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseMixedCharge.EnergyHistory.cell_bound

/-- info: 'Navier.FreeSurface.PiecewiseMixedCharge.History.finite_physical_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseMixedCharge.History.finite_physical_history

/-- info: 'Navier.FreeSurface.PiecewiseMixedCharge.History.semantic_horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseMixedCharge.History.semantic_horizon

/-- info: 'Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.alpha_mix_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.alpha_mix_scaled

/-- info: 'Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.j_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.j_normalizer

/-- info: 'Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.j_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.j_cell

/-- info: 'Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.momentum_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.momentum_cell

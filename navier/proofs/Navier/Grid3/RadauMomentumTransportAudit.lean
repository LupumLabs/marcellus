import Lean
import Navier.Grid3.RadauMomentumTransportRegressions

/-! Exhaustive owned declaration/type/value inventory and focused source contacts.
The elaboration-time auditor is outside the logical roots. Topology contacts do
not authenticate a native nonlinear solver or rounded arithmetic. -/

namespace Navier.Grid3.RadauMomentumTransportAudit

open Lean Elab Command

set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 32768

private def typeValue (info : ConstantInfo) : NameSet :=
  info.type.getUsedConstantsAsSet ++ match info.value? (allowOpaque := true) with
    | some value => value.getUsedConstantsAsSet
    | none => {}

private partial def dependencyGraph (env : Environment) (pending : List Name)
    (seen : NameSet := {}) (graph : Std.HashMap Name (List Name) := {}) :
    Except String (NameSet × Std.HashMap Name (List Name)) :=
  match pending with
  | [] => .ok (seen, graph)
  | n :: rest =>
    if seen.contains n then dependencyGraph env rest seen graph
    else match env.find? n with
      | none => .error s!"missing dependency {n}"
      | some info =>
        let direct := (typeValue info).toList
        dependencyGraph env (direct ++ rest) (seen.insert n) (graph.insert n direct)

private partial def reachableCached (graph : Std.HashMap Name (List Name)) (pending : List Name)
    (seen : NameSet := {}) : Except String NameSet :=
  match pending with
  | [] => .ok seen
  | n :: rest =>
    if seen.contains n then reachableCached graph rest seen
    else match graph[n]? with
      | none => .error s!"missing cached dependency {n}"
      | some direct => reachableCached graph (direct ++ rest) (seen.insert n)

private def progress (phase : String) : CommandElabM Unit := do
  if (← liftIO (IO.getEnv "NAVIER_RADAU_MOMENTUM_PROGRESS")) == some "1" then
    liftIO (IO.eprintln s!"Radau momentum audit: {phase}")

syntax "#audit_radau_momentum" : command

elab_rules : command
  | `(#audit_radau_momentum) => do
    let env ← getEnv
    -- This accessor maps the entire import header; cache it before scanning
    -- constants so module ownership does not repeatedly rebuild that array.
    let moduleNames := env.header.moduleNames
    let modules : List String := [
      "Navier.Grid3.RadauMomentumTransport", "Navier.Grid3.RadauMomentumTransportRegressions"]
    progress "starting owned inventory"
    let owned := (env.constants.toList.filterMap fun (n, _) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains moduleNames[index.toNat]!.toString then some n else none).mergeSort
        (fun a b => a.toString ≤ b.toString)
    unless !owned.isEmpty do throwError "empty Radau momentum inventory"
    for moduleName in modules do
      unless owned.any (fun n => match env.getModuleIdxFor? n with
        | some index => moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "owned module absent {moduleName}"
    progress s!"{owned.length} owned declarations inventoried"
    let (all, graph) ← match dependencyGraph env owned with
      | .ok names => pure names
      | .error error => throwError error
    progress s!"{all.size} type/value dependencies traversed"
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    let mut axioms : Array String := #[]
    let mut opaqueRows : Array Json := #[]
    for n in all.toList do
      let some info := env.find? n | throwError "missing reached declaration {n}"
      unless !info.isUnsafe && !info.isPartial do throwError "unsafe or partial logical dependency {n}"
      match info with
      | .axiomInfo _ =>
        unless allowed.contains n do throwError "nonstandard axiom {n}"
        axioms := axioms.push n.toString
      | .opaqueInfo _ =>
        unless (info.value? (allowOpaque := true)).isSome do throwError "opaque body unavailable {n}"
        opaqueRows := opaqueRows.push (Json.mkObj [("name", toJson n.toString), ("value_available", toJson true)])
      | _ => pure ()
    progress "all reached declarations checked"
    -- An axiom is reachable from a root exactly when the root is reachable
    -- from that axiom in the reversed graph. Three walks replace one per root.
    let mut reverseGraph : Std.HashMap Name (List Name) := {}
    for n in all.toList do reverseGraph := reverseGraph.insert n []
    for (n, direct) in graph.toList do
      for dependency in direct do
        let some incoming := reverseGraph[dependency]? | throwError "unreached dependency {dependency}"
        reverseGraph := reverseGraph.insert dependency (n :: incoming)
    let mut axiomRoots : List (Name × NameSet) := []
    for axiomName in allowed do
      if all.contains axiomName then
        let reached ← match reachableCached reverseGraph [axiomName] with
          | .ok names => pure names
          | .error error => throwError error
        axiomRoots := (axiomName, reached) :: axiomRoots
    progress "per-root axiom frontiers computed"
    let contacts : List (Name × List Name) := [
      (`Navier.Grid3.RadauMomentumTransport.stage_reconstruction, [
        `Navier.Grid3.RadauMomentumTransport.derivative,
        `Navier.Grid3.RadauMomentumTransport.numerator]),
      (`Navier.Grid3.RadauMomentumTransport.radau_account, [
        `Navier.Grid3.RadauMomentumTransport.stage_account,
        `Navier.Grid3.RadauMomentumTransport.time_pairing,
        `Navier.Grid3.CenteredMomentumTransport.energy_work,
        `Navier.Grid3.Viscosity.work,
        `Navier.Semantics.CartesianProjection.Model.pairing,
        `Navier.Grid3.FaceTable.neighbor_source]),
      (`Navier.Grid3.RadauMomentumTransport.temporalLoss_derivatives, [
        `Navier.Grid3.RadauMomentumTransport.derivative,
        `Navier.Grid3.RadauMomentumTransport.temporalLoss]),
      (`Navier.Grid3.RadauMomentumTransport.unforced_decay, [
        `Navier.Grid3.RadauMomentumTransport.solved_unforced_account,
        `Navier.Grid3.RadauMomentumTransport.temporalLoss_nonnegative,
        `Navier.Grid3.Viscosity.dissipation_nonnegative,
        `Navier.Grid3.RadauMomentumTransport.scaledResidual]),
      (`Navier.Grid3.RadauMomentumTransport.solved_pressure_compatibility, [
        `Navier.Grid3.RadauMomentumTransport.pressure_compatibility,
        `Navier.Grid3.RadauMomentumTransport.pressure_compatibility_inexact,
        `Navier.Grid3.RadauMomentumTransport.derivative_divergence_zero,
        `Navier.Grid3.RadauMomentumTransport.divergence_combination,
        `Navier.Semantics.CartesianProjection.Model.divergence]),
      (`Navier.Grid3.RadauMomentumTransport.endpoint_derivative_divergence_bound, [
        `Navier.Grid3.RadauMomentumTransport.endpoint_derivative_divergence,
        `Navier.Grid3.RadauMomentumTransport.derivative,
        `Navier.Grid3.RadauMomentumTransport.numerator,
        `Navier.Grid3.RadauMomentumTransport.divergence_combination]),
      (`Navier.Grid3.RadauMomentumTransportRegressions.noncubic_constructor, [
        `NavierGrid3Source.cartesian.grid3.layout.Layout3.new]),
      (`Navier.Grid3.RadauMomentumTransportRegressions.all_axis_source_seams, [
        `NavierGrid3Source.cartesian.grid3.layout.Layout3.neighbor]),
      (`Navier.Grid3.RadauMomentumTransportRegressions.all_axis_face_indices, [
        `NavierGrid3Source.cartesian.grid3.layout.Layout3.face_index]),
      (`Navier.Grid3.RadauMomentumTransportRegressions.all_axis_transport, [
        `Navier.Grid3.CenteredMomentumTransport.momentum_cancellation,
        `Navier.Grid3.CenteredMomentumTransportRegressions.component_work,
        `Navier.Grid3.Coordinates.neighbor_flatten]),
      (`Navier.Grid3.RadauMomentumTransportRegressions.scaled_residual_pairings, [
        `Navier.Grid3.RadauMomentumTransport.scaledResidual,
        `Navier.Grid3.Viscosity.work,
        `Navier.Grid3.RadauMomentumTransportRegressions.numerator_pairings,
        `Navier.Grid3.RadauMomentumTransportRegressions.gradient_pairings,
        `Navier.Grid3.CenteredMomentumTransportRegressions.component_work]),
      (`Navier.Grid3.RadauMomentumTransportRegressions.complete_residual_account, [
        `Navier.Grid3.RadauMomentumTransportRegressions.scaled_residual_pairings,
        `Navier.Semantics.CartesianProjection.Model.pairing,
        `Navier.Grid3.RadauMomentumTransportRegressions.temporal_loss_value]),
      (`Navier.Grid3.RadauMomentumTransportRegressions.residual_and_divergence_are_necessary, [
        `Navier.Grid3.RadauMomentumTransportRegressions.scaled_residual_pairings,
        `Navier.Grid3.RadauMomentumTransportRegressions.independent_channel_values]),
      (`Navier.Grid3.RadauMomentumTransportRegressions.endpoint_pressure_distinct, [
        `Navier.Grid3.RadauMomentumTransportRegressions.endpointProjectionPotential,
        `Navier.Grid3.Coordinates.decode_flatten]),
      (`Navier.Grid3.RadauMomentumTransportRegressions.mean_forcing_residual_zero, [
        `Navier.Grid3.RadauMomentumTransport.scaledResidual,
        `Navier.Grid3.CenteredMomentumTransport.constant_convection,
        `Navier.Grid3.CenteredMomentumTransportRegressions.constant_viscous_zero])]
    for (root, required) in contacts do
      unless owned.contains root && !required.isEmpty do throwError "invalid causal root {root}"
      let reached ← match reachableCached graph [root] with
        | .ok names => pure names
        | .error error => throwError error
      for dependency in required do
        unless reached.contains dependency do throwError "causal root {root} misses {dependency}"
    progress "all causal source contacts checked"
    let mut inventory : Array Json := #[]
    for n in owned do
      let some info := env.find? n | throwError "missing owned declaration {n}"
      let value := info.value? (allowOpaque := true)
      unless !info.isUnsafe && !info.isPartial do throwError "unsafe or partial owned declaration {n}"
      match info with
      | .axiomInfo _ => throwError "owned axiom {n}"
      | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
        unless value.isSome do throwError "owned body unavailable {n}"
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throwError "unexpected owned declaration kind {n}"
      let rootAxioms := axiomRoots.filterMap (fun (axiomName, roots) =>
        if roots.contains n then some axiomName else none)
      for axiomName in rootAxioms do
        unless allowed.contains axiomName do throwError "nonstandard axiom {axiomName} in {n}"
      let principal ← liftTermElabM <| withOptions (fun options =>
        (options.setBool `pp.fullNames true).setBool `pp.universes true) (Meta.ppExpr info.type)
      let some index := env.getModuleIdxFor? n | throwError "missing owned module {n}"
      inventory := inventory.push (Json.mkObj [
        ("name", toJson n.toString), ("module", toJson moduleNames[index.toNat]!.toString),
        ("principal_type", toJson principal.pretty), ("axioms", toJson (rootAxioms.map Name.toString)),
        ("is_unsafe", toJson info.isUnsafe), ("is_partial", toJson info.isPartial),
        ("value_available", toJson value.isSome),
        ("direct_type_value_constants", toJson ((graph[n]!).map Name.toString))])
      if inventory.size % 16 == 0 then progress s!"{inventory.size} principal types recorded"
    unless env.mainModule.toString == "Navier.Grid3.RadauMomentumTransportAudit" do
      throwError "unexpected auditor implementation module"
    let auditor := env.constants.toList.filter (fun (n, _) => !env.isImportedConst n)
    for (n, _) in auditor do
      if all.contains n then throwError "logical root reaches elaboration-time auditor {n}"
    let report := Json.mkObj [
      ("status", toJson "exact-grid3-radau-momentum-type-value-audit"),
      ("owned_modules", toJson modules), ("owned_count", toJson owned.length),
      ("owned_declarations", Json.arr inventory), ("type_value_dependency_count", toJson all.size),
      ("type_value_dependencies", toJson (all.toList.map Name.toString)),
      ("axiom_frontier", toJson axioms), ("opaque_dependencies", Json.arr opaqueRows),
      ("causal_roots", toJson (contacts.map fun (root, required) => Json.mkObj [
        ("root", toJson root.toString), ("required_contacts", toJson (required.map Name.toString))])),
      ("auditor_outside_logical_roots", toJson (auditor.map (fun (n, _) => n.toString))),
      ("actual_import_modules", toJson (moduleNames.toList.map Name.toString)),
      ("actual_local_import_modules", toJson (moduleNames.toList.filter (fun n =>
        n.toString.startsWith "Navier." || n.toString.startsWith "Minerva." ||
        n.toString.startsWith "MinervaOrder.") |>.map Name.toString |>.mergeSort (· ≤ ·)))]
    if let some destination ← liftIO (IO.getEnv "NAVIER_RADAU_MOMENTUM_REPORT") then
      let file := System.FilePath.mk destination
      unless file.isAbsolute do throwError "dependency report must be absolute"
      if ← liftIO file.pathExists then throwError "dependency report already exists"
      liftIO (IO.FS.writeFile file report.compress)
    logInfo m!"Radau momentum audit: {owned.length} owned declarations, {all.size} type/value dependencies, {contacts.length} causal roots"

#audit_radau_momentum

end Navier.Grid3.RadauMomentumTransportAudit

/- Principal type guards use complete explicit types. Each right-hand side is
the named constant itself, so extra premises or changed signs/scales fail. -/
noncomputable section
section PrincipalTypes

open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open Navier.Grid3 Navier.Grid3.FaceTable Navier.Grid3.MomentumTransport
open Navier.Grid3.RadauMomentumTransport
open scoped NNReal

example : (grid : Layout3) → AdmittedIntegerLayout grid → (Axis3 → ℝ≥0) → (Axis3 → ℝ≥0) →
    ℝ → (Faces grid → ℝ) → Stages grid → Stages grid → Pressures grid → Fin 2 → Faces grid → ℝ :=
  @residual

example : ∀ (grid : Layout3) (admitted : AdmittedIntegerLayout grid) (c rate : Axis3 → ℝ≥0)
    (volume dt : ℝ) (old : Faces grid → ℝ) (stages forces : Stages grid) (pressures : Pressures grid),
    energy grid volume (stages 1) - energy grid volume old + temporalLoss grid volume old stages +
      viscousLoss grid admitted rate volume dt stages + divergenceWork grid admitted c volume dt stages -
      externalWork grid volume dt stages forces - residualWork grid admitted c rate volume dt old stages forces pressures -
      pressureWork grid admitted c volume dt stages pressures = 0 :=
  @radau_account

example : ∀ (grid : Layout3) (volume dt : ℝ), dt ≠ 0 →
    ∀ (old : Faces grid → ℝ) (stages : Stages grid),
    temporalLoss grid volume old stages = volume * dt ^ 2 / 32 * ∑ face,
      (derivative grid dt old stages 0 face - derivative grid dt old stages 1 face) ^ 2 :=
  @temporalLoss_derivatives

example : ∀ (grid : Layout3) (admitted : AdmittedIntegerLayout grid) (c rate : Axis3 → ℝ≥0)
    (volume dt : ℝ), 0 ≤ volume → 0 < dt →
    ∀ (old : Faces grid → ℝ) (stages : Stages grid) (pressures : Pressures grid),
    (∀ stage cell, divergence grid admitted c (stages stage) cell = 0) →
    (∀ stage, scaledResidual grid admitted c rate dt old stages 0 pressures stage = 0) →
    energy grid volume (stages 1) ≤ energy grid volume old :=
  @unforced_decay

example : ∀ (grid : Layout3) (admitted : AdmittedIntegerLayout grid) (c rate : Axis3 → ℝ≥0)
    (dt : ℝ) (old : Faces grid → ℝ) (stages forces : Stages grid) (pressures : Pressures grid)
    (stage : Fin 2) (cell : Cells grid),
    divergence grid admitted c ((FaceTable.model grid admitted c).gradient (pressures stage)) cell =
      divergence grid admitted c (fun face => forces stage face -
        CenteredMomentumTransport.transport grid admitted c (stages stage) face +
        (Viscosity.model grid admitted rate).rhs (stages stage) face +
        residual grid admitted c rate dt old stages forces pressures stage face) cell -
      divergence grid admitted c (derivative grid dt old stages stage) cell :=
  @pressure_compatibility_inexact

example : ∀ (grid : Layout3) (admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0)
    (dt : ℝ) (old : Faces grid → ℝ) (stages : Stages grid) (cell : Cells grid),
    divergence grid admitted c (derivative grid dt old stages 1) cell =
      (-9 * divergence grid admitted c (stages 0) cell +
        5 * divergence grid admitted c (stages 1) cell +
        4 * divergence grid admitted c old cell) / (2 * dt) :=
  @endpoint_derivative_divergence

example : ∀ (grid : Layout3) (admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0)
    (dt : ℝ), 0 < dt → ∀ (old : Faces grid → ℝ) (stages : Stages grid) (cell : Cells grid)
    (d₀ d₁ d₂ : ℝ),
    |divergence grid admitted c old cell| ≤ d₀ →
    |divergence grid admitted c (stages 0) cell| ≤ d₁ →
    |divergence grid admitted c (stages 1) cell| ≤ d₂ →
    |divergence grid admitted c (derivative grid dt old stages 1) cell| ≤
      (9 * d₁ + 5 * d₂ + 4 * d₀) / (2 * dt) :=
  @endpoint_derivative_divergence_bound

example : ∀ (grid : Layout3) (admitted : AdmittedIntegerLayout grid) (c rate : Axis3 → ℝ≥0)
    (dt : ℝ) (old : Faces grid → ℝ) (stages forces : Stages grid) (pressures : Pressures grid),
    (∀ cell, divergence grid admitted c old cell = 0) →
    (∀ stage cell, divergence grid admitted c (stages stage) cell = 0) →
    (∀ stage, residual grid admitted c rate dt old stages forces pressures stage = 0) →
    divergence grid admitted c ((FaceTable.model grid admitted c).gradient (pressures 1)) =
      divergence grid admitted c (fun face => forces 1 face -
        CenteredMomentumTransport.transport grid admitted c (stages 1) face +
        (Viscosity.model grid admitted rate).rhs (stages 1) face) :=
  @solved_pressure_compatibility

end PrincipalTypes
end

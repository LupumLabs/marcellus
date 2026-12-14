import Lean
import Navier.Channel3.GatherRegressions

/-! Exhaustive owned declaration/type/value inventory and focused source contacts.
The elaboration-time auditor is outside the logical roots. Topology contacts do
not authenticate a native nonlinear solver or rounded arithmetic. -/

namespace Navier.Channel3.Audit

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
  if (← liftIO (IO.getEnv "NAVIER_CHANNEL3_PROGRESS")) == some "1" then
    liftIO (IO.eprintln s!"Channel3 audit: {phase}")

syntax "#audit_channel3" : command

elab_rules : command
  | `(#audit_channel3) => do
    let env ← getEnv
    -- This accessor maps the entire import header; cache it before scanning
    -- constants so module ownership does not repeatedly rebuild that array.
    let moduleNames := env.header.moduleNames
    let modules : List String := [
      "Navier.Grid3Source.Types",
      "Navier.Grid3Source.Funs",
      "Navier.Channel3.Admission",
      "Navier.Channel3.Boundary",
      "Navier.Channel3.FaceDecode",
      "Navier.Channel3.FaceIndex",
      "Navier.Channel3.FaceTable",
      "Navier.Channel3.Gather",
      "Navier.Channel3.GatherRegressions",
      "Navier.Channel3.GatherStokes",
      "Navier.Channel3.Indexing",
      "Navier.Channel3.NeighborGeometry",
      "Navier.Channel3.NeighborInverse",
      "Navier.Channel3.NeighborMeaning",
      "Navier.Channel3.NeighborSteps",
      "Navier.Channel3.Neighbors",
      "Navier.Channel3.RadauStokes",
      "Navier.Channel3.RadauWork",
      "Navier.Channel3.Regressions",
      "Navier.Channel3.SourceBridge",
      "Navier.Channel3.SourceRegressions",
      "Navier.Channel3.Stokes",
      "Navier.Channel3.Viscosity"]
    progress "starting owned inventory"
    let owned := (env.constants.toList.filterMap fun (n, _) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains moduleNames[index.toNat]!.toString then some n else none).mergeSort
        (fun a b => a.toString ≤ b.toString)
    unless !owned.isEmpty do throwError "empty Channel3 inventory"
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
      (`Navier.Channel3.layout_new_total, [`NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.new,
        `Aeneas.Std.Usize.checked_mul,
        `Aeneas.Std.Usize.checked_add]),
      (`Navier.Channel3.cell_index_spec, [`NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.cell_index]),
      (`Navier.Channel3.face_spec, [`NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face,
        `Navier.Channel3.face_y_spec]),
      (`Navier.Channel3.NeighborGeometry.face_index_of_face, [`NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face_index,
        `NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face]),
      (`Navier.Channel3.NeighborGeometry.neighbor_reverse, [`Navier.Channel3.NeighborGeometry.neighbor_coordinates,
        `Navier.Channel3.NeighborGeometry.changed_reverse,
        `Navier.Channel3.NeighborGeometry.face_index_of_face,
        `NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.component_neighbor]),
      (`Navier.Channel3.NeighborGeometry.wall_missing, [`NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.wall,
        `Navier.Channel3.NeighborGeometry.missing_iff,
        `Navier.Channel3.wall_spec]),
      (`Navier.Channel3.Gather.gather, [`Navier.Channel3.Gather.backward,
        `NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.component_neighbor,
        `Navier.Channel3.Viscosity.wallRate]),
      (`Navier.Channel3.Viscosity.wall_source, [`NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.wall,
        `Navier.Channel3.wall_spec]),
      (`Navier.Channel3.Gather.forward_iff_backward, [`Navier.Channel3.NeighborGeometry.neighbor_reverse,
        `Navier.Channel3.Gather.backward_source,
        `Navier.Channel3.Viscosity.neighbor_source]),
      (`Navier.Channel3.Gather.gather_eq_scatter, [`Navier.Channel3.Gather.gather,
        `Navier.Channel3.Gather.forward_iff_backward,
        `Navier.Channel3.Viscosity.model]),
      (`Navier.Channel3.Gather.work, [`Navier.Channel3.Gather.gather_eq_scatter,
        `Navier.Semantics.ChannelViscosity.Model.work]),
      (`Navier.Channel3.Gather.momentum_component, [`Navier.Channel3.Gather.gather_eq_scatter,
        `Navier.Channel3.Viscosity.momentum_component]),
      (`Navier.Channel3.GatherStokes.backwardEuler_account, [`Navier.Channel3.GatherStokes.backwardResidual,
        `Navier.Channel3.Gather.gather_eq_scatter,
        `Navier.Semantics.TransientStokes.backwardEuler_energy,
        `Navier.Channel3.Viscosity.dissipation_split]),
      (`Navier.Channel3.GatherStokes.radau_account, [`Navier.Channel3.GatherStokes.radauScaledResidual,
        `Navier.Channel3.Gather.gather_eq_scatter,
        `Navier.Channel3.RadauWork.time_pairing,
        `Navier.Channel3.RadauWork.stage_account,
        `Navier.Semantics.CartesianProjection.Model.pairing]),
      (`Navier.Channel3.GatherStokes.radau_unscaled_work, [`Navier.Channel3.GatherStokes.radauResidual,
        `Navier.Channel3.RadauWork.scaledResidual_eq]),
      (`Navier.Channel3.SourceRegressions.thin_constructors, [`NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.new]),
      (`Navier.Channel3.SourceRegressions.noncubic_face_seams, [`NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face]),
      (`Navier.Channel3.SourceRegressions.all_nine_source_neighbors, [`NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.component_neighbor,
        `NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face_index]),
      (`Navier.Channel3.Regressions.residual_pair_values, [`Navier.Channel3.Viscosity.component_constant_rhs,
        `Navier.Channel3.FaceTable.head_row,
        `Navier.Channel3.RadauWork.derivative]),
      (`Navier.Channel3.GatherRegressions.nine_edge_losses, [`Navier.Channel3.SourceRegressions.all_nine_source_neighbors,
        `Navier.Channel3.Gather.forward_eq_of_source,
        `Navier.Channel3.Regressions.rates]),
      (`Navier.Channel3.GatherRegressions.thin_missing_both, [`Navier.Channel3.NeighborGeometry.wall_missing,
        `Navier.Channel3.SourceRegressions.coincident_walls]),
      (`Navier.Channel3.GatherRegressions.radau_gather_residual_work, [`Navier.Channel3.GatherStokes.radau_work_eq,
        `Navier.Channel3.Regressions.residual_work_value]),
      (`Navier.Channel3.GatherRegressions.backward_gather_residual_work, [`Navier.Channel3.GatherStokes.backward_residual_eq,
        `Navier.Channel3.Regressions.backward_residual_work_value]),
      (`Navier.Channel3.Regressions.actual_divergence_nonzero, [`Navier.Channel3.Regressions.pressure_work_value]),
      (`Navier.Channel3.GatherRegressions.zero_radau_residual, [`Navier.Channel3.GatherStokes.radauScaledResidual,
        `Navier.Channel3.Gather.gather_eq_scatter])]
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
    unless env.mainModule.toString == "Navier.Channel3.Audit" do
      throwError "unexpected auditor implementation module"
    let auditor := env.constants.toList.filter (fun (n, _) => !env.isImportedConst n)
    for (n, _) in auditor do
      if all.contains n then throwError "logical root reaches elaboration-time auditor {n}"
    let report := Json.mkObj [
      ("status", toJson "exact-channel3-source-work-type-value-audit"),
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
    if let some destination ← liftIO (IO.getEnv "NAVIER_CHANNEL3_REPORT") then
      let file := System.FilePath.mk destination
      unless file.isAbsolute do throwError "dependency report must be absolute"
      if ← liftIO file.pathExists then throwError "dependency report already exists"
      liftIO (IO.FS.writeFile file report.compress)
    logInfo m!"Channel3 audit: {owned.length} owned declarations, {all.size} type/value dependencies, {contacts.length} causal roots"

#audit_channel3

end Navier.Channel3.Audit

/- Principal type guards use complete explicit types. Each right-hand side is
the named constant itself, so extra premises or changed signs/scales fail. -/
noncomputable section
section PrincipalTypes
open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.channel3.layout
open Navier.Channel3 Navier.Channel3.FaceTable
open scoped NNReal

example : ∀ shape : Triple, ∃ result : Option ChannelLayout3,
    ChannelLayout3.new shape = ok result ∧ ConstructorOutcome shape result := @layout_new_total

example : ∀ (grid : ChannelLayout3), AdmittedIntegerLayout grid →
    ∀ (face next : Usize) (axis : Axis3) (forward : Bool), face.val < grid.faces.val →
    ChannelLayout3.component_neighbor grid face axis forward = ok (some next) →
    ChannelLayout3.component_neighbor grid next axis (!forward) = ok (some face) := @NeighborGeometry.neighbor_reverse

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (face : Faces grid),
    Gather.gather grid admitted rate u face = (Viscosity.model grid admitted rate).rhs u face := @Gather.gather_eq_scatter

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ), dt ≠ 0 →
    ∀ (old u force : Stokes.Velocity grid) (pressure : Stokes.Pressure grid),
    Stokes.energy grid volume u - Stokes.energy grid volume old + Stokes.temporalLoss grid volume old u +
      Stokes.interiorLoss grid admitted rate volume dt u + Stokes.wallLoss grid admitted rate volume dt u true +
      Stokes.wallLoss grid admitted rate volume dt u false - Stokes.externalWork grid volume dt u force -
      GatherStokes.backwardResidualWork grid admitted c rate volume dt old u force pressure -
      Stokes.pressureWork grid admitted c volume dt u pressure = 0 := @GatherStokes.backwardEuler_account

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (old : Stokes.Velocity grid)
    (stages forces : RadauStokes.Stages grid) (pressures : RadauStokes.Pressures grid),
    RadauWork.energy volume (stages 1) - RadauWork.energy volume old + RadauWork.temporalLoss volume old stages +
      RadauStokes.interiorLoss grid admitted rate volume dt stages + RadauStokes.wallLoss grid admitted rate volume dt stages true +
      RadauStokes.wallLoss grid admitted rate volume dt stages false - RadauStokes.externalWork grid volume dt stages forces -
      GatherStokes.radauResidualWork grid admitted c rate volume dt old stages forces pressures -
      RadauStokes.pressureWork grid admitted c volume dt stages pressures = 0 := @GatherStokes.radau_account

example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ), dt ≠ 0 →
    ∀ (old : Stokes.Velocity grid) (stages forces : RadauStokes.Stages grid) (pressures : RadauStokes.Pressures grid),
    GatherStokes.radauResidualWork grid admitted c rate volume dt old stages forces pressures = volume * dt * RadauWork.weighted
      (fun stage => ∑ face, stages stage face * GatherStokes.radauResidual grid admitted c rate dt old stages forces pressures stage face) := @GatherStokes.radau_unscaled_work

end PrincipalTypes
end

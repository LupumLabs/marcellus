import Lean
import Navier.Channel3.CenteredRegressions

/-! Exhaustive owned declaration/type/value inventory and focused source contacts.
The elaboration-time auditor is outside the logical roots. Topology contacts do
not authenticate a native nonlinear solver or rounded arithmetic. -/

namespace Navier.Channel3.CenteredAudit

open Lean Elab Command

set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 32768

private def typeValue (info : ConstantInfo) : NameSet :=
  info.type.getUsedConstantsAsSet ++ (match info.value? (allowOpaque := true) with
    | some value => value.getUsedConstantsAsSet
    | none => {})

private def kernelDeps (info : ConstantInfo) : NameSet :=
  typeValue info ++ (match info with
    -- Constructor types belong to the logical meaning of an inductive.
    | .inductInfo value => value.ctors.foldl (fun names ctor => names.insert ctor) {}
    | _ => {})

private partial def dependencyGraph (env : Environment) (pending : List Name)
    (seen : NameSet := {}) (graph : Std.HashMap Name (List Name) := {}) :
    Except String (NameSet × Std.HashMap Name (List Name)) :=
  match pending with
  | [] => .ok (seen, graph)
  | n :: rest =>
    if seen.contains n then dependencyGraph env rest seen graph
    else match env.checked.get.find? n with
      | none => .error s!"missing dependency {n}"
      | some info =>
        let direct := (kernelDeps info).toList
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
  if (← liftIO (IO.getEnv "NAVIER_CENTERED_CHANNEL3_PROGRESS")) == some "1" then
    liftIO (IO.eprintln s!"Centered Channel3 audit: {phase}")

syntax "#audit_centered_channel3" : command

elab_rules : command
  | `(#audit_centered_channel3) => do
    let env ← getEnv
    -- This accessor maps the entire import header; cache it before scanning
    -- constants so module ownership does not repeatedly rebuild that array.
    let moduleNames := env.header.moduleNames
    let modules : List String := [
      "Navier.Grid3Source.Types",
      "Navier.Grid3Source.Funs",
      "Navier.Channel3.CenteredBoundary",
      "Navier.Channel3.CenteredCoordinates",
      "Navier.Channel3.CenteredCutRegressions",
      "Navier.Channel3.CenteredDivergence",
      "Navier.Channel3.CenteredFlux",
      "Navier.Channel3.CenteredIncidence",
      "Navier.Channel3.CenteredMomentum",
      "Navier.Channel3.CenteredRegressionEvaluation",
      "Navier.Channel3.CenteredRegressions",
      "Navier.Channel3.CenteredSelectorGeometry",
      "Navier.Channel3.CenteredSelectorSource",
      "Navier.Channel3.CenteredSelectors",
      "Navier.Channel3.CenteredSourceRegressions",
      "Navier.Channel3.CenteredStokes",
      "Navier.Channel3.CenteredTransport",
      "Navier.Channel3.CenteredWorkRegressions"]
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
    let mut expressionGraph : Std.HashMap Name (List Name) := {}
    let mut structuralEdges : Array Json := #[]
    for n in all.toList do
      let some info := env.checked.get.find? n | throwError "missing kernel declaration {n}"
      expressionGraph := expressionGraph.insert n (typeValue info).toList
      match info with
      | .inductInfo value => structuralEdges := structuralEdges.push (Json.mkObj [
          ("inductive", toJson n.toString), ("constructors", toJson (value.ctors.map Name.toString))])
      | _ => pure ()
    let expressionAll ← match reachableCached expressionGraph owned with
      | .ok names => pure names
      | .error error => throwError error
    progress s!"{expressionAll.size} expression dependencies; {all.size} kernel dependencies"
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    let mut axioms : Array String := #[]
    let mut opaqueRows : Array Json := #[]
    for n in all.toList do
      let some info := env.checked.get.find? n | throwError "missing reached declaration {n}"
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
      (`Navier.Channel3.CenteredSelectors.source_total, [`Navier.Channel3.CenteredSelectors.advector_contacts,
        `NavierGrid3Source.cartesian.channel3.advection_layout.ChannelLayout3.centered_boundary,
        `NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face,
        `NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face_index]),
      (`Navier.Channel3.CenteredSelectors.inequality_y, [`Aeneas.Std.core.cmp.PartialEq.ne.trait_default]),
      (`Navier.Channel3.CenteredSelectors.source_none_iff, [`Navier.Channel3.CenteredSelectors.source_total,
        `Navier.Channel3.CenteredSelectors.source_out_of_range]),
      (`Navier.Channel3.CenteredSelectors.opposite_query, [`Navier.Channel3.NeighborGeometry.neighbor_reverse,
        `Navier.Channel3.CenteredSelectors.source_total]),
      (`Navier.Channel3.CenteredSelectors.selected_source, [`Navier.Channel3.CenteredSelectors.source_total_with_record]),
      (`Navier.Channel3.CenteredIncidence.selected_advector_heads, [`Navier.Channel3.CenteredIncidence.advance_commute,
        `Navier.Channel3.CenteredIncidence.neighbor_tail_point,
        `Navier.Channel3.CenteredSelectors.selected_components]),
      (`Navier.Channel3.CenteredCoordinates.selected_description, [`Navier.Channel3.CenteredSelectors.selected_meaning,
        `Navier.Channel3.CenteredCoordinates.pack_at_face,
        `Navier.Channel3.CenteredIncidence.selected_advector_tails,
        `Navier.Channel3.CenteredIncidence.finite_head_point]),
      (`Navier.Channel3.CenteredFlux.gather_eq_scatter, [`Navier.Channel3.CenteredFlux.gather,
        `Navier.Channel3.CenteredFlux.scatter,
        `Navier.Channel3.CenteredSelectors.opposite_query,
        `Navier.Channel3.Gather.forward_iff_backward]),
      (`Navier.Channel3.CenteredDivergence.dual_divergence, [`Navier.Channel3.CenteredIncidence.selected_advector_heads,
        `Navier.Channel3.CenteredDivergence.primal_components,
        `Navier.Channel3.CenteredDivergence.positive_speed,
        `Navier.Channel3.CenteredDivergence.negative_speed]),
      (`Navier.Channel3.CenteredDivergence.energy_work, [`Navier.Channel3.CenteredDivergence.dual_divergence,
        `Navier.Channel3.CenteredTransport.energy_work,
        `Navier.Channel3.CenteredFlux.gather_eq_scatter]),
      (`Navier.Channel3.CenteredMomentum.component_momentum, [`Navier.Channel3.CenteredSelectors.selected_cut_meaning,
        `Navier.Channel3.CenteredMomentum.cut_trace_eq,
        `Navier.Channel3.CenteredFlux.gather_eq_scatter]),
      (`Navier.Channel3.CenteredMomentum.reaction_account, [`Navier.Channel3.CenteredMomentum.component_momentum,
        `Navier.Channel3.CenteredMomentum.reaction]),
      (`Navier.Channel3.CenteredStokes.backwardEuler_account, [`Navier.Channel3.CenteredStokes.residual,
        `Navier.Channel3.CenteredStokes.divergence_work_eq,
        `Navier.Channel3.Gather.gather_eq_scatter,
        `Navier.Semantics.TransientStokes.backwardEuler_energy]),
      (`Navier.Channel3.CenteredStokes.radau_account, [`Navier.Channel3.CenteredStokes.radauScaledResidual,
        `Navier.Channel3.CenteredStokes.radau_divergence_work_eq,
        `Navier.Channel3.RadauWork.time_pairing,
        `Navier.Channel3.Gather.gather_eq_scatter]),
      (`Navier.Channel3.CenteredStokes.radau_unscaled_work, [`Navier.Channel3.CenteredStokes.radauResidual,
        `Navier.Channel3.RadauWork.scaledResidual_eq]),
      (`Navier.Channel3.CenteredStokes.unforced_decay, [`Navier.Channel3.CenteredStokes.solved_unforced_account,
        `Navier.Channel3.CenteredStokes.total_viscous_nonnegative]),
      (`Navier.Channel3.CenteredStokes.radau_unforced_decay, [`Navier.Channel3.CenteredStokes.radau_solved_unforced_account,
        `Navier.Channel3.CenteredStokes.radau_total_viscous_nonnegative]),
      (`Navier.Channel3.CenteredSourceRegressions.all_nine_source, [`Navier.Channel3.CenteredSelectors.selected_source,
        `Navier.Channel3.CenteredCoordinates.selected_description]),
      (`Navier.Channel3.CenteredSourceRegressions.all_nine_flux_values, [`Navier.Channel3.CenteredSourceRegressions.all_nine_source,
        `Navier.Channel3.CenteredRegressionEvaluation.flux_value_cast]),
      (`Navier.Channel3.CenteredSourceRegressions.thin_two_distinct_cuts, [`Navier.Channel3.CenteredCoordinates.selected_description]),
      (`Navier.Channel3.CenteredCutRegressions.dropped_cut_counterexample, [`Navier.Channel3.CenteredCutRegressions.rational_complete_work,
        `Navier.Channel3.CenteredCutRegressions.rational_dropped_work,
        `Navier.Channel3.CenteredRegressionEvaluation.work_cast,
        `Navier.Channel3.CenteredCutRegressions.dropped_cast]),
      (`Navier.Channel3.CenteredCutRegressions.actual_divergence_zero, [`Navier.Channel3.CenteredRegressionEvaluation.divergence_cast,
        `Navier.Channel3.CenteredCutRegressions.rational_divergence_zero]),
      (`Navier.Channel3.CenteredCutRegressions.asymmetric_cut_reactions, [`Navier.Channel3.CenteredRegressionEvaluation.component_cast,
        `Navier.Channel3.CenteredRegressionEvaluation.cut_trace_cast,
        `Navier.Channel3.CenteredCutRegressions.asymmetric_cut_numbers]),
      (`Navier.Channel3.CenteredCutRegressions.divergence_term_necessary, [`Navier.Channel3.CenteredRegressionEvaluation.divergence_cast,
        `Navier.Channel3.CenteredCutRegressions.open_divergence_numbers]),
      (`Navier.Channel3.CenteredWorkRegressions.nonlinear_radau_channels, [`Navier.Channel3.CenteredWorkRegressions.nonlinear_residual_work,
        `Navier.Channel3.Regressions.residual_pair_values,
        `Navier.Channel3.Regressions.viscous_loss_values,
        `Navier.Channel3.Regressions.pressure_work_value]),
      (`Navier.Channel3.CenteredWorkRegressions.nonlinear_backward_channels, [`Navier.Channel3.CenteredWorkRegressions.nonlinear_backward_residual_work,
        `Navier.Channel3.Regressions.backward_residual_pair,
        `Navier.Channel3.Regressions.backward_physical_values]),
      (`Navier.Channel3.CenteredWorkRegressions.zero_original_radau, [`Navier.Channel3.CenteredStokes.radauScaledResidual,
        `Navier.Channel3.CenteredWorkRegressions.zero_convection]),
      (`Navier.Channel3.CenteredRegressions.thin_constant_control, [`Navier.Channel3.CenteredRegressions.thin_constant_numbers,
        `Navier.Channel3.CenteredRegressionEvaluation.cut_trace_cast]),
      (`Navier.Channel3.CenteredRegressions.thin_viscous_control, [`Navier.Channel3.CenteredRegressionEvaluation.viscous_cast,
        `Navier.Channel3.CenteredRegressions.thin_viscous_numbers,
        `Navier.Channel3.Gather.backward_source,
        `Navier.Channel3.Viscosity.wallOption_description])]
    for (root, required) in contacts do
      unless owned.contains root && !required.isEmpty do throwError "invalid causal root {root}"
      let reached ← match reachableCached expressionGraph [root] with
        | .ok names => pure names
        | .error error => throwError error
      for dependency in required do
        unless reached.contains dependency do throwError "causal root {root} misses {dependency}"
    for root in [`Navier.Channel3.CenteredWorkRegressions.nonlinear_radau_channels,
        `Navier.Channel3.CenteredWorkRegressions.nonlinear_backward_channels,
        `Navier.Channel3.CenteredCutRegressions.dropped_cut_counterexample] do
      let reached ← match reachableCached graph [root] with
        | .ok names => pure names
        | .error error => throwError error
      for forbidden in [`Navier.Channel3.CenteredStokes.backwardEuler_account,
          `Navier.Channel3.CenteredStokes.radau_account,
          `Navier.Channel3.GatherStokes.backwardEuler_account,
          `Navier.Channel3.GatherStokes.radau_account] do
        if reached.contains forbidden then throwError "finite channel computation depends on final account {root} / {forbidden}"
    progress "all causal source contacts checked"
    let mut inventory : Array Json := #[]
    for n in owned do
      let some info := env.checked.get.find? n | throwError "missing owned declaration {n}"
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
        ("direct_type_value_constants", toJson ((expressionGraph[n]!).map Name.toString)),
        ("direct_kernel_constants", toJson ((graph[n]!).map Name.toString))])
      if inventory.size % 16 == 0 then progress s!"{inventory.size} principal types recorded"
    unless env.mainModule.toString == "Navier.Channel3.CenteredAudit" do
      throwError "unexpected auditor implementation module"
    let auditor := env.constants.toList.filter (fun (n, _) => !env.isImportedConst n)
    for (n, _) in auditor do
      if all.contains n then throwError "logical root reaches elaboration-time auditor {n}"
    let report := Json.mkObj [
      ("status", toJson "exact-centered-channel3-source-work-type-value-audit"),
      ("owned_modules", toJson modules), ("owned_count", toJson owned.length),
      ("owned_declarations", Json.arr inventory), ("type_value_dependency_count", toJson expressionAll.size),
      ("type_value_dependencies", toJson (expressionAll.toList.map Name.toString)),
      ("kernel_dependency_count", toJson all.size),
      ("kernel_dependencies", toJson (all.toList.map Name.toString)),
      ("inductive_constructor_edges", Json.arr structuralEdges),
      ("causal_graph", toJson "checked type/value expression constants"),
      ("axiom_graph", toJson "checked type/value expressions plus inductive constructors"),
      ("fixture_independence_graph", toJson "kernel closure including inductive constructors"),
      ("axiom_frontier", toJson axioms), ("opaque_dependencies", Json.arr opaqueRows),
      ("causal_roots", toJson (contacts.map fun (root, required) => Json.mkObj [
        ("root", toJson root.toString), ("required_contacts", toJson (required.map Name.toString))])),
      ("auditor_outside_logical_roots", toJson (auditor.map (fun (n, _) => n.toString))),
      ("actual_import_modules", toJson (moduleNames.toList.map Name.toString)),
      ("actual_local_import_modules", toJson (moduleNames.toList.filter (fun n =>
        n.toString.startsWith "Navier." || n.toString.startsWith "Minerva." ||
        n.toString.startsWith "MinervaOrder.") |>.map Name.toString |>.mergeSort (· ≤ ·)))]
    if let some destination ← liftIO (IO.getEnv "NAVIER_CENTERED_CHANNEL3_REPORT") then
      let file := System.FilePath.mk destination
      unless file.isAbsolute do throwError "dependency report must be absolute"
      if ← liftIO file.pathExists then throwError "dependency report already exists"
      liftIO (IO.FS.writeFile file report.compress)
    logInfo m!"Centered Channel3 audit: {owned.length} owned declarations, {expressionAll.size} expression dependencies, {all.size} kernel dependencies, {contacts.length} causal roots"

#audit_centered_channel3

end Navier.Channel3.CenteredAudit

/- Complete explicit principal types; each RHS is the named theorem itself. -/
noncomputable section
open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.channel3.layout
open NavierGrid3Source.cartesian.channel3.advection_layout (CenteredBoundary3 ChannelSide3)
open Navier.Channel3 Navier.Channel3.FaceTable
open Navier.Channel3.CenteredTransport
open scoped NNReal
local instance : DecidableEq Axis3 := Classical.decEq _

section
open CenteredSelectors
example : ∀ (grid : ChannelLayout3) (_admitted : AdmittedIntegerLayout grid)
    (face : Usize) (direction : Axis3) (forward : Bool),
    source grid face direction forward = ok none ↔ grid.faces.val ≤ face.val := @CenteredSelectors.source_none_iff
end

section
open CenteredSelectors
example : ∀ (grid : ChannelLayout3) (_admitted : AdmittedIntegerLayout grid)
    (face minus plus first second : Usize) (direction : Axis3) (forward : Bool)
    (_inside : face.val < grid.faces.val)
    (_called : source grid face direction forward = ok (some (.Interior minus plus first second))),
    source grid minus direction true = ok (some (.Interior minus plus first second)) ∧
      source grid plus direction false = ok (some (.Interior minus plus first second)) := @CenteredSelectors.opposite_query
end

section
open CenteredFlux
example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (interior : InteriorKernel grid) (cut : CutKernel grid) (face : Faces grid),
    gather grid admitted c interior cut face = scatter grid admitted c interior cut face := @CenteredFlux.gather_eq_scatter
end

section
open CenteredDivergence
example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (face : Faces grid),
    dualDivergence grid admitted c u face =
      ((FaceTable.model grid admitted c).divergence u (tail grid admitted face) +
        (FaceTable.model grid admitted c).divergence u (head grid admitted face)) / 2 := @CenteredDivergence.dual_divergence
end

section
open CenteredDivergence
example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ),
    2 * (∑ face, u face * convection grid admitted c u face) =
      ∑ face, u face ^ 2 *
        (((FaceTable.model grid admitted c).divergence u (tail grid admitted face) +
          (FaceTable.model grid admitted c).divergence u (head grid admitted face)) / 2) := @CenteredDivergence.energy_work
end

section
open CenteredMomentum
example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (component : Axis3),
    componentSum grid admitted (convection grid admitted c u) component =
      if component = .Y then (c .Y : ℝ) * (cutTrace grid admitted u .Upper - cutTrace grid admitted u .Lower) else 0 := @CenteredMomentum.component_momentum
end

section
open CenteredStokes
example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (_nonzero : dt ≠ 0)
    (old u force : Stokes.Velocity grid) (pressure : Stokes.Pressure grid),
    Stokes.energy grid volume u - Stokes.energy grid volume old + Stokes.temporalLoss grid volume old u +
      Stokes.interiorLoss grid admitted rate volume dt u + Stokes.wallLoss grid admitted rate volume dt u true +
      Stokes.wallLoss grid admitted rate volume dt u false + divergenceWork grid admitted c volume dt u -
      Stokes.externalWork grid volume dt u force - residualWork grid admitted c rate volume dt old u force pressure -
      Stokes.pressureWork grid admitted c volume dt u pressure = 0 := @CenteredStokes.backwardEuler_account
end

section
open CenteredStokes
example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (old : Stokes.Velocity grid)
    (stages forces : RadauStokes.Stages grid) (pressures : RadauStokes.Pressures grid),
    RadauWork.energy volume (stages 1) - RadauWork.energy volume old + RadauWork.temporalLoss volume old stages +
      RadauStokes.interiorLoss grid admitted rate volume dt stages + RadauStokes.wallLoss grid admitted rate volume dt stages true +
      RadauStokes.wallLoss grid admitted rate volume dt stages false + radauDivergenceWork grid admitted c volume dt stages -
      RadauStokes.externalWork grid volume dt stages forces - radauResidualWork grid admitted c rate volume dt old stages forces pressures -
      RadauStokes.pressureWork grid admitted c volume dt stages pressures = 0 := @CenteredStokes.radau_account
end

section
open CenteredStokes
example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (_volume_nonnegative : 0 ≤ volume) (_dt_positive : 0 < dt)
    (old u : Stokes.Velocity grid) (pressure : Stokes.Pressure grid)
    (_solved : residual grid admitted c rate dt old u 0 pressure = 0)
    (_closed : ∀ cell, (FaceTable.model grid admitted c).divergence u cell = 0),
    Stokes.energy grid volume u ≤ Stokes.energy grid volume old := @CenteredStokes.unforced_decay
end

section
open CenteredStokes
example : ∀ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (_volume_nonnegative : 0 ≤ volume) (_dt_nonnegative : 0 ≤ dt)
    (old : Stokes.Velocity grid) (stages : RadauStokes.Stages grid) (pressures : RadauStokes.Pressures grid)
    (_solved : ∀ stage face, radauScaledResidual grid admitted c rate dt old stages 0 pressures stage face = 0)
    (_closed : ∀ stage cell, (FaceTable.model grid admitted c).divergence (stages stage) cell = 0),
    RadauWork.energy volume (stages 1) ≤ RadauWork.energy volume old := @CenteredStokes.radau_unforced_decay
end

end

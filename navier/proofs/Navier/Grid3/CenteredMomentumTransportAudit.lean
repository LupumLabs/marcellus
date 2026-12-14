import Lean
import Navier.Grid3.CenteredMomentumTransportRegressions

/-! Exhaustive owned declaration/type/value inventory and focused source contacts.
The elaboration-time auditor is outside the logical roots. Topology contacts do
not authenticate a native nonlinear solver or rounded arithmetic. -/

namespace Navier.Grid3.CenteredMomentumTransportAudit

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
  if (← liftIO (IO.getEnv "NAVIER_CENTERED_MOMENTUM_PROGRESS")) == some "1" then
    liftIO (IO.eprintln s!"Centered momentum audit: {phase}")

syntax "#audit_centered_momentum" : command

elab_rules : command
  | `(#audit_centered_momentum) => do
    let env ← getEnv
    -- This accessor maps the entire import header; cache it before scanning
    -- constants so module ownership does not repeatedly rebuild that array.
    let moduleNames := env.header.moduleNames
    let modules : List String := [
      "Navier.Grid3.CenteredMomentumTransport", "Navier.Grid3.CenteredMomentumTransportRegressions"]
    progress "starting owned inventory"
    let owned := (env.constants.toList.filterMap fun (n, _) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains moduleNames[index.toNat]!.toString then some n else none).mergeSort
        (fun a b => a.toString ≤ b.toString)
    unless !owned.isEmpty do throwError "empty centered momentum inventory"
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
      (`Navier.Grid3.CenteredMomentumTransport.momentum_cancellation, [
        `Navier.Grid3.MomentumTransport.flux_total,
        `Navier.Grid3.Stencils.neighbor_sum]),
      (`Navier.Grid3.CenteredMomentumTransport.dual_divergence, [
        `Navier.Grid3.MomentumTransport.dual_divergence,
        `Navier.Grid3.Translations.neighbor_commute,
        `Navier.Grid3.Stencils.divergence_stencil,
        `NavierGrid3Source.cartesian.grid3.layout.Layout3.neighbor]),
      (`Navier.Grid3.CenteredMomentumTransport.component_energy_work, [
        `Navier.Grid3.CenteredMomentumTransport.centered_identity,
        `Navier.Grid3.MomentumTransport.flux_pairing,
        `Navier.Grid3.FaceTable.neighbor_source]),
      (`Navier.Grid3.CenteredMomentumTransport.backwardEuler_account, [
        `Navier.Semantics.TransientStokes.backwardEuler_energy,
        `Navier.Semantics.CartesianProjection.Model.pairing,
        `Navier.Grid3.CenteredMomentumTransport.linear_residual,
        `Navier.Grid3.CenteredMomentumTransport.energy_work,
        `Navier.Grid3.Viscosity.model]),
      (`Navier.Grid3.CenteredMomentumTransport.unforced_decay, [
        `Navier.Grid3.CenteredMomentumTransport.solved_unforced_account,
        `Navier.Grid3.CenteredMomentumTransport.temporalLoss_nonnegative,
        `Navier.Grid3.Viscosity.dissipation_nonnegative,
        `Navier.Grid3.CenteredMomentumTransport.residual]),
      (`Navier.Grid3.CenteredMomentumTransportRegressions.noncubic_constructor, [
        `NavierGrid3Source.cartesian.grid3.layout.Layout3.new]),
      (`Navier.Grid3.CenteredMomentumTransportRegressions.all_axis_source_seams, [
        `NavierGrid3Source.cartesian.grid3.layout.Layout3.neighbor]),
      (`Navier.Grid3.CenteredMomentumTransportRegressions.all_axis_face_indices, [
        `NavierGrid3Source.cartesian.grid3.layout.Layout3.face_index]),
      (`Navier.Grid3.CenteredMomentumTransportRegressions.component_work, [
        `Navier.Grid3.Coordinates.cell_sum,
        `Navier.Grid3.Coordinates.neighbor_flatten,
        `Navier.Grid3.MomentumTransport.flux_pairing]),
      (`Navier.Grid3.CenteredMomentumTransportRegressions.signed_divergence_work, [
        `Navier.Grid3.CenteredMomentumTransport.energy_work,
        `Navier.Grid3.CenteredMomentumTransportRegressions.component_work]),
      (`Navier.Grid3.CenteredMomentumTransportRegressions.residual_work_value, [
        `Navier.Grid3.CenteredMomentumTransport.residual,
        `Navier.Grid3.Viscosity.work,
        `Navier.Grid3.Stencils.gradient_encode,
        `Navier.Grid3.CenteredMomentumTransportRegressions.time_pairing]),
      (`Navier.Grid3.CenteredMomentumTransportRegressions.complete_residual_account, [
        `Navier.Grid3.CenteredMomentumTransportRegressions.residual_work_value,
        `Navier.Semantics.CartesianProjection.Model.pairing,
        `Navier.Grid3.CenteredMomentumTransportRegressions.energy_values]),
      (`Navier.Grid3.CenteredMomentumTransportRegressions.mean_forcing_residual_zero, [
        `Navier.Grid3.CenteredMomentumTransportRegressions.constant_viscous_zero,
        `Navier.Grid3.CenteredMomentumTransport.constant_convection,
        `Navier.Grid3.CenteredMomentumTransport.residual])]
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
    unless env.mainModule.toString == "Navier.Grid3.CenteredMomentumTransportAudit" do
      throwError "unexpected auditor implementation module"
    let auditor := env.constants.toList.filter (fun (n, _) => !env.isImportedConst n)
    for (n, _) in auditor do
      if all.contains n then throwError "logical root reaches elaboration-time auditor {n}"
    let report := Json.mkObj [
      ("status", toJson "exact-grid3-centered-momentum-type-value-audit"),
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
    if let some destination ← liftIO (IO.getEnv "NAVIER_CENTERED_MOMENTUM_REPORT") then
      let file := System.FilePath.mk destination
      unless file.isAbsolute do throwError "dependency report must be absolute"
      if ← liftIO file.pathExists then throwError "dependency report already exists"
      liftIO (IO.FS.writeFile file report.compress)
    logInfo m!"Centered momentum audit: {owned.length} owned declarations, {all.size} type/value dependencies, {contacts.length} causal roots"

#audit_centered_momentum

end Navier.Grid3.CenteredMomentumTransportAudit

section ContractTypes

set_option pp.unicode.fun true
set_option format.width 120
set_option pp.universes true
set_option pp.fullNames true

/-- info: Navier.Grid3.CenteredMomentumTransport.residual : (grid : NavierGrid3Source.cartesian.grid3.layout.Layout3) →
  Navier.Grid3.AdmittedIntegerLayout grid →
    (NavierGrid3Source.cartesian.grid3.Axis3 → NNReal) →
      (NavierGrid3Source.cartesian.grid3.Axis3 → NNReal) →
        ℝ →
          (Navier.Grid3.FaceTable.Faces grid → ℝ) →
            (Navier.Grid3.FaceTable.Faces grid → ℝ) →
              (Navier.Grid3.FaceTable.Faces grid → ℝ) →
                (Navier.Grid3.FaceTable.Cells grid → ℝ) → Navier.Grid3.FaceTable.Faces grid → ℝ -/
#guard_msgs in
#check @Navier.Grid3.CenteredMomentumTransport.residual

/-- info: Navier.Grid3.CenteredMomentumTransport.component_energy_work : ∀
  (grid : NavierGrid3Source.cartesian.grid3.layout.Layout3) (admitted : Navier.Grid3.AdmittedIntegerLayout grid)
  (c : NavierGrid3Source.cartesian.grid3.Axis3 → NNReal) (u : Navier.Grid3.FaceTable.Faces grid → ℝ)
  (component : Fin 3),
  Eq.{1}
    (HMul.hMul.{0, 0, 0} 2
      (∑ cell,
        HMul.hMul.{0, 0, 0} (Navier.Grid3.MomentumTransport.faceValue grid admitted u component cell)
          (Navier.Grid3.CenteredMomentumTransport.convection grid admitted c u component cell)))
    (Navier.Grid3.MomentumTransport.divergenceWork grid admitted c u component) -/
#guard_msgs in
#check @Navier.Grid3.CenteredMomentumTransport.component_energy_work

/-- info: Navier.Grid3.CenteredMomentumTransport.backwardEuler_account : ∀
  (grid : NavierGrid3Source.cartesian.grid3.layout.Layout3) (admitted : Navier.Grid3.AdmittedIntegerLayout grid)
  (c rate : NavierGrid3Source.cartesian.grid3.Axis3 → NNReal) (volume dt : ℝ),
  Ne.{1} dt 0 →
    ∀ (old u force : Navier.Grid3.FaceTable.Faces grid → ℝ) (pressure : Navier.Grid3.FaceTable.Cells grid → ℝ),
      Eq.{1}
        (HSub.hSub.{0, 0, 0}
          (HSub.hSub.{0, 0, 0}
            (HSub.hSub.{0, 0, 0}
              (HAdd.hAdd.{0, 0, 0}
                (HAdd.hAdd.{0, 0, 0}
                  (HAdd.hAdd.{0, 0, 0}
                    (HSub.hSub.{0, 0, 0} (Navier.Grid3.MomentumTransport.energy grid volume u)
                      (Navier.Grid3.MomentumTransport.energy grid volume old))
                    (Navier.Grid3.CenteredMomentumTransport.temporalLoss grid volume old u))
                  (Navier.Grid3.CenteredMomentumTransport.viscousLoss grid admitted rate volume dt u))
                (Navier.Grid3.CenteredMomentumTransport.divergenceWork grid admitted c volume dt u))
              (Navier.Grid3.CenteredMomentumTransport.externalWork grid volume dt u force))
            (Navier.Grid3.CenteredMomentumTransport.residualWork grid admitted c rate volume dt old u force pressure))
          (Navier.Grid3.CenteredMomentumTransport.pressureWork grid admitted c volume dt u pressure))
        0 -/
#guard_msgs in
#check @Navier.Grid3.CenteredMomentumTransport.backwardEuler_account

/-- info: Navier.Grid3.CenteredMomentumTransport.solved_unforced_account : ∀
  (grid : NavierGrid3Source.cartesian.grid3.layout.Layout3) (admitted : Navier.Grid3.AdmittedIntegerLayout grid)
  (c rate : NavierGrid3Source.cartesian.grid3.Axis3 → NNReal) (volume dt : ℝ),
  Ne.{1} dt 0 →
    ∀ (old u : Navier.Grid3.FaceTable.Faces grid → ℝ) (pressure : Navier.Grid3.FaceTable.Cells grid → ℝ),
      (∀ (cell : Navier.Grid3.FaceTable.Cells grid),
          Eq.{1} (Navier.Grid3.MomentumTransport.divergence grid admitted c u cell) 0) →
        Eq.{1} (Navier.Grid3.CenteredMomentumTransport.residual grid admitted c rate dt old u 0 pressure) 0 →
          Eq.{1}
            (HAdd.hAdd.{0, 0, 0}
              (HAdd.hAdd.{0, 0, 0} (Navier.Grid3.MomentumTransport.energy grid volume u)
                (Navier.Grid3.CenteredMomentumTransport.temporalLoss grid volume old u))
              (Navier.Grid3.CenteredMomentumTransport.viscousLoss grid admitted rate volume dt u))
            (Navier.Grid3.MomentumTransport.energy grid volume old) -/
#guard_msgs in
#check @Navier.Grid3.CenteredMomentumTransport.solved_unforced_account

/-- info: Navier.Grid3.CenteredMomentumTransport.unforced_decay : ∀ (grid : NavierGrid3Source.cartesian.grid3.layout.Layout3)
  (admitted : Navier.Grid3.AdmittedIntegerLayout grid) (c rate : NavierGrid3Source.cartesian.grid3.Axis3 → NNReal)
  (volume dt : ℝ),
  LE.le.{0} 0 volume →
    LT.lt.{0} 0 dt →
      ∀ (old u : Navier.Grid3.FaceTable.Faces grid → ℝ) (pressure : Navier.Grid3.FaceTable.Cells grid → ℝ),
        (∀ (cell : Navier.Grid3.FaceTable.Cells grid),
            Eq.{1} (Navier.Grid3.MomentumTransport.divergence grid admitted c u cell) 0) →
          Eq.{1} (Navier.Grid3.CenteredMomentumTransport.residual grid admitted c rate dt old u 0 pressure) 0 →
            LE.le.{0} (Navier.Grid3.MomentumTransport.energy grid volume u)
              (Navier.Grid3.MomentumTransport.energy grid volume old) -/
#guard_msgs in
#check @Navier.Grid3.CenteredMomentumTransport.unforced_decay

end ContractTypes

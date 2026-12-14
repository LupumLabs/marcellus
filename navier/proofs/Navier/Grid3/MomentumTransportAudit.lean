import Lean
import Navier.Grid3.MomentumTransportRegressions

/-! Complete owned type/value audit with focused public contract guards.
Source contacts establish the admitted topology only. No native flux or rounded
predictor implementation is authenticated by this exact-real proof. -/

namespace Navier.Grid3.MomentumTransportAudit

open Lean Elab Command

set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 32768

private def typeValue (info : ConstantInfo) : NameSet :=
  info.type.getUsedConstantsAsSet ++ match info.value? (allowOpaque := true) with
    | some value => value.getUsedConstantsAsSet
    | none => {}

private partial def reachable (env : Environment) (pending : List Name)
    (seen : NameSet := {}) : Except String NameSet :=
  match pending with
  | [] => .ok seen
  | n :: rest =>
    if seen.contains n then reachable env rest seen
    else match env.find? n with
      | none => .error s!"missing dependency {n}"
      | some info => reachable env ((typeValue info).toList ++ rest) (seen.insert n)

private partial def reachableCached (graph : Std.HashMap Name (List Name)) (pending : List Name)
    (seen : NameSet := {}) : Except String NameSet :=
  match pending with
  | [] => .ok seen
  | n :: rest =>
    if seen.contains n then reachableCached graph rest seen
    else match graph[n]? with
      | none => .error s!"missing cached dependency {n}"
      | some direct => reachableCached graph (direct ++ rest) (seen.insert n)

syntax "#audit_momentum_transport" : command

elab_rules : command
  | `(#audit_momentum_transport) => do
    let env ← getEnv
    let modules : List String := [
      "Navier.Grid3.MomentumTransport", "Navier.Grid3.MomentumTransportRegressions"]
    let owned := (env.constants.toList.filterMap fun (n, _) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some n else none).mergeSort
        (fun a b => a.toString ≤ b.toString)
    unless !owned.isEmpty do throwError "empty momentum-transport inventory"
    for moduleName in modules do
      unless owned.any (fun n => match env.getModuleIdxFor? n with
        | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "owned module absent {moduleName}"
    let all ← match reachable env owned with
      | .ok names => pure names
      | .error error => throwError error
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    let mut graph : Std.HashMap Name (List Name) := {}
    let mut axioms : Array String := #[]
    let mut opaqueRows : Array Json := #[]
    for n in all.toList do
      let some info := env.find? n | throwError "missing reached declaration {n}"
      unless !info.isUnsafe && !info.isPartial do throwError "unsafe or partial logical dependency {n}"
      graph := graph.insert n (typeValue info).toList
      match info with
      | .axiomInfo _ =>
        unless allowed.contains n do throwError "nonstandard axiom {n}"
        axioms := axioms.push n.toString
      | .opaqueInfo _ =>
        unless (info.value? (allowOpaque := true)).isSome do throwError "opaque body unavailable {n}"
        opaqueRows := opaqueRows.push (Json.mkObj [("name", toJson n.toString), ("value_available", toJson true)])
      | _ => pure ()
    let contacts : List (Name × List Name) := [
      (`Navier.Grid3.MomentumTransport.shift_source, [
        `NavierGrid3Source.cartesian.grid3.layout.Layout3.neighbor,
        `Navier.Grid3.FaceTable.neighbor_source]),
      (`Navier.Grid3.MomentumTransport.faceValue_source, [
        `NavierGrid3Source.cartesian.grid3.layout.Layout3.face_index,
        `Navier.Grid3.FaceTable.face_index_source]),
      (`Navier.Grid3.MomentumTransport.dual_divergence, [
        `Navier.Grid3.Translations.neighbor_commute,
        `Navier.Grid3.Stencils.divergence_stencil,
        `NavierGrid3Source.cartesian.grid3.layout.Layout3.neighbor]),
      (`Navier.Grid3.MomentumTransport.momentum_cancellation, [
        `Navier.Grid3.MomentumTransport.flux_total,
        `Navier.Grid3.Stencils.neighbor_sum,
        `Navier.Grid3.FaceTable.neighborEquivalence]),
      (`Navier.Grid3.MomentumTransport.component_energy_work, [
        `Navier.Grid3.MomentumTransport.donor_identity,
        `Navier.Grid3.MomentumTransport.flux_pairing,
        `Navier.Grid3.MomentumTransport.summation_by_parts,
        `Navier.Grid3.FaceTable.neighbor_source]),
      (`Navier.Grid3.MomentumTransport.predictor_energy, [
        `Navier.Grid3.MomentumTransport.energy_work,
        `Navier.Grid3.MomentumTransport.component_energy_work,
        `Navier.Grid3.MomentumTransport.predictor]),
      (`Navier.Grid3.MomentumTransportRegressions.noncubic_constructor, [
        `NavierGrid3Source.cartesian.grid3.layout.Layout3.new]),
      (`Navier.Grid3.MomentumTransportRegressions.all_axis_source_seams, [
        `NavierGrid3Source.cartesian.grid3.layout.Layout3.neighbor]),
      (`Navier.Grid3.MomentumTransportRegressions.all_axis_face_indices, [
        `NavierGrid3Source.cartesian.grid3.layout.Layout3.face_index]),
      (`Navier.Grid3.MomentumTransportRegressions.compression_energy_work_negative, [
        `Navier.Grid3.MomentumTransportRegressions.profile_component_work,
        `Navier.Grid3.MomentumTransport.flux_pairing,
        `Navier.Grid3.Coordinates.cell_sum,
        `Navier.Grid3.Coordinates.neighbor_flatten]),
      (`Navier.Grid3.MomentumTransportRegressions.compression_divergence_work, [
        `Navier.Grid3.MomentumTransport.component_energy_work,
        `Navier.Grid3.MomentumTransportRegressions.compression_jump_loss]),
      (`Navier.Grid3.MomentumTransportRegressions.shear_divergence_zero, [
        `Navier.Grid3.MomentumTransport.divergence_apply,
        `Navier.Grid3.Coordinates.neighbor_flatten])]
    for (root, required) in contacts do
      unless owned.contains root && !required.isEmpty do throwError "invalid causal root {root}"
      let reached ← match reachableCached graph [root] with
        | .ok names => pure names
        | .error error => throwError error
      for dependency in required do
        unless reached.contains dependency do throwError "causal root {root} misses {dependency}"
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
      let rootAxioms ← collectAxioms n
      for axiomName in rootAxioms do
        unless allowed.contains axiomName do throwError "nonstandard axiom {axiomName} in {n}"
      let principal ← liftTermElabM <| withOptions (fun options =>
        (options.setBool `pp.fullNames true).setBool `pp.universes true) (Meta.ppExpr info.type)
      let some index := env.getModuleIdxFor? n | throwError "missing owned module {n}"
      inventory := inventory.push (Json.mkObj [
        ("name", toJson n.toString), ("module", toJson env.header.moduleNames[index.toNat]!.toString),
        ("principal_type", toJson principal.pretty), ("axioms", toJson (rootAxioms.toList.map Name.toString)),
        ("is_unsafe", toJson info.isUnsafe), ("is_partial", toJson info.isPartial),
        ("value_available", toJson value.isSome),
        ("direct_type_value_constants", toJson ((typeValue info).toList.map Name.toString))])
    unless env.mainModule.toString == "Navier.Grid3.MomentumTransportAudit" do
      throwError "unexpected auditor implementation module"
    let auditor := env.constants.toList.filter (fun (n, _) => !env.isImportedConst n)
    for (n, _) in auditor do
      if all.contains n then throwError "logical root reaches elaboration-time auditor {n}"
    let report := Json.mkObj [
      ("status", toJson "exact-grid3-momentum-transport-type-value-audit"),
      ("owned_modules", toJson modules), ("owned_count", toJson owned.length),
      ("owned_declarations", Json.arr inventory), ("type_value_dependency_count", toJson all.size),
      ("type_value_dependencies", toJson (all.toList.map Name.toString)),
      ("axiom_frontier", toJson axioms), ("opaque_dependencies", Json.arr opaqueRows),
      ("causal_roots", toJson (contacts.map fun (root, required) => Json.mkObj [
        ("root", toJson root.toString), ("required_contacts", toJson (required.map Name.toString))])),
      ("auditor_outside_logical_roots", toJson (auditor.map (fun (n, _) => n.toString))),
      ("actual_local_import_modules", toJson (env.header.moduleNames.toList.filter (fun n =>
        n.toString.startsWith "Navier." || n.toString.startsWith "Minerva." ||
        n.toString.startsWith "MinervaOrder.") |>.map Name.toString |>.mergeSort (· ≤ ·)))]
    if let some destination ← liftIO (IO.getEnv "NAVIER_MOMENTUM_TRANSPORT_REPORT") then
      let file := System.FilePath.mk destination
      unless file.isAbsolute do throwError "dependency report must be absolute"
      if ← liftIO file.pathExists then throwError "dependency report already exists"
      liftIO (IO.FS.writeFile file report.compress)
    logInfo m!"Momentum transport audit: {owned.length} owned declarations, {all.size} type/value dependencies, {contacts.length} causal roots"

#audit_momentum_transport

end Navier.Grid3.MomentumTransportAudit

section ContractTypes

set_option pp.unicode.fun true
set_option format.width 120
set_option pp.universes true
set_option pp.fullNames true

/-- info: Navier.Grid3.MomentumTransport.dual_divergence : ∀ (grid : NavierGrid3Source.cartesian.grid3.layout.Layout3)
  (admitted : Navier.Grid3.AdmittedIntegerLayout grid)
  (inverseSpacing : NavierGrid3Source.cartesian.grid3.Axis3 → NNReal) (u : Navier.Grid3.FaceTable.Faces grid → ℝ)
  (component : Fin 3) (cell : Navier.Grid3.FaceTable.Cells grid),
  Eq.{1} (Navier.Grid3.MomentumTransport.dualDivergence grid admitted inverseSpacing u component cell)
    (HDiv.hDiv.{0, 0, 0}
      (HAdd.hAdd.{0, 0, 0} (Navier.Grid3.MomentumTransport.divergence grid admitted inverseSpacing u cell)
        (Navier.Grid3.MomentumTransport.divergence grid admitted inverseSpacing u
          (Navier.Grid3.MomentumTransport.shift grid admitted component Bool.true cell)))
      2) -/
#guard_msgs in
#check @Navier.Grid3.MomentumTransport.dual_divergence

/-- info: Navier.Grid3.MomentumTransport.momentum_cancellation : ∀ (grid : NavierGrid3Source.cartesian.grid3.layout.Layout3)
  (admitted : Navier.Grid3.AdmittedIntegerLayout grid)
  (inverseSpacing : NavierGrid3Source.cartesian.grid3.Axis3 → NNReal) (u : Navier.Grid3.FaceTable.Faces grid → ℝ)
  (component : Fin 3),
  Eq.{1} (∑ cell, Navier.Grid3.MomentumTransport.convection grid admitted inverseSpacing u component cell) 0 -/
#guard_msgs in
#check @Navier.Grid3.MomentumTransport.momentum_cancellation

/-- info: Navier.Grid3.MomentumTransport.component_energy_work : ∀ (grid : NavierGrid3Source.cartesian.grid3.layout.Layout3)
  (admitted : Navier.Grid3.AdmittedIntegerLayout grid)
  (inverseSpacing : NavierGrid3Source.cartesian.grid3.Axis3 → NNReal) (u : Navier.Grid3.FaceTable.Faces grid → ℝ)
  (component : Fin 3),
  Eq.{1}
    (HMul.hMul.{0, 0, 0} 2
      (∑ cell,
        HMul.hMul.{0, 0, 0} (Navier.Grid3.MomentumTransport.faceValue grid admitted u component cell)
          (Navier.Grid3.MomentumTransport.convection grid admitted inverseSpacing u component cell)))
    (HAdd.hAdd.{0, 0, 0} (Navier.Grid3.MomentumTransport.jumpLoss grid admitted inverseSpacing u component)
      (Navier.Grid3.MomentumTransport.divergenceWork grid admitted inverseSpacing u component)) -/
#guard_msgs in
#check @Navier.Grid3.MomentumTransport.component_energy_work

/-- info: Navier.Grid3.MomentumTransport.predictor_energy : ∀ (grid : NavierGrid3Source.cartesian.grid3.layout.Layout3)
  (admitted : Navier.Grid3.AdmittedIntegerLayout grid)
  (inverseSpacing : NavierGrid3Source.cartesian.grid3.Axis3 → NNReal) (volume dt : ℝ)
  (u : Navier.Grid3.FaceTable.Faces grid → ℝ),
  Eq.{1}
    (Navier.Grid3.MomentumTransport.energy grid volume
      (Navier.Grid3.MomentumTransport.predictor grid admitted inverseSpacing dt u))
    (HAdd.hAdd.{0, 0, 0}
      (HSub.hSub.{0, 0, 0} (Navier.Grid3.MomentumTransport.energy grid volume u)
        (HMul.hMul.{0, 0, 0} (HDiv.hDiv.{0, 0, 0} (HMul.hMul.{0, 0, 0} dt volume) 2)
          (∑ component,
            HAdd.hAdd.{0, 0, 0} (Navier.Grid3.MomentumTransport.jumpLoss grid admitted inverseSpacing u component)
              (Navier.Grid3.MomentumTransport.divergenceWork grid admitted inverseSpacing u component))))
      (HMul.hMul.{0, 0, 0} (HDiv.hDiv.{0, 0, 0} (HMul.hMul.{0, 0, 0} (HPow.hPow.{0, 0, 0} dt 2) volume) 2)
        (∑ face, HPow.hPow.{0, 0, 0} (Navier.Grid3.MomentumTransport.transport grid admitted inverseSpacing u face) 2))) -/
#guard_msgs in
#check @Navier.Grid3.MomentumTransport.predictor_energy

end ContractTypes

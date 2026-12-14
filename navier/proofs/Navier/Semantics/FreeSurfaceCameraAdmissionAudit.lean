import Lean
import Navier.Semantics.FreeSurfaceCameraAdmissionBridge

/-! Complete type, value and opaque-body audit of the actual finite affine camera admission bridge. -/

namespace Navier.Semantics.FreeSurfaceCameraAdmissionAudit

open Lean Elab Command

set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 32768

private def typeValue (info : ConstantInfo) : NameSet :=
  info.type.getUsedConstantsAsSet ++ match info.value? (allowOpaque := true) with
    | some value => value.getUsedConstantsAsSet
    | none => {}

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private partial def reachable (env : Environment) (pending : List Name)
    (seen : NameSet := {}) : Except String NameSet :=
  match pending with
  | [] => .ok seen
  | constantName :: rest =>
    if seen.contains constantName then reachable env rest seen
    else match env.find? constantName with
      | none => .error s!"missing dependency {constantName}"
      | some info => reachable env ((typeValue info).toList ++ rest) (seen.insert constantName)

private partial def reachableCached (graph : Std.HashMap Name (List Name)) (pending : List Name)
    (seen : NameSet := {}) : Except String NameSet :=
  match pending with
  | [] => .ok seen
  | constantName :: rest =>
    if seen.contains constantName then reachableCached graph rest seen
    else match graph[constantName]? with
      | none => .error s!"missing cached dependency {constantName}"
      | some direct => reachableCached graph (direct ++ rest) (seen.insert constantName)

syntax "#audit_free_surface_camera" : command

elab_rules : command
  | `(#audit_free_surface_camera) => do
    let env ← getEnv
    let modules : List String := [
      "Navier.FreeSurfaceCameraSource.Types",
      "Navier.FreeSurfaceCameraSource.Funs",
      "Navier.FreeSurface.CameraModel",
      "Navier.FreeSurface.CameraSource",
      "Navier.FreeSurface.CameraGeometry",
      "Navier.FreeSurface.CameraAdmission",
      "Navier.FreeSurface.CameraAccessors",
      "Navier.Semantics.FreeSurfaceAffineCameraMeasure",
      "Navier.Semantics.FreeSurfaceAffineCameraFinite",
      "Navier.Semantics.FreeSurfaceAffineCameraGeometry",
      "Navier.Semantics.FreeSurfaceCameraAdmissionBridge"]
    let sourceRoots : List Name := [
      `NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError,
      `NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32,
      `NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch,
      `NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera,
      `NavierFreeSurfaceCameraSource.free_surface.camera.MAX_AFFINE_BRANCHES,
      `NavierFreeSurfaceCameraSource.free_surface.camera.Q32_ONE,
      `NavierFreeSurfaceCameraSource.free_surface.camera.DENSITY_NUMERATOR,
      `NavierFreeSurfaceCameraSource.free_surface.camera.coefficient_valid,
      `NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.new,
      `NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.lower_q32,
      `NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.upper_q32,
      `NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.new,
      `NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.impl.first_q32,
      `NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.impl.last_q32,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.new,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.impl.coefficients,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.impl.time_q32,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.impl.original_weight,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.impl.retained_weight,
      `NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.raw_q32,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.branch_count,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.branch,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.window,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.original_mass,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.retained_mass,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.omitted_mass,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.density_cap,
      `NavierFreeSurfaceCameraSource.free_surface.camera.ZERO_INTERVAL,
      `NavierFreeSurfaceCameraSource.free_surface.camera.ZERO_BRANCH,
      `NavierFreeSurfaceCameraSource.free_surface.camera.validate_branch,
      `NavierFreeSurfaceCameraSource.free_surface.camera.min_i128,
      `NavierFreeSurfaceCameraSource.free_surface.camera.max_i128,
      `NavierFreeSurfaceCameraSource.free_surface.camera.product_bounds,
      `NavierFreeSurfaceCameraSource.free_surface.camera.row_inside,
      `NavierFreeSurfaceCameraSource.free_surface.camera.geometry_density,
      `NavierFreeSurfaceCameraSource.free_surface.camera.branch_density,
      `NavierFreeSurfaceCameraSource.free_surface.camera.admit_loop.body,
      `NavierFreeSurfaceCameraSource.free_surface.camera.admit_loop,
      `NavierFreeSurfaceCameraSource.free_surface.camera.admit]
    let generatedTypeRoots : List Name := [
      `NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError,
      `NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32,
      `NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch,
      `NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera]
    let sourceContacts : List Name := [
      `NavierFreeSurfaceCameraSource.free_surface.camera.MAX_AFFINE_BRANCHES,
      `NavierFreeSurfaceCameraSource.free_surface.camera.Q32_ONE,
      `NavierFreeSurfaceCameraSource.free_surface.camera.DENSITY_NUMERATOR,
      `NavierFreeSurfaceCameraSource.free_surface.camera.ZERO_INTERVAL,
      `NavierFreeSurfaceCameraSource.free_surface.camera.ZERO_BRANCH,
      `NavierFreeSurfaceCameraSource.free_surface.camera.coefficient_valid,
      `NavierFreeSurfaceCameraSource.free_surface.camera.validate_branch,
      `NavierFreeSurfaceCameraSource.free_surface.camera.min_i128,
      `NavierFreeSurfaceCameraSource.free_surface.camera.max_i128,
      `NavierFreeSurfaceCameraSource.free_surface.camera.product_bounds,
      `NavierFreeSurfaceCameraSource.free_surface.camera.row_inside,
      `NavierFreeSurfaceCameraSource.free_surface.camera.geometry_density,
      `NavierFreeSurfaceCameraSource.free_surface.camera.branch_density,
      `NavierFreeSurfaceCameraSource.free_surface.camera.admit_loop.body,
      `NavierFreeSurfaceCameraSource.free_surface.camera.admit_loop,
      `NavierFreeSurfaceCameraSource.free_surface.camera.admit,
      `NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError,
      `NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32,
      `NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch,
      `NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera]
    let publicContacts : List Name := [
      `NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.lower_q32,
      `NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.upper_q32,
      `NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.impl.first_q32,
      `NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.impl.last_q32,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.impl.coefficients,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.impl.time_q32,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.impl.original_weight,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.impl.retained_weight,
      `NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.raw_q32,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.branch_count,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.branch,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.window,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.original_mass,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.retained_mass,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.omitted_mass,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.density_cap]
    let analyticContacts : List Name := [
      `Navier.FreeSurface.CameraModel.ceilDensity_covers,
      `Navier.Semantics.FreeSurfaceAffineCameraGeometry.product_enclosure,
      `Navier.Semantics.FreeSurfaceAffineCameraGeometry.determinant_enclosure,
      `Navier.Semantics.FreeSurfaceAffineCameraGeometry.inverse_bound,
      `Navier.Semantics.FreeSurfaceAffineCameraGeometry.row_enclosure,
      `Navier.Semantics.FreeSurfaceAffineCameraGeometry.geometry_sound,
      `Navier.Semantics.FreeSurfaceAffineCameraMeasure.hitMeasure_le,
      `Navier.Semantics.FreeSurfaceAffineCameraFinite.joint_le,
      `Navier.Semantics.FreeSurfaceAffineCameraFinite.camera,
      `Navier.Semantics.FreeSurfaceAffineCameraFinite.coverage,
      `Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.ofCamera]
    let composed : List (Name × List Name) := [
      (`Navier.FreeSurface.CameraSource.admit_total, sourceContacts),
      (`Navier.FreeSurface.CameraSource.admit_success, sourceContacts ++ [
        `Navier.FreeSurface.CameraSource.admit_total]),
      (`Navier.FreeSurface.CameraSource.admit_public_success, sourceContacts ++ publicContacts ++ [
        `Navier.FreeSurface.CameraSource.admit_success]),
      (`Navier.Semantics.FreeSurfaceCameraAdmissionBridge.admit_realization,
        sourceContacts ++ publicContacts ++ analyticContacts ++ [
          `Navier.FreeSurface.CameraSource.admit_public_success])]
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    let owned := (env.constants.toList.filterMap fun (constantName, _) => do
      let index ← env.getModuleIdxFor? constantName
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some constantName else none).mergeSort
        (fun a b => a.toString ≤ b.toString)
    unless !owned.isEmpty do throwError "empty camera audit"
    for moduleName in modules do
      unless owned.any (fun constantName => match env.getModuleIdxFor? constantName with
        | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "owned module absent {moduleName}"
    for root in sourceRoots do
      unless owned.contains root do throwError "source root outside owned inventory {root}"
    let compilerCompanions : List (Name × Name) := []
    let companionNames := compilerCompanions.map Prod.fst
    let logicalRoots := owned.filter (fun constantName => !companionNames.contains constantName)
    let guards := logicalRoots.filter (fun constantName => !constantName.isInternal)
    let allOwned ← match reachable env owned with
      | .ok names => pure names
      | .error error => throwError error
    let logicalAll ← match reachable env logicalRoots with
      | .ok names => pure names
      | .error error => throwError error
    for constantName in logicalAll.toList do
      let some info := env.find? constantName | throwError "missing logical dependency {constantName}"
      unless !info.isUnsafe && !info.isPartial do
        throwError "unsafe or partial logical dependency {constantName}"
    let mut companions : Array Json := #[]
    for (companion, original) in compilerCompanions do
      unless owned.contains companion && owned.contains original do
        throwError "missing exact compiler companion or original {companion}"
      unless !logicalAll.contains companion do
        throwError "compiler companion in logical type/value closure {companion}"
      let some companionInfo := env.find? companion | throwError "missing compiler companion {companion}"
      let some originalInfo := env.find? original | throwError "missing compiler original {original}"
      unless companionInfo.isPartial && !companionInfo.isUnsafe &&
          !originalInfo.isPartial && !originalInfo.isUnsafe do
        throwError "unexpected compiler companion safety {companion}"
      unless companionInfo.type == originalInfo.type &&
          companionInfo.levelParams == originalInfo.levelParams &&
          env.getModuleIdxFor? companion == env.getModuleIdxFor? original do
        throwError "compiler companion signature or owner mismatch {companion}"
      let some value := companionInfo.value? (allowOpaque := true) |
        throwError "compiler companion body unavailable {companion}"
      companions := companions.push (Json.mkObj [
        ("name", toJson companion.toString), ("original", toJson original.toString),
        ("kind", toJson (kind companionInfo)), ("is_unsafe", toJson companionInfo.isUnsafe),
        ("is_partial", toJson companionInfo.isPartial), ("absent_from_logical_closures", toJson true),
        ("type_expression", toJson (reprStr companionInfo.type)),
        ("value_expression", toJson (reprStr value)),
        ("type_fingerprint", toJson (toString companionInfo.type.hash)),
        ("value_fingerprint", toJson (toString value.hash))])
    let mut graph : Std.HashMap Name (List Name) := {}
    for constantName in allOwned.toList do
      let some info := env.find? constantName | throwError "missing graph dependency {constantName}"
      graph := graph.insert constantName (typeValue info).toList
    for (root, contacts) in composed do
      unless !contacts.isEmpty do throwError "empty camera source-contact requirement {root}"
      let all ← match reachableCached graph [root] with
        | .ok names => pure names
        | .error error => throwError error
      for contact in contacts do
        unless all.contains contact do throwError "public theorem {root} misses contact {contact}"
    let mut inventory : Array Json := #[]
    for constantName in owned do
      let some info := env.find? constantName | throwError "missing owned declaration {constantName}"
      unless companionNames.contains constantName || (!info.isUnsafe && !info.isPartial) do
        throwError "unsafe or partial owned declaration {constantName}"
      let value := info.value? (allowOpaque := true)
      match info with
      | .axiomInfo _ => throwError "owned axiom {constantName}"
      | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
        unless value.isSome do throwError "owned body unavailable {constantName}"
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throwError "unexpected owned kernel kind {constantName}"
      let some index := env.getModuleIdxFor? constantName | throwError "missing owner {constantName}"
      inventory := inventory.push (Json.mkObj [
        ("name", toJson constantName.toString), ("module", toJson env.header.moduleNames[index.toNat]!.toString),
        ("kind", toJson (kind info)), ("is_unsafe", toJson info.isUnsafe),
        ("is_partial", toJson info.isPartial), ("value_available", toJson value.isSome),
        ("is_logical_root", toJson (logicalRoots.contains constantName))])
    let mut opaques : Array Json := #[]
    for constantName in allOwned.toList do
      let some info := env.find? constantName | throwError "missing dependency {constantName}"
      match info with
      | .axiomInfo _ => unless allowed.contains constantName do throwError "nonstandard axiom {constantName}"
      | .opaqueInfo _ =>
        unless (info.value? (allowOpaque := true)).isSome do throwError "opaque body unavailable {constantName}"
        opaques := opaques.push (Json.mkObj [
          ("name", toJson constantName.toString), ("value_available", toJson true),
          ("direct_constants", toJson ((typeValue info).toList.map Name.toString))])
      | _ => pure ()
    let mut rows : Array Json := #[]
    for root in owned do
      let some info := env.find? root | throwError "missing dependency root {root}"
      let isDefinition := match info with | .defnInfo _ => true | _ => false
      if sourceRoots.contains root then
        if generatedTypeRoots.contains root then
          match info with
          | .inductInfo _ => pure ()
          | _ => throwError "not an emitted inductive {root}"
        else unless isDefinition do throwError "not an emitted definition {root}"
      let all ← match reachableCached graph [root] with
        | .ok names => pure names
        | .error error => throwError error
      let axioms ← collectAxioms root
      for constantName in axioms do unless allowed.contains constantName do throwError "nonstandard axiom {constantName} in {root}"
      rows := rows.push (Json.mkObj [
        ("root", toJson root.toString), ("is_definition", toJson isDefinition),
        ("direct_constants", toJson ((typeValue info).toList.map Name.toString)),
        ("reachable_constant_count", toJson all.size), ("axioms", toJson (axioms.toList.map Name.toString))])
    let report := Json.mkObj [
      ("status", toJson "strict-free-surface-camera-type-and-value-dependencies"),
      ("checks_type_and_value_dependencies", toJson true),
      ("guard_roots", toJson (guards.map Name.toString)), ("owned_modules", toJson modules),
      ("source_roots", toJson (sourceRoots.map Name.toString)),
      ("logical_roots", toJson (logicalRoots.map Name.toString)),
      ("compiler_companions", Json.arr companions),
      ("logical_union_transitive_type_and_value_constants", toJson (logicalAll.toList.map Name.toString)),
      ("generated_type_roots", toJson (generatedTypeRoots.map Name.toString)),
      ("owned_declarations", Json.arr inventory), ("opaque_dependencies", Json.arr opaques),
      ("roots", Json.arr rows),
      ("union_transitive_type_and_value_constants", toJson (allOwned.toList.map Name.toString)),
      ("actual_import_modules", toJson (env.header.moduleNames.toList.map Name.toString |>.mergeSort (· ≤ ·))),
      ("composed_root_reachability", toJson (composed.map fun (root, required) => Json.mkObj [
        ("root", toJson root.toString), ("required_contacts", toJson (required.map Name.toString))]))]
    if let some destination ← liftIO (IO.getEnv "NAVIER_FREE_SURFACE_CAMERA_DEPENDENCY_REPORT") then
      let file := System.FilePath.mk destination
      unless file.isAbsolute do throwError "dependency report must be absolute"
      if ← liftIO file.pathExists then throwError "dependency report already exists"
      liftIO (IO.FS.writeFile file report.compress)

#audit_free_surface_camera

end Navier.Semantics.FreeSurfaceCameraAdmissionAudit

/-- info: 'Aeneas.Std.Array.make.congr_simp' does not depend on any axioms -/
#guard_msgs in
#print axioms Aeneas.Std.Array.make.congr_simp

/-- info: 'Aeneas.Std.I128.ofInt.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aeneas.Std.I128.ofInt.congr_simp

/-- info: 'Aeneas.Std.I64.ofInt.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aeneas.Std.I64.ofInt.congr_simp

/-- info: 'Navier.FreeSurface.CameraModel.Box' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.Box

/-- info: 'Navier.FreeSurface.CameraModel.Box.Valid' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.Box.Valid

/-- info: 'Navier.FreeSurface.CameraModel.Box.Valid.lower_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.Box.Valid.lower_bounds

/-- info: 'Navier.FreeSurface.CameraModel.Box.Valid.upper_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.Box.Valid.upper_bounds

/-- info: 'Navier.FreeSurface.CameraModel.Box.casesOn' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.Box.casesOn

/-- info: 'Navier.FreeSurface.CameraModel.Box.ctorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.Box.ctorIdx

/-- info: 'Navier.FreeSurface.CameraModel.Box.lower' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.Box.lower

/-- info: 'Navier.FreeSurface.CameraModel.Box.mk' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.Box.mk

/-- info: 'Navier.FreeSurface.CameraModel.Box.mk.inj' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.Box.mk.inj

/-- info: 'Navier.FreeSurface.CameraModel.Box.mk.injEq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.Box.mk.injEq

/-- info: 'Navier.FreeSurface.CameraModel.Box.mk.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.Box.mk.noConfusion

/-- info: 'Navier.FreeSurface.CameraModel.Box.mk.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.Box.mk.sizeOf_spec

/-- info: 'Navier.FreeSurface.CameraModel.Box.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.Box.noConfusion

/-- info: 'Navier.FreeSurface.CameraModel.Box.noConfusionType' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.Box.noConfusionType

/-- info: 'Navier.FreeSurface.CameraModel.Box.rec' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.Box.rec

/-- info: 'Navier.FreeSurface.CameraModel.Box.recOn' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.Box.recOn

/-- info: 'Navier.FreeSurface.CameraModel.Box.upper' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.Box.upper

/-- info: 'Navier.FreeSurface.CameraModel.Coefficients' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.Coefficients

/-- info: 'Navier.FreeSurface.CameraModel.Geometry' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.Geometry

/-- info: 'Navier.FreeSurface.CameraModel.RowInside' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.RowInside

/-- info: 'Navier.FreeSurface.CameraModel.RowInside.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.RowInside.eq_1

/-- info: 'Navier.FreeSurface.CameraModel.Valid' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.Valid

/-- info: 'Navier.FreeSurface.CameraModel.ceilDensity' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.ceilDensity

/-- info: 'Navier.FreeSurface.CameraModel.ceilDensity.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.ceilDensity.eq_1

/-- info: 'Navier.FreeSurface.CameraModel.ceilDensity_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.ceilDensity_bound

/-- info: 'Navier.FreeSurface.CameraModel.ceilDensity_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.ceilDensity_covers

/-- info: 'Navier.FreeSurface.CameraModel.density' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.density

/-- info: 'Navier.FreeSurface.CameraModel.density.eq_1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.density.eq_1

/-- info: 'Navier.FreeSurface.CameraModel.densityNumerator' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.densityNumerator

/-- info: 'Navier.FreeSurface.CameraModel.densityNumerator.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.densityNumerator.eq_1

/-- info: 'Navier.FreeSurface.CameraModel.densityNumerator_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.densityNumerator_eq

/-- info: 'Navier.FreeSurface.CameraModel.determinantFloor' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.determinantFloor

/-- info: 'Navier.FreeSurface.CameraModel.determinantFloor.eq_1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.determinantFloor.eq_1

/-- info: 'Navier.FreeSurface.CameraModel.determinantFloor_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.determinantFloor_bound

/-- info: 'Navier.FreeSurface.CameraModel.determinantFloor_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.determinantFloor_pos

/-- info: 'Navier.FreeSurface.CameraModel.determinantLower' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.determinantLower

/-- info: 'Navier.FreeSurface.CameraModel.determinantLower.eq_1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.determinantLower.eq_1

/-- info: 'Navier.FreeSurface.CameraModel.determinantUpper' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.determinantUpper

/-- info: 'Navier.FreeSurface.CameraModel.determinantUpper.eq_1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.determinantUpper.eq_1

/-- info: 'Navier.FreeSurface.CameraModel.determinant_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.determinant_bounds

/-- info: 'Navier.FreeSurface.CameraModel.instDecidableRowInside' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.instDecidableRowInside

/-- info: 'Navier.FreeSurface.CameraModel.instDecidableValid' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.instDecidableValid

/-- info: 'Navier.FreeSurface.CameraModel.maxBranches' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.maxBranches

/-- info: 'Navier.FreeSurface.CameraModel.productLower' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.productLower

/-- info: 'Navier.FreeSurface.CameraModel.productLower.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.productLower.eq_1

/-- info: 'Navier.FreeSurface.CameraModel.productUpper' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.productUpper

/-- info: 'Navier.FreeSurface.CameraModel.productUpper.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.productUpper.eq_1

/-- info: 'Navier.FreeSurface.CameraModel.product_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.product_bound

/-- info: 'Navier.FreeSurface.CameraModel.product_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.product_bounds

/-- info: 'Navier.FreeSurface.CameraModel.rowLower' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.rowLower

/-- info: 'Navier.FreeSurface.CameraModel.rowLower.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.rowLower.eq_1

/-- info: 'Navier.FreeSurface.CameraModel.rowUpper' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.rowUpper

/-- info: 'Navier.FreeSurface.CameraModel.rowUpper.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.rowUpper.eq_1

/-- info: 'Navier.FreeSurface.CameraModel.scale' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.scale

/-- info: 'Navier.FreeSurface.CameraModel.scale.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.scale.eq_1

/-- info: 'Navier.FreeSurface.CameraModel.scale_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraModel.scale_pos

/-- info: 'Navier.FreeSurface.CameraSource.Branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.Branch

/-- info: 'Navier.FreeSurface.CameraSource.BranchDensityMeaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.BranchDensityMeaning

/-- info: 'Navier.FreeSurface.CameraSource.BranchDensityMeaning.match_1' does not depend on any axioms -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms Navier.FreeSurface.CameraSource.BranchDensityMeaning.match_1

/-- info: 'Navier.FreeSurface.CameraSource.BranchValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.BranchValid

/-- info: 'Navier.FreeSurface.CameraSource.BranchValid.boxes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.BranchValid.boxes

/-- info: 'Navier.FreeSurface.CameraSource.BranchValid.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.BranchValid.casesOn

/-- info: 'Navier.FreeSurface.CameraSource.BranchValid.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.BranchValid.mk

/-- info: 'Navier.FreeSurface.CameraSource.BranchValid.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.BranchValid.rec

/-- info: 'Navier.FreeSurface.CameraSource.BranchValid.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.BranchValid.recOn

/-- info: 'Navier.FreeSurface.CameraSource.BranchValid.retention' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.BranchValid.retention

/-- info: 'Navier.FreeSurface.CameraSource.BranchValid.time_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.BranchValid.time_lower

/-- info: 'Navier.FreeSurface.CameraSource.BranchValid.time_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.BranchValid.time_upper

/-- info: 'Navier.FreeSurface.CameraSource.CertifiedBranch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.CertifiedBranch

/-- info: 'Navier.FreeSurface.CameraSource.CertifiedBranch.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.CertifiedBranch.casesOn

/-- info: 'Navier.FreeSurface.CameraSource.CertifiedBranch.geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.CertifiedBranch.geometry

/-- info: 'Navier.FreeSurface.CameraSource.CertifiedBranch.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.CertifiedBranch.mk

/-- info: 'Navier.FreeSurface.CameraSource.CertifiedBranch.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.CertifiedBranch.rec

/-- info: 'Navier.FreeSurface.CameraSource.CertifiedBranch.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.CertifiedBranch.recOn

/-- info: 'Navier.FreeSurface.CameraSource.CertifiedBranch.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.CertifiedBranch.valid

/-- info: 'Navier.FreeSurface.CameraSource.Error' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.Error

/-- info: 'Navier.FreeSurface.CameraSource.GeometryMeaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.GeometryMeaning

/-- info: 'Navier.FreeSurface.CameraSource.Interval' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.Interval

/-- info: 'Navier.FreeSurface.CameraSource.LoopReply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.LoopReply

/-- info: 'Navier.FreeSurface.CameraSource.LoopState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.LoopState

/-- info: 'Navier.FreeSurface.CameraSource.Meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.Meaning

/-- info: 'Navier.FreeSurface.CameraSource.Meaning.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.Meaning.casesOn

/-- info: 'Navier.FreeSurface.CameraSource.Meaning.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.Meaning.certified

/-- info: 'Navier.FreeSurface.CameraSource.Meaning.density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.Meaning.density

/-- info: 'Navier.FreeSurface.CameraSource.Meaning.length_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.Meaning.length_bound

/-- info: 'Navier.FreeSurface.CameraSource.Meaning.length_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.Meaning.length_eq

/-- info: 'Navier.FreeSurface.CameraSource.Meaning.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.Meaning.mk

/-- info: 'Navier.FreeSurface.CameraSource.Meaning.omitted_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.Meaning.omitted_mass

/-- info: 'Navier.FreeSurface.CameraSource.Meaning.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.Meaning.ordered

/-- info: 'Navier.FreeSurface.CameraSource.Meaning.original_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.Meaning.original_mass

/-- info: 'Navier.FreeSurface.CameraSource.Meaning.positive_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.Meaning.positive_mass

/-- info: 'Navier.FreeSurface.CameraSource.Meaning.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.Meaning.rec

/-- info: 'Navier.FreeSurface.CameraSource.Meaning.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.Meaning.recOn

/-- info: 'Navier.FreeSurface.CameraSource.Meaning.retained_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.Meaning.retained_mass

/-- info: 'Navier.FreeSurface.CameraSource.Meaning.stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.Meaning.stored

/-- info: 'Navier.FreeSurface.CameraSource.Meaning.window_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.Meaning.window_eq

/-- info: 'Navier.FreeSurface.CameraSource.PrefixMeaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.PrefixMeaning

/-- info: 'Navier.FreeSurface.CameraSource.PrefixMeaning.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.PrefixMeaning.casesOn

/-- info: 'Navier.FreeSurface.CameraSource.PrefixMeaning.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.PrefixMeaning.certified

/-- info: 'Navier.FreeSurface.CameraSource.PrefixMeaning.density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.PrefixMeaning.density

/-- info: 'Navier.FreeSurface.CameraSource.PrefixMeaning.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.PrefixMeaning.mk

/-- info: 'Navier.FreeSurface.CameraSource.PrefixMeaning.original_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.PrefixMeaning.original_mass

/-- info: 'Navier.FreeSurface.CameraSource.PrefixMeaning.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.PrefixMeaning.rec

/-- info: 'Navier.FreeSurface.CameraSource.PrefixMeaning.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.PrefixMeaning.recOn

/-- info: 'Navier.FreeSurface.CameraSource.PrefixMeaning.retained_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.PrefixMeaning.retained_mass

/-- info: 'Navier.FreeSurface.CameraSource.PrefixMeaning.stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.PrefixMeaning.stored

/-- info: 'Navier.FreeSurface.CameraSource.PublicView' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.PublicView

/-- info: 'Navier.FreeSurface.CameraSource.PublicView.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.PublicView.branch

/-- info: 'Navier.FreeSurface.CameraSource.PublicView.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.PublicView.casesOn

/-- info: 'Navier.FreeSurface.CameraSource.PublicView.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.PublicView.count

/-- info: 'Navier.FreeSurface.CameraSource.PublicView.density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.PublicView.density

/-- info: 'Navier.FreeSurface.CameraSource.PublicView.endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.PublicView.endpoints

/-- info: 'Navier.FreeSurface.CameraSource.PublicView.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.PublicView.first

/-- info: 'Navier.FreeSurface.CameraSource.PublicView.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.PublicView.last

/-- info: 'Navier.FreeSurface.CameraSource.PublicView.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.PublicView.mk

/-- info: 'Navier.FreeSurface.CameraSource.PublicView.omitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.PublicView.omitted

/-- info: 'Navier.FreeSurface.CameraSource.PublicView.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.PublicView.original

/-- info: 'Navier.FreeSurface.CameraSource.PublicView.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.PublicView.rec

/-- info: 'Navier.FreeSurface.CameraSource.PublicView.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.PublicView.recOn

/-- info: 'Navier.FreeSurface.CameraSource.PublicView.retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.PublicView.retained

/-- info: 'Navier.FreeSurface.CameraSource.PublicView.window_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.PublicView.window_call

/-- info: 'Navier.FreeSurface.CameraSource.Receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.Receipt

/-- info: 'Navier.FreeSurface.CameraSource.Window' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.Window

/-- info: 'Navier.FreeSurface.CameraSource.admit_public_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.admit_public_success

/-- info: 'Navier.FreeSurface.CameraSource.admit_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.admit_success

/-- info: 'Navier.FreeSurface.CameraSource.admit_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.admit_total

/-- info: 'Navier.FreeSurface.CameraSource.admit_total.match_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms Navier.FreeSurface.CameraSource.admit_total.match_1

/-- info: 'Navier.FreeSurface.CameraSource.admit_total.match_1_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.admit_total.match_1_6

/-- info: 'Navier.FreeSurface.CameraSource.arrayElement' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.arrayElement

/-- info: 'Navier.FreeSurface.CameraSource.arrayElement.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.arrayElement.eq_1

/-- info: 'Navier.FreeSurface.CameraSource.arrayWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.arrayWord

/-- info: 'Navier.FreeSurface.CameraSource.arrayWord.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.arrayWord.eq_1

/-- info: 'Navier.FreeSurface.CameraSource.array_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.array_read

/-- info: 'Navier.FreeSurface.CameraSource.array_read_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.array_read_two

/-- info: 'Navier.FreeSurface.CameraSource.box' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.box

/-- info: 'Navier.FreeSurface.CameraSource.box.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.box.eq_1

/-- info: 'Navier.FreeSurface.CameraSource.branchDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.branchDensity

/-- info: 'Navier.FreeSurface.CameraSource.branchDensity.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.branchDensity.eq_1

/-- info: 'Navier.FreeSurface.CameraSource.branch_accessors_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.branch_accessors_total

/-- info: 'Navier.FreeSurface.CameraSource.branch_constructor_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.branch_constructor_total

/-- info: 'Navier.FreeSurface.CameraSource.branch_density_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.branch_density_total

/-- info: 'Navier.FreeSurface.CameraSource.coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.coefficient

/-- info: 'Navier.FreeSurface.CameraSource.coefficient.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.coefficient.eq_1

/-- info: 'Navier.FreeSurface.CameraSource.coefficient_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.coefficient_read

/-- info: 'Navier.FreeSurface.CameraSource.coefficient_valid_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.coefficient_valid_total

/-- info: 'Navier.FreeSurface.CameraSource.coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.coefficients

/-- info: 'Navier.FreeSurface.CameraSource.densityMaximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.densityMaximum

/-- info: 'Navier.FreeSurface.CameraSource.densityMaximum.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.densityMaximum.eq_1

/-- info: 'Navier.FreeSurface.CameraSource.densityMaximum_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.densityMaximum_succ

/-- info: 'Navier.FreeSurface.CameraSource.densityMaximum_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.densityMaximum_zero

/-- info: 'Navier.FreeSurface.CameraSource.densityTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.densityTail

/-- info: 'Navier.FreeSurface.CameraSource.densityTail.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.densityTail.eq_1

/-- info: 'Navier.FreeSurface.CameraSource.density_tail_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.density_tail_total

/-- info: 'Navier.FreeSurface.CameraSource.density_tail_total.match_1' does not depend on any axioms -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms Navier.FreeSurface.CameraSource.density_tail_total.match_1

/-- info: 'Navier.FreeSurface.CameraSource.geometry_density_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.geometry_density_total

/-- info: 'Navier.FreeSurface.CameraSource.inputBranch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.inputBranch

/-- info: 'Navier.FreeSurface.CameraSource.inputBranch.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.inputBranch.eq_1

/-- info: 'Navier.FreeSurface.CameraSource.interval_accessors_total' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.interval_accessors_total

/-- info: 'Navier.FreeSurface.CameraSource.interval_new_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.interval_new_total

/-- info: 'Navier.FreeSurface.CameraSource.limit_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.limit_value

/-- info: 'Navier.FreeSurface.CameraSource.max_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.max_total

/-- info: 'Navier.FreeSurface.CameraSource.min_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.min_total

/-- info: 'Navier.FreeSurface.CameraSource.numerator_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.numerator_value

/-- info: 'Navier.FreeSurface.CameraSource.originalSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.originalSum

/-- info: 'Navier.FreeSurface.CameraSource.originalSum.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.originalSum.eq_1

/-- info: 'Navier.FreeSurface.CameraSource.originalSum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.originalSum_le

/-- info: 'Navier.FreeSurface.CameraSource.originalSum_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.originalSum_succ

/-- info: 'Navier.FreeSurface.CameraSource.originalSum_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.originalSum_zero

/-- info: 'Navier.FreeSurface.CameraSource.product_bounds_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.product_bounds_total

/-- info: 'Navier.FreeSurface.CameraSource.publicBranch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.publicBranch

/-- info: 'Navier.FreeSurface.CameraSource.publicBranch.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.publicBranch.eq_1

/-- info: 'Navier.FreeSurface.CameraSource.publicBranch.match_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms Navier.FreeSurface.CameraSource.publicBranch.match_1

/-- info: 'Navier.FreeSurface.CameraSource.public_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.public_view

/-- info: 'Navier.FreeSurface.CameraSource.receipt_branch_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.receipt_branch_total

/-- info: 'Navier.FreeSurface.CameraSource.retainedSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.retainedSum

/-- info: 'Navier.FreeSurface.CameraSource.retainedSum.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.retainedSum.eq_1

/-- info: 'Navier.FreeSurface.CameraSource.retainedSum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.retainedSum_le

/-- info: 'Navier.FreeSurface.CameraSource.retainedSum_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.retainedSum_succ

/-- info: 'Navier.FreeSurface.CameraSource.retainedSum_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.retainedSum_zero

/-- info: 'Navier.FreeSurface.CameraSource.roundedDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.roundedDensity

/-- info: 'Navier.FreeSurface.CameraSource.roundedDensity.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.roundedDensity.eq_1

/-- info: 'Navier.FreeSurface.CameraSource.rounded_density_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.rounded_density_total

/-- info: 'Navier.FreeSurface.CameraSource.row_inside_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.row_inside_total

/-- info: 'Navier.FreeSurface.CameraSource.scale_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.scale_value

/-- info: 'Navier.FreeSurface.CameraSource.small_add_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.small_add_total

/-- info: 'Navier.FreeSurface.CameraSource.small_sub_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.small_sub_total

/-- info: 'Navier.FreeSurface.CameraSource.validate_branch_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.validate_branch_total

/-- info: 'Navier.FreeSurface.CameraSource.validate_branch_total.match_1' does not depend on any axioms -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms Navier.FreeSurface.CameraSource.validate_branch_total.match_1

/-- info: 'Navier.FreeSurface.CameraSource.widened_product_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.widened_product_total

/-- info: 'Navier.FreeSurface.CameraSource.window_accessors_total' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.window_accessors_total

/-- info: 'Navier.FreeSurface.CameraSource.window_new_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.CameraSource.window_new_total

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.Admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.Admissible

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.Admissible.casesOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.Admissible.casesOn

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.Admissible.determinant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.Admissible.determinant

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.Admissible.image_inside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.Admissible.image_inside

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.Admissible.inverse_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.Admissible.inverse_bound

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.Admissible.mk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.Admissible.mk

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.Admissible.positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.Admissible.positive

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.Admissible.rec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.Admissible.rec

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.Admissible.recOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.Admissible.recOn

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.Admissible.time_inside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.Admissible.time_inside

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.Source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.Source

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.branchSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.branchSource

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.branchSource.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.branchSource.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.branchSource_probability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.branchSource_probability

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.camera' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.camera

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.camera_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.camera_mass

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.camera_original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.camera_original

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.camera_timeMarginal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.camera_timeMarginal

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.coverage

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.coverage_fraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.coverage_fraction

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.hit

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.hit_measurable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.hit_measurable

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.joint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.joint_eq

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.joint_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.joint_le

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.observation_identities' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.observation_identities

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.sourceMeasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.sourceMeasure

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.sourceMeasure.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.sourceMeasure.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.sourceMeasure_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.sourceMeasure_finite

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.sourceMeasure_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.sourceMeasure_mono

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.sourceMeasure_real_univ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.sourceMeasure_real_univ

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.sourceMeasure_univ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.sourceMeasure_univ

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.time

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.timeMarginal_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.timeMarginal_eq

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.time_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.time_inside

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.time_measurable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.time_measurable

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraFinite.zero_weight_branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraFinite.zero_weight_branch

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraGeometry.affine_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraGeometry.affine_one

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraGeometry.affine_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraGeometry.affine_zero

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraGeometry.determinantFloor_le_abs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraGeometry.determinantFloor_le_abs

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraGeometry.determinant_enclosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraGeometry.determinant_enclosure

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraGeometry.determinant_nonzero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraGeometry.determinant_nonzero

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraGeometry.geometry_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraGeometry.geometry_sound

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraGeometry.image_inside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraGeometry.image_inside

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraGeometry.inverse_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraGeometry.inverse_bound

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraGeometry.matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraGeometry.matrix

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraGeometry.matrix_determinant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraGeometry.matrix_determinant

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraGeometry.offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraGeometry.offset

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraGeometry.product_enclosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraGeometry.product_enclosure

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraGeometry.rawDeterminant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraGeometry.rawDeterminant

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraGeometry.rawDeterminant.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraGeometry.rawDeterminant.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraGeometry.row_enclosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraGeometry.row_enclosure

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraGeometry.scale_real_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraGeometry.scale_real_pos

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraGeometry.selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraGeometry.selection

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraGeometry.unit_product_enclosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraGeometry.unit_product_enclosure

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.Matrix2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.Matrix2

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.affine

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.affine_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.affine_continuous

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.affine_map_unitMeasure_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.affine_map_unitMeasure_le

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.affine_map_volume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.affine_map_volume

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.area_normalization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.area_normalization

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.hit

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.hitMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.hitMeasure

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.hitMeasure.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.hitMeasure.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.hitMeasure_ae_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.hitMeasure_ae_patch

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.hitMeasure_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.hitMeasure_le

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.hitMeasure_le_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.hitMeasure_le_inverse

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.hitMeasure_le_of_det_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.hitMeasure_le_of_det_floor

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.hitMeasure_probability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.hitMeasure_probability

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.hit_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.hit_continuous

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.instIsProbabilityMeasureHorizontalUnitMeasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.instIsProbabilityMeasureHorizontalUnitMeasure

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.physicalScale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.physicalScale

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.physicalScale.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.physicalScale.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.physicalScale_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.physicalScale_continuous

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.physicalScale_map_unitMeasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.physicalScale_map_unitMeasure

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.physicalScale_map_volume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.physicalScale_map_volume

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.physicalScale_preimage_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.physicalScale_preimage_patch

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.unitMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.unitMeasure

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.unitMeasure.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.unitMeasure.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.unitMeasure_ae_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.unitMeasure_ae_patch

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.unitPatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.unitPatch

/-- info: 'Navier.Semantics.FreeSurfaceAffineCameraMeasure.unitPatch.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceAffineCameraMeasure.unitPatch.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Coverage.fraction.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCamera.Coverage.fraction.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Choices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Choices

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.beta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.beta

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.branch_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.branch_bound

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.casesOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.casesOn

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.fraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.fraction

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.hit

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.mass

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.mk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.mk

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.observation

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.omitted_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.omitted_mass

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.ordered_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.ordered_window

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.original

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.rec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.rec

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.recOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.recOn

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.retained

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.retained_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.retained_mass

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.time' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.time

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.time_marginal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.RealizationFacts.time_marginal

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Selected

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.admissible_of_meaning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.admissible_of_meaning

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.admit_realization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.admit_realization

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.branch

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.branch.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.branch.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.branch_density_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.branch_density_le

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.cameraOfMeaning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.cameraOfMeaning

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.cameraOfMeaning.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.cameraOfMeaning.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.camera_mass_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.camera_mass_eq

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.coverageOfMeaning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.coverageOfMeaning

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.coverage_fraction_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.coverage_fraction_eq

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.densityBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.densityBound

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.first

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.last

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.matrices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.matrices

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.meaning_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.meaning_realizes

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.observationOfMeaning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.observationOfMeaning

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.offsets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.offsets

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.originalWeights' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.originalWeights

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.originalWeights.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.originalWeights.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.originalWeights_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.originalWeights_sum

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.positive_original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.positive_original

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.retainedWeights' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.retainedWeights

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.retainedWeights.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.retainedWeights.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.retainedWeights_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.retainedWeights_le

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.retainedWeights_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.retainedWeights_sum

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.retained_mass_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.retained_mass_eq

/-- info: 'Navier.Semantics.FreeSurfaceCameraAdmissionBridge.times' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceCameraAdmissionBridge.times

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.branch

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.branch.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.branch.eq_1

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.branch_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.branch_count

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.branches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.branches

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.casesOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.casesOn

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.count

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.ctorIdx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.ctorIdx

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.density_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.density_cap

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.density_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.density_cap

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.omitted_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.omitted_mass

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.original_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.original_mass

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.retained_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.retained_mass

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.window

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.mk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.mk

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.mk.inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.mk.inj

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.mk.injEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.mk.injEq

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.mk.noConfusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.mk.noConfusion

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.mk.sizeOf_spec

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.noConfusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.noConfusion

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.noConfusionType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.noConfusionType

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.omitted_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.omitted_mass

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.original_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.original_mass

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.rec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.rec

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.recOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.recOn

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.retained_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.retained_mass

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.window

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.casesOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.casesOn

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.coefficients' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.coefficients

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.ctorIdx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.ctorIdx

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.impl.coefficients' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.impl.coefficients

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.impl.coefficients.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.impl.coefficients.eq_1

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.impl.original_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.impl.original_weight

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.impl.original_weight.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.impl.original_weight.eq_1

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.impl.retained_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.impl.retained_weight

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.impl.retained_weight.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.impl.retained_weight.eq_1

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.impl.time_q32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.impl.time_q32

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.impl.time_q32.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.impl.time_q32.eq_1

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.mk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.mk

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.mk.inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.mk.inj

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.mk.injEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.mk.injEq

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.mk.noConfusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.mk.noConfusion

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.mk.sizeOf_spec

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.new

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.noConfusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.noConfusion

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.noConfusionType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.noConfusionType

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.original_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.original_weight

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.rec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.rec

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.recOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.recOn

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.retained_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.retained_weight

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.time_q32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch.time_q32

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.ChartUncertified' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.ChartUncertified

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.ChartUncertified.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.ChartUncertified.elim

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.ChartUncertified.inj' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.ChartUncertified.inj

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.ChartUncertified.injEq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.ChartUncertified.injEq

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.ChartUncertified.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.ChartUncertified.noConfusion

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.ChartUncertified.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.ChartUncertified.sizeOf_spec

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.DeterminantUncertified' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.DeterminantUncertified

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.DeterminantUncertified.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.DeterminantUncertified.elim

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.DeterminantUncertified.inj' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.DeterminantUncertified.inj

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.DeterminantUncertified.injEq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.DeterminantUncertified.injEq

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.DeterminantUncertified.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.DeterminantUncertified.noConfusion

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.DeterminantUncertified.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.DeterminantUncertified.sizeOf_spec

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.InvalidCoefficient' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.InvalidCoefficient

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.InvalidCoefficient.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.InvalidCoefficient.elim

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.InvalidCoefficient.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.InvalidCoefficient.sizeOf_spec

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.InvalidTimeWindow' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.InvalidTimeWindow

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.InvalidTimeWindow.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.InvalidTimeWindow.elim

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.InvalidTimeWindow.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.InvalidTimeWindow.sizeOf_spec

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.RetentionExceedsOriginal' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.RetentionExceedsOriginal

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.RetentionExceedsOriginal.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.RetentionExceedsOriginal.elim

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.RetentionExceedsOriginal.inj' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.RetentionExceedsOriginal.inj

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.RetentionExceedsOriginal.injEq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.RetentionExceedsOriginal.injEq

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.RetentionExceedsOriginal.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.RetentionExceedsOriginal.noConfusion

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.RetentionExceedsOriginal.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.RetentionExceedsOriginal.sizeOf_spec

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.TimeOutsideWindow' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.TimeOutsideWindow

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.TimeOutsideWindow.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.TimeOutsideWindow.elim

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.TimeOutsideWindow.inj' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.TimeOutsideWindow.inj

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.TimeOutsideWindow.injEq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.TimeOutsideWindow.injEq

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.TimeOutsideWindow.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.TimeOutsideWindow.noConfusion

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.TimeOutsideWindow.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.TimeOutsideWindow.sizeOf_spec

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.WorkLimit' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.WorkLimit

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.WorkLimit.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.WorkLimit.elim

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.WorkLimit.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.WorkLimit.sizeOf_spec

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.ZeroOriginalMass' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.ZeroOriginalMass

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.ZeroOriginalMass.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.ZeroOriginalMass.elim

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.ZeroOriginalMass.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.ZeroOriginalMass.sizeOf_spec

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.casesOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.casesOn

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.ctorElim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.ctorElim

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.ctorElimType' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.ctorElimType

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.ctorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.ctorIdx

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.noConfusion

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.noConfusionType' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.noConfusionType

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.read_discriminant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.read_discriminant

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.read_discriminant.match_1' does not depend on any axioms -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.read_discriminant.match_1

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.rec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.rec

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.recOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.recOn

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.casesOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.casesOn

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.ctorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.ctorIdx

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.lower' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.lower

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.lower_q32' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.lower_q32

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.mk' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.mk

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.mk.inj' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.mk.inj

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.mk.injEq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.mk.injEq

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.mk.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.mk.noConfusion

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.mk.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.mk.sizeOf_spec

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.new

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.new.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.new.eq_1

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.noConfusion

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.noConfusionType' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.noConfusionType

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.rec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.rec

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.recOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.recOn

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.upper' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.upper

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.upper_q32' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.ClosedQ32.upper_q32

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.DENSITY_NUMERATOR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.DENSITY_NUMERATOR

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.DENSITY_NUMERATOR.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.DENSITY_NUMERATOR.eq_1

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.casesOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.casesOn

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.ctorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.ctorIdx

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.mk' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.mk

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.mk.inj' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.mk.inj

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.mk.injEq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.mk.injEq

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.mk.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.mk.noConfusion

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.mk.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.mk.sizeOf_spec

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.noConfusion

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.noConfusionType' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.noConfusionType

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.raw' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.raw

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.raw_q32' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.raw_q32

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.rec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.rec

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.recOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.DensityCapQ32.recOn

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.MAX_AFFINE_BRANCHES' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.MAX_AFFINE_BRANCHES

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.MAX_AFFINE_BRANCHES.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.MAX_AFFINE_BRANCHES.eq_1

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.Q32_ONE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.Q32_ONE

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.Q32_ONE.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.Q32_ONE.eq_1

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.casesOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.casesOn

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.ctorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.ctorIdx

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.first_q32' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.first_q32

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.impl.first_q32' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.impl.first_q32

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.impl.last_q32' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.impl.last_q32

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.last_q32' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.last_q32

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.mk' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.mk

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.mk.inj' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.mk.inj

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.mk.injEq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.mk.injEq

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.mk.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.mk.noConfusion

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.mk.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.mk.sizeOf_spec

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.new' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.new

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.noConfusion

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.noConfusionType' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.noConfusionType

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.rec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.rec

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.recOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow.recOn

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.ZERO_BRANCH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.ZERO_BRANCH

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.ZERO_BRANCH.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.ZERO_BRANCH.eq_1

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.ZERO_INTERVAL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.ZERO_INTERVAL

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.ZERO_INTERVAL.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.ZERO_INTERVAL.eq_1

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.admit

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.admit.match_1' does not depend on any axioms -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.admit.match_1

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.admit_loop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.admit_loop

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.admit_loop.body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.admit_loop.body

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.admit_loop.body.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.admit_loop.body.eq_1

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.admit_loop.body.match_1' does not depend on any axioms -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.admit_loop.body.match_1

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.admit_loop.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.admit_loop.eq_1

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.admit_loop.match_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.admit_loop.match_1

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.branch_density' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.branch_density

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.branch_density.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.branch_density.eq_1

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.branch_density.match_1' does not depend on any axioms -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.branch_density.match_1

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.coefficient_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.coefficient_valid

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.coefficient_valid.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.coefficient_valid.eq_1

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.geometry_density' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.geometry_density

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.geometry_density.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.geometry_density.eq_1

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.max_i128' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.max_i128

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.max_i128.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.max_i128.eq_1

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.min_i128' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.min_i128

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.min_i128.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.min_i128.eq_1

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.product_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.product_bounds

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.product_bounds.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.product_bounds.eq_1

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.row_inside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.row_inside

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.row_inside.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.row_inside.eq_1

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.validate_branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.validate_branch

/-- info: 'NavierFreeSurfaceCameraSource.free_surface.camera.validate_branch.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfaceCameraSource.free_surface.camera.validate_branch.eq_1

/-- info: 'instDiscriminantCameraAdmissionErrorIsize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms instDiscriminantCameraAdmissionErrorIsize

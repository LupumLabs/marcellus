import Lean
import Navier.FreeSurface.MixedSupportRegressions

/-! Exhaustive type, value, opaque-body and source-contact audit of the
source-rooted mixed-support bridge. The elaboration-time auditor is outside
the logical roots; principal public types are guarded below. -/

namespace Navier.FreeSurface.MixedSupportAudit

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

private partial def reachable (edges : ConstantInfo → NameSet) (env : Environment)
    (pending : List Name) (seen : NameSet := {}) : Except String NameSet :=
  match pending with
  | [] => .ok seen
  | n :: rest =>
    if seen.contains n then reachable edges env rest seen
    else match env.find? n with
      | none => .error s!"missing dependency {n}"
      | some info => reachable edges env ((edges info).toList ++ rest) (seen.insert n)

private partial def reachableCached (graph : Std.HashMap Name (List Name)) (pending : List Name)
    (seen : NameSet := {}) : Except String NameSet :=
  match pending with
  | [] => .ok seen
  | n :: rest =>
    if seen.contains n then reachableCached graph rest seen
    else match graph[n]? with
      | none => .error s!"missing cached dependency {n}"
      | some direct => reachableCached graph (direct ++ rest) (seen.insert n)

syntax "#audit_source_mixed_support" : command

elab_rules : command
  | `(#audit_source_mixed_support) => do
    let env ← getEnv
    let modules : List String := [
      "Navier.FreeSurface.MixedSupport",
      "Navier.FreeSurface.MixedSupportResponse",
      "Navier.FreeSurface.MixedSupportRegressions"]
    let owned := (env.constants.toList.filterMap fun (n, _) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some n else none).mergeSort
        (fun a b => a.toString ≤ b.toString)
    let publicNames := owned.filter (fun n => !n.isInternal)
    let guardedPublic : List String := [
      "Aeneas.Std.Array.make.eq_1",
      "Navier.FreeSurface.CameraSource.coefficients.eq_1",
      "Navier.FreeSurface.MixedSupport.diffuse",
      "Navier.FreeSurface.MixedSupport.meaning",
      "Navier.FreeSurface.MixedSupport.observation",
      "Navier.FreeSurface.MixedSupport.observation.congr_simp",
      "Navier.FreeSurface.MixedSupport.omitted_mass",
      "Navier.FreeSurface.MixedSupport.original_mass",
      "Navier.FreeSurface.MixedSupport.public_getter_masses",
      "Navier.FreeSurface.MixedSupport.public_response",
      "Navier.FreeSurface.MixedSupport.public_view",
      "Navier.FreeSurface.MixedSupport.public_zero_response",
      "Navier.FreeSurface.MixedSupport.retainedAdmissible",
      "Navier.FreeSurface.MixedSupport.retainedCamera",
      "Navier.FreeSurface.MixedSupport.retainedCamera.eq_1",
      "Navier.FreeSurface.MixedSupport.retained_camera_joint",
      "Navier.FreeSurface.MixedSupport.retained_camera_marginal",
      "Navier.FreeSurface.MixedSupport.retained_camera_mass",
      "Navier.FreeSurface.MixedSupport.retained_mass",
      "Navier.FreeSurface.MixedSupport.retained_nonzero_original",
      "Navier.FreeSurface.MixedSupport.zero_retained",
      "Navier.FreeSurface.MixedSupportRegressions.atom",
      "Navier.FreeSurface.MixedSupportRegressions.atom.eq_1",
      "Navier.FreeSurface.MixedSupportRegressions.atomResponse",
      "Navier.FreeSurface.MixedSupportRegressions.atomResponse.eq_1",
      "Navier.FreeSurface.MixedSupportRegressions.atom_finite",
      "Navier.FreeSurface.MixedSupportRegressions.excessive_retention_refused",
      "Navier.FreeSurface.MixedSupportRegressions.fixtureReceipt",
      "Navier.FreeSurface.MixedSupportRegressions.fixtureReceipt.eq_1",
      "Navier.FreeSurface.MixedSupportRegressions.fixture_hit",
      "Navier.FreeSurface.MixedSupportRegressions.fullObservation",
      "Navier.FreeSurface.MixedSupportRegressions.fullObservation.eq_1",
      "Navier.FreeSurface.MixedSupportRegressions.full_admitted",
      "Navier.FreeSurface.MixedSupportRegressions.full_masses",
      "Navier.FreeSurface.MixedSupportRegressions.full_public_getters",
      "Navier.FreeSurface.MixedSupportRegressions.identityBranch",
      "Navier.FreeSurface.MixedSupportRegressions.identityBranch.eq_1",
      "Navier.FreeSurface.MixedSupportRegressions.identityChoices",
      "Navier.FreeSurface.MixedSupportRegressions.identityChoices.eq_1",
      "Navier.FreeSurface.MixedSupportRegressions.identity_selected",
      "Navier.FreeSurface.MixedSupportRegressions.matrices_identity",
      "Navier.FreeSurface.MixedSupportRegressions.mixedObservation",
      "Navier.FreeSurface.MixedSupportRegressions.mixedObservation.eq_1",
      "Navier.FreeSurface.MixedSupportRegressions.mixed_atom_exact",
      "Navier.FreeSurface.MixedSupportRegressions.mixed_masses",
      "Navier.FreeSurface.MixedSupportRegressions.offsets_zero",
      "Navier.FreeSurface.MixedSupportRegressions.oneBranch",
      "Navier.FreeSurface.MixedSupportRegressions.oneBranch.eq_1",
      "Navier.FreeSurface.MixedSupportRegressions.oneBranch_length",
      "Navier.FreeSurface.MixedSupportRegressions.oneBranch_nonempty",
      "Navier.FreeSurface.MixedSupportRegressions.partialCamera",
      "Navier.FreeSurface.MixedSupportRegressions.partialObservation",
      "Navier.FreeSurface.MixedSupportRegressions.partialObservation.eq_1",
      "Navier.FreeSurface.MixedSupportRegressions.partial_admitted",
      "Navier.FreeSurface.MixedSupportRegressions.partial_camera_identities",
      "Navier.FreeSurface.MixedSupportRegressions.partial_masses",
      "Navier.FreeSurface.MixedSupportRegressions.partial_public_getters",
      "Navier.FreeSurface.MixedSupportRegressions.partial_time_hit",
      "Navier.FreeSurface.MixedSupportRegressions.partial_time_marginal",
      "Navier.FreeSurface.MixedSupportRegressions.times_zero",
      "Navier.FreeSurface.MixedSupportRegressions.window",
      "Navier.FreeSurface.MixedSupportRegressions.window.eq_1",
      "Navier.FreeSurface.MixedSupportRegressions.zeroObservation",
      "Navier.FreeSurface.MixedSupportRegressions.zeroObservation.eq_1",
      "Navier.FreeSurface.MixedSupportRegressions.zero_admitted",
      "Navier.FreeSurface.MixedSupportRegressions.zero_has_no_camera",
      "Navier.FreeSurface.MixedSupportRegressions.zero_masses",
      "Navier.FreeSurface.MixedSupportRegressions.zero_public_getters",
      "Navier.FreeSurface.MixedSupportRegressions.zero_response_all_charged",
      "Navier.FreeSurface.MixedSupportRegressions.zero_retained_empty",
      "Navier.Semantics.FreeSurfaceAffineCameraFinite.hit.eq_1",
      "Navier.Semantics.FreeSurfaceAffineCameraFinite.time.eq_1",
      "Navier.Semantics.FreeSurfaceAffineCameraGeometry.matrix.eq_1",
      "Navier.Semantics.FreeSurfaceAffineCameraGeometry.selection.eq_1",
      "Navier.Semantics.FreeSurfaceAffineCameraMeasure.affine.eq_1",
      "Navier.Semantics.FreeSurfaceAffineCameraMeasure.hit.eq_1",
      "Navier.Semantics.FreeSurfaceCameraAdmissionBridge.cameraOfMeaning.congr_simp",
      "Navier.Semantics.FreeSurfaceCameraAdmissionBridge.first.eq_1",
      "Navier.Semantics.FreeSurfaceCameraAdmissionBridge.last.eq_1",
      "Navier.Semantics.FreeSurfaceCameraAdmissionBridge.matrices.eq_1",
      "Navier.Semantics.FreeSurfaceCameraAdmissionBridge.times.eq_1",
      "NavierFreeSurfaceCameraSource.free_surface.camera.admit.eq_1",
      "Option.isNone.eq_1",
      "Option.isNone.eq_2"]
    unless !owned.isEmpty do throwError "empty mixed-support inventory"
    for moduleName in modules do
      unless owned.any (fun n => match env.getModuleIdxFor? n with
        | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "owned module absent {moduleName}"
    unless publicNames.map Name.toString == guardedPublic do
      throwError "principal-type guard inventory differs from the complete public inventory"
    let logical ← match reachable typeValue env owned with
      | .ok names => pure names
      | .error error => throwError error
    let broad ← match reachable ConstantInfo.getUsedConstantsAsSet env owned with
      | .ok names => pure names
      | .error error => throwError error
    for n in logical.toList do
      unless broad.contains n do throwError "kernel API omitted explicit type/value dependency {n}"
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    let mut graph : Std.HashMap Name (List Name) := {}
    let mut axioms : Array String := #[]
    let mut opaqueRows : Array Json := #[]
    for n in logical.toList do
      let some info := env.find? n | throwError "missing logical dependency {n}"
      unless !info.isUnsafe && !info.isPartial do throwError "unsafe or partial logical dependency {n}"
      graph := graph.insert n (typeValue info).toList
      match info with
      | .axiomInfo _ =>
        unless allowed.contains n do throwError "nonstandard axiom {n}"
        axioms := axioms.push n.toString
      | .opaqueInfo _ =>
        unless (info.value? (allowOpaque := true)).isSome do throwError "opaque body unavailable {n}"
        opaqueRows := opaqueRows.push (Json.mkObj [
          ("name", toJson n.toString), ("value_available", toJson true),
          ("direct_constants", toJson ((typeValue info).toList.map Name.toString))])
      | _ => pure ()
    let source : Name := `NavierFreeSurfaceCameraSource.free_surface.camera.admit
    let getters : List Name := [
      `NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.original_mass,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.retained_mass,
      `NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.omitted_mass]
    let admission := `Navier.FreeSurface.CameraSource.admit_public_success
    let sourceSteps : List Name := [source,
      `NavierFreeSurfaceCameraSource.free_surface.camera.admit_loop.body,
      `NavierFreeSurfaceCameraSource.free_surface.camera.branch_density,
      `NavierFreeSurfaceCameraSource.free_surface.camera.validate_branch]
    let contacts : List (Name × List Name) := [
      (`Navier.FreeSurface.MixedSupport.meaning, [source, admission]),
      (`Navier.FreeSurface.MixedSupport.public_getter_masses, getters ++ [source, admission,
        `Navier.FreeSurface.MixedSupport.original_mass]),
      (`Navier.FreeSurface.MixedSupport.retainedAdmissible, [source,
        `Navier.Semantics.FreeSurfaceCameraAdmissionBridge.retainedWeights_le,
        `Navier.Semantics.FreeSurfaceCameraAdmissionBridge.admissible_of_meaning]),
      (`Navier.FreeSurface.MixedSupport.retained_camera_marginal, [source,
        `Navier.Semantics.FreeSurfaceCameraAdmissionBridge.retainedWeights,
        `Navier.Semantics.FreeSurfaceCameraAdmissionBridge.times,
        `Navier.Semantics.FreeSurfaceAffineCameraFinite.camera_timeMarginal]),
      (`Navier.FreeSurface.MixedSupport.diffuse, [source,
        `Navier.Semantics.FreeSurfaceAffineCameraFinite.sourceMeasure,
        `Navier.Semantics.FreeSurfaceAffineCameraFinite.time,
        `Navier.Semantics.FreeSurfaceAffineCameraFinite.hit]),
      (`Navier.FreeSurface.MixedSupport.public_response, getters ++ [source, admission,
        `Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.response_bound,
        `Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.slopeError,
        `Navier.Semantics.FreeSurfaceCamera.E1_sq_le_retained_E2,
        `Navier.Semantics.FreeSurfaceCamera.E2_weighted_time,
        `Navier.Semantics.FreeSurfaceVisibilityCoverage.retained_omitted_bound,
        `Navier.Semantics.FreeSurfaceGlobalEvolution.Solution]),
      (`Navier.FreeSurface.MixedSupport.public_zero_response, getters ++ [source, admission,
        `Navier.FreeSurface.MixedSupport.zero_retained,
        `Navier.Semantics.FreeSurfaceMixedSupportObservation.zero_retention_bound]),
      (`Navier.FreeSurface.MixedSupportRegressions.full_admitted, sourceSteps),
      (`Navier.FreeSurface.MixedSupportRegressions.partial_admitted, sourceSteps),
      (`Navier.FreeSurface.MixedSupportRegressions.zero_admitted, sourceSteps),
      (`Navier.FreeSurface.MixedSupportRegressions.excessive_retention_refused, sourceSteps ++ [
        `NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.RetentionExceedsOriginal]),
      (`Navier.FreeSurface.MixedSupportRegressions.full_public_getters, getters ++ [
        `Navier.FreeSurface.MixedSupportRegressions.full_admitted, admission]),
      (`Navier.FreeSurface.MixedSupportRegressions.partial_public_getters, getters ++ [
        `Navier.FreeSurface.MixedSupportRegressions.partial_admitted, admission]),
      (`Navier.FreeSurface.MixedSupportRegressions.zero_public_getters, getters ++ [
        `Navier.FreeSurface.MixedSupportRegressions.zero_admitted, admission]),
      (`Navier.FreeSurface.MixedSupportRegressions.partial_camera_identities, [source,
        `Navier.FreeSurface.MixedSupport.diffuse,
        `Navier.FreeSurface.MixedSupport.retained_mass]),
      (`Navier.FreeSurface.MixedSupportRegressions.partial_time_marginal, [source,
        `Navier.FreeSurface.MixedSupport.retained_camera_marginal]),
      (`Navier.FreeSurface.MixedSupportRegressions.zero_has_no_camera, [source,
        `Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.no_camera_of_zero]),
      (`Navier.FreeSurface.MixedSupportRegressions.zero_response_all_charged, [source,
        `Navier.FreeSurface.MixedSupport.public_zero_response]),
      (`Navier.FreeSurface.MixedSupportRegressions.mixed_masses, [source,
        `Navier.FreeSurface.MixedSupport.original_mass,
        `Navier.FreeSurface.MixedSupport.retained_mass,
        `Navier.FreeSurface.MixedSupport.omitted_mass]),
      (`Navier.FreeSurface.MixedSupportRegressions.mixed_atom_exact, [source,
        `Navier.FreeSurface.MixedSupportRegressions.partial_admitted,
        `Navier.FreeSurface.MixedSupportRegressions.mixed_masses,
        `Navier.Semantics.FreeSurfaceCamera.spatial_atom_zero,
        `Navier.Semantics.FreeSurfaceVisibilityCoverage.output])]
    for (root, required) in contacts do
      unless owned.contains root && !required.isEmpty do throwError "invalid causal root {root}"
      let all ← match reachableCached graph [root] with
        | .ok names => pure names
        | .error error => throwError error
      for contact in required do
        unless all.contains contact do throwError "causal root {root} misses {contact}"
    let zeroClosure ← match reachableCached graph [`Navier.FreeSurface.MixedSupport.public_zero_response] with
      | .ok names => pure names
      | .error error => throwError error
    for forbidden in [`Navier.FreeSurface.MixedSupport.retainedCamera, `Navier.FreeSurface.MixedSupport.diffuse] do
      if zeroClosure.contains forbidden then throwError "zero-retention theorem constructs {forbidden}"
    let mut inventory : Array Json := #[]
    for n in owned do
      let some info := env.find? n | throwError "missing owned declaration {n}"
      unless !info.isUnsafe && !info.isPartial do throwError "unsafe or partial owned declaration {n}"
      let value := info.value? (allowOpaque := true)
      match info with
      | .axiomInfo _ => throwError "owned axiom {n}"
      | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
        unless value.isSome do throwError "owned body unavailable {n}"
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throwError "unexpected owned declaration kind {n}"
      let principal ← liftTermElabM <| withOptions (fun options =>
        ((options.setBool `pp.fullNames true).setBool `pp.universes true).setBool `pp.proofs true)
        (Meta.ppExpr info.type)
      let rootAxioms ← collectAxioms n
      for axiomName in rootAxioms do
        unless allowed.contains axiomName do throwError "nonstandard axiom {axiomName} in {n}"
      let some index := env.getModuleIdxFor? n | throwError "missing declaration owner {n}"
      inventory := inventory.push (Json.mkObj [
        ("name", toJson n.toString), ("module", toJson env.header.moduleNames[index.toNat]!.toString),
        ("kind", toJson (kind info)), ("principal_type", toJson principal.pretty),
        ("is_unsafe", toJson info.isUnsafe), ("is_partial", toJson info.isPartial),
        ("value_available", toJson value.isSome), ("axioms", toJson (rootAxioms.toList.map Name.toString)),
        ("direct_constants", toJson ((typeValue info).toList.map Name.toString))])
    unless env.mainModule.toString == "Navier.FreeSurface.MixedSupportAudit" do
      throwError "unexpected audit implementation module"
    let auditor := env.constants.toList.filter (fun (n, _) => !env.isImportedConst n)
    for (n, _) in auditor do
      if logical.contains n || broad.contains n then throwError "logical root reaches elaboration-time auditor {n}"
    let report := Json.mkObj [
      ("status", toJson "strict-source-mixed-support-type-and-value-audit"),
      ("owned_modules", toJson modules), ("owned_count", toJson owned.length),
      ("guarded_public_count", toJson publicNames.length), ("guarded_public_names", toJson guardedPublic),
      ("owned_declarations", Json.arr inventory), ("axiom_frontier", toJson axioms),
      ("logical_type_value_dependency_count", toJson logical.size),
      ("logical_type_value_dependencies", toJson (logical.toList.map Name.toString)),
      ("opaque_dependencies", Json.arr opaqueRows),
      ("auditor_outside_logical_roots", toJson (auditor.map (fun (n, _) => n.toString))),
      ("causal_roots", toJson (contacts.map fun (root, required) => Json.mkObj [
        ("root", toJson root.toString), ("required_contacts", toJson (required.map Name.toString))])),
      ("zero_retention_constructs_no_retained_camera", toJson true),
      ("actual_navier_import_modules", toJson (env.header.moduleNames.toList.filter
        (fun n => n.toString.startsWith "Navier.") |>.map Name.toString |>.mergeSort (· ≤ ·)))]
    if let some destination ← liftIO (IO.getEnv "NAVIER_MIXED_SUPPORT_DEPENDENCY_REPORT") then
      let file := System.FilePath.mk destination
      unless file.isAbsolute do throwError "dependency report must be absolute"
      if ← liftIO file.pathExists then throwError "dependency report already exists"
      liftIO (IO.FS.writeFile file report.compress)
    logInfo m!"Mixed-support audit: {owned.length} owned declarations, {publicNames.length} public type guards, {logical.size} type/value dependencies, {contacts.length} causal roots"

#audit_source_mixed_support

end Navier.FreeSurface.MixedSupportAudit

section PrincipalTypes

set_option pp.unicode.fun true
set_option format.width 120
set_option pp.universes true
set_option pp.fullNames true

/-- info: @Aeneas.Std.Array.make.eq_1.{u_1} : ∀ {α : Type u_1} (n : Aeneas.Std.Usize) (init : List.{u_1} α)
  (hl : Eq.{1} (List.length.{u_1} init) ↑n),
  Eq.{u_1 + 1} (Aeneas.Std.Array.make.{u_1} n init hl) (Subtype.mk.{u_1 + 1} init hl) -/
#guard_msgs in
#check @Aeneas.Std.Array.make.eq_1

/-- info: Navier.FreeSurface.CameraSource.coefficients.eq_1 : ∀ (branch : Navier.FreeSurface.CameraSource.Branch) (i : Fin 6),
  Eq.{1} (Navier.FreeSurface.CameraSource.coefficients branch i)
    (Navier.FreeSurface.CameraSource.box (Navier.FreeSurface.CameraSource.coefficient branch i)) -/
#guard_msgs in
#check @Navier.FreeSurface.CameraSource.coefficients.eq_1

/-- info: @Navier.FreeSurface.MixedSupport.diffuse : {window : Navier.FreeSurface.CameraSource.Window} →
  {branches : Aeneas.Std.Slice.{0} Navier.FreeSurface.CameraSource.Branch} →
    {receipt : Navier.FreeSurface.CameraSource.Receipt} →
      (origin : ℝ) →
        (actual :
            Eq.{1} (NavierFreeSurfaceCameraSource.free_surface.camera.admit window branches)
              (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} receipt))) →
          (choices : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Choices branches) →
            (selected : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Selected branches choices) →
              (a b : ℝ) →
                (containsWindow :
                    HasSubset.Subset.{0}
                      (Set.Icc.{0} (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.first origin window)
                        (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.last origin window))
                      (Set.Icc.{0} a b)) →
                  (extra :
                      MeasureTheory.Measure.{0}
                        (Navier.Semantics.FreeSurfaceAffineCameraFinite.Source
                          (Aeneas.Std.Slice.length.{0} branches))) →
                    [inst : MeasureTheory.IsFiniteMeasure.{0} extra] →
                      (extra_inside :
                          ∀ᵐ (z :
                            Navier.Semantics.FreeSurfaceAffineCameraFinite.Source
                              (Aeneas.Std.Slice.length.{0} branches)) ∂extra,
                            Membership.mem.{0, 0} (Set.Icc.{0} a b)
                              (Navier.Semantics.FreeSurfaceAffineCameraFinite.time
                                (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.times origin branches) z)) →
                        LT.lt.{0} 0 ↑receipt.retained_mass →
                          Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.{0}
                            (Navier.FreeSurface.MixedSupport.observation origin actual choices selected a b
                              containsWindow extra extra_inside) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupport.diffuse

/-- info: @Navier.FreeSurface.MixedSupport.meaning : ∀ {window : Navier.FreeSurface.CameraSource.Window}
  {branches : Aeneas.Std.Slice.{0} Navier.FreeSurface.CameraSource.Branch}
  {receipt : Navier.FreeSurface.CameraSource.Receipt},
  Eq.{1} (NavierFreeSurfaceCameraSource.free_surface.camera.admit window branches)
      (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} receipt)) →
    Navier.FreeSurface.CameraSource.Meaning branches window receipt -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupport.meaning

/-- info: @Navier.FreeSurface.MixedSupport.observation : {window : Navier.FreeSurface.CameraSource.Window} →
  {branches : Aeneas.Std.Slice.{0} Navier.FreeSurface.CameraSource.Branch} →
    {receipt : Navier.FreeSurface.CameraSource.Receipt} →
      (origin : ℝ) →
        Eq.{1} (NavierFreeSurfaceCameraSource.free_surface.camera.admit window branches)
            (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} receipt)) →
          (choices : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Choices branches) →
            Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Selected branches choices →
              (a b : ℝ) →
                HasSubset.Subset.{0}
                    (Set.Icc.{0} (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.first origin window)
                      (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.last origin window))
                    (Set.Icc.{0} a b) →
                  (extra :
                      MeasureTheory.Measure.{0}
                        (Navier.Semantics.FreeSurfaceAffineCameraFinite.Source
                          (Aeneas.Std.Slice.length.{0} branches))) →
                    [MeasureTheory.IsFiniteMeasure.{0} extra] →
                      (∀ᵐ (z :
                          Navier.Semantics.FreeSurfaceAffineCameraFinite.Source
                            (Aeneas.Std.Slice.length.{0} branches)) ∂extra,
                          Membership.mem.{0, 0} (Set.Icc.{0} a b)
                            (Navier.Semantics.FreeSurfaceAffineCameraFinite.time
                              (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.times origin branches) z)) →
                        Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.{0}
                          (Navier.Semantics.FreeSurfaceAffineCameraFinite.Source (Aeneas.Std.Slice.length.{0} branches))
                          a b -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupport.observation

/-- info: @Navier.FreeSurface.MixedSupport.observation.congr_simp : ∀ {window window_1 : Navier.FreeSurface.CameraSource.Window}
  (e_window : Eq.{1} window window_1) {branches : Aeneas.Std.Slice.{0} Navier.FreeSurface.CameraSource.Branch}
  {receipt receipt_1 : Navier.FreeSurface.CameraSource.Receipt} (e_receipt : Eq.{1} receipt receipt_1)
  (origin origin_1 : ℝ) (e_origin : Eq.{1} origin origin_1)
  (actual :
    Eq.{1} (NavierFreeSurfaceCameraSource.free_surface.camera.admit window branches)
      (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} receipt)))
  (choices choices_1 : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Choices branches)
  (e_choices : Eq.{1} choices choices_1)
  (selected : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Selected branches choices) (a b : ℝ)
  (containsWindow :
    HasSubset.Subset.{0}
      (Set.Icc.{0} (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.first origin window)
        (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.last origin window))
      (Set.Icc.{0} a b))
  (extra extra_1 :
    MeasureTheory.Measure.{0}
      (Navier.Semantics.FreeSurfaceAffineCameraFinite.Source (Aeneas.Std.Slice.length.{0} branches)))
  (e_extra : Eq.{1} extra extra_1) [inst : MeasureTheory.IsFiniteMeasure.{0} extra]
  (extra_inside :
    ∀ᵐ (z : Navier.Semantics.FreeSurfaceAffineCameraFinite.Source (Aeneas.Std.Slice.length.{0} branches)) ∂extra,
      Membership.mem.{0, 0} (Set.Icc.{0} a b)
        (Navier.Semantics.FreeSurfaceAffineCameraFinite.time
          (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.times origin branches) z)),
  Eq.{1}
    (Navier.FreeSurface.MixedSupport.observation origin actual choices selected a b containsWindow extra extra_inside)
    (Navier.FreeSurface.MixedSupport.observation origin_1 ⋯ choices_1 ⋯ a b ⋯ extra_1 ⋯) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupport.observation.congr_simp

/-- info: @Navier.FreeSurface.MixedSupport.omitted_mass : ∀ {window : Navier.FreeSurface.CameraSource.Window}
  {branches : Aeneas.Std.Slice.{0} Navier.FreeSurface.CameraSource.Branch}
  {receipt : Navier.FreeSurface.CameraSource.Receipt} (origin : ℝ)
  (actual :
    Eq.{1} (NavierFreeSurfaceCameraSource.free_surface.camera.admit window branches)
      (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} receipt)))
  (choices : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Choices branches)
  (selected : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Selected branches choices) (a b : ℝ)
  (containsWindow :
    HasSubset.Subset.{0}
      (Set.Icc.{0} (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.first origin window)
        (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.last origin window))
      (Set.Icc.{0} a b))
  (extra :
    MeasureTheory.Measure.{0}
      (Navier.Semantics.FreeSurfaceAffineCameraFinite.Source (Aeneas.Std.Slice.length.{0} branches)))
  [inst : MeasureTheory.IsFiniteMeasure.{0} extra]
  (extra_inside :
    ∀ᵐ (z : Navier.Semantics.FreeSurfaceAffineCameraFinite.Source (Aeneas.Std.Slice.length.{0} branches)) ∂extra,
      Membership.mem.{0, 0} (Set.Icc.{0} a b)
        (Navier.Semantics.FreeSurfaceAffineCameraFinite.time
          (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.times origin branches) z)),
  Eq.{1}
    (MeasureTheory.Measure.real.{0}
      (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.omitted.{0}
        (Navier.FreeSurface.MixedSupport.observation origin actual choices selected a b containsWindow extra
          extra_inside))
      Set.univ.{0})
    (HAdd.hAdd.{0, 0, 0} (↑↑receipt.omitted_mass) (MeasureTheory.Measure.real.{0} extra Set.univ.{0})) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupport.omitted_mass

/-- info: @Navier.FreeSurface.MixedSupport.original_mass : ∀ {window : Navier.FreeSurface.CameraSource.Window}
  {branches : Aeneas.Std.Slice.{0} Navier.FreeSurface.CameraSource.Branch}
  {receipt : Navier.FreeSurface.CameraSource.Receipt} (origin : ℝ)
  (actual :
    Eq.{1} (NavierFreeSurfaceCameraSource.free_surface.camera.admit window branches)
      (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} receipt)))
  (choices : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Choices branches)
  (selected : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Selected branches choices) (a b : ℝ)
  (containsWindow :
    HasSubset.Subset.{0}
      (Set.Icc.{0} (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.first origin window)
        (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.last origin window))
      (Set.Icc.{0} a b))
  (extra :
    MeasureTheory.Measure.{0}
      (Navier.Semantics.FreeSurfaceAffineCameraFinite.Source (Aeneas.Std.Slice.length.{0} branches)))
  [inst : MeasureTheory.IsFiniteMeasure.{0} extra]
  (extra_inside :
    ∀ᵐ (z : Navier.Semantics.FreeSurfaceAffineCameraFinite.Source (Aeneas.Std.Slice.length.{0} branches)) ∂extra,
      Membership.mem.{0, 0} (Set.Icc.{0} a b)
        (Navier.Semantics.FreeSurfaceAffineCameraFinite.time
          (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.times origin branches) z)),
  Eq.{1}
    (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.mass.{0}
      (Navier.FreeSurface.MixedSupport.observation origin actual choices selected a b containsWindow extra
        extra_inside))
    (HAdd.hAdd.{0, 0, 0} (↑↑receipt.original_mass) (MeasureTheory.Measure.real.{0} extra Set.univ.{0})) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupport.original_mass

/-- info: @Navier.FreeSurface.MixedSupport.public_getter_masses : ∀ {window : Navier.FreeSurface.CameraSource.Window}
  {branches : Aeneas.Std.Slice.{0} Navier.FreeSurface.CameraSource.Branch}
  {receipt : Navier.FreeSurface.CameraSource.Receipt} (origin : ℝ)
  (actual :
    Eq.{1} (NavierFreeSurfaceCameraSource.free_surface.camera.admit window branches)
      (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} receipt)))
  (choices : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Choices branches)
  (selected : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Selected branches choices) (a b : ℝ)
  (containsWindow :
    HasSubset.Subset.{0}
      (Set.Icc.{0} (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.first origin window)
        (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.last origin window))
      (Set.Icc.{0} a b))
  (extra :
    MeasureTheory.Measure.{0}
      (Navier.Semantics.FreeSurfaceAffineCameraFinite.Source (Aeneas.Std.Slice.length.{0} branches)))
  [inst : MeasureTheory.IsFiniteMeasure.{0} extra]
  (extra_inside :
    ∀ᵐ (z : Navier.Semantics.FreeSurfaceAffineCameraFinite.Source (Aeneas.Std.Slice.length.{0} branches)) ∂extra,
      Membership.mem.{0, 0} (Set.Icc.{0} a b)
        (Navier.Semantics.FreeSurfaceAffineCameraFinite.time
          (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.times origin branches) z)),
  Eq.{1} (NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.original_mass receipt)
      (Aeneas.Std.Result.ok.{0} receipt.original_mass) ∧
    Eq.{1} (NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.retained_mass receipt)
        (Aeneas.Std.Result.ok.{0} receipt.retained_mass) ∧
      Eq.{1} (NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.omitted_mass receipt)
          (Aeneas.Std.Result.ok.{0} receipt.omitted_mass) ∧
        Eq.{1}
          (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.mass.{0}
            (Navier.FreeSurface.MixedSupport.observation origin actual choices selected a b containsWindow extra
              extra_inside))
          (HAdd.hAdd.{0, 0, 0} (↑↑receipt.original_mass) (MeasureTheory.Measure.real.{0} extra Set.univ.{0})) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupport.public_getter_masses

/-- info: @Navier.FreeSurface.MixedSupport.public_response : ∀ {window : Navier.FreeSurface.CameraSource.Window}
  {branches : Aeneas.Std.Slice.{0} Navier.FreeSurface.CameraSource.Branch}
  {receipt : Navier.FreeSurface.CameraSource.Receipt} (origin : ℝ)
  (actual :
    Eq.{1} (NavierFreeSurfaceCameraSource.free_surface.camera.admit window branches)
      (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} receipt)))
  (choices : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Choices branches)
  (selected : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Selected branches choices) (a b : ℝ)
  (containsWindow :
    HasSubset.Subset.{0}
      (Set.Icc.{0} (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.first origin window)
        (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.last origin window))
      (Set.Icc.{0} a b))
  (extra :
    MeasureTheory.Measure.{0}
      (Navier.Semantics.FreeSurfaceAffineCameraFinite.Source (Aeneas.Std.Slice.length.{0} branches)))
  [inst : MeasureTheory.IsFiniteMeasure.{0} extra]
  (extra_inside :
    ∀ᵐ (z : Navier.Semantics.FreeSurfaceAffineCameraFinite.Source (Aeneas.Std.Slice.length.{0} branches)) ∂extra,
      Membership.mem.{0, 0} (Set.Icc.{0} a b)
        (Navier.Semantics.FreeSurfaceAffineCameraFinite.time
          (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.times origin branches) z))
  {p : Navier.Semantics.FreeSurfaceModeFamily.Point} (ordered : LT.lt.{0} a b)
  {f g : Navier.Semantics.FreeSurfaceGlobalTraction.Input p a b}
  {x y : ↥(Navier.Semantics.FreeSurfaceGlobalStateSpace.State p)}
  (u : Navier.Semantics.FreeSurfaceGlobalEvolution.Solution f x)
  (v : Navier.Semantics.FreeSurfaceGlobalEvolution.Solution g y) (positive : LT.lt.{0} 0 ↑receipt.retained_mass)
  {firstResponse secondResponse :
    Navier.Semantics.FreeSurfaceAffineCameraFinite.Source (Aeneas.Std.Slice.length.{0} branches) → ℝ},
  MeasureTheory.Integrable.{0, 0} firstResponse
      (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.original.{0}
        (Navier.FreeSurface.MixedSupport.observation origin actual choices selected a b containsWindow extra
          extra_inside)) →
    MeasureTheory.Integrable.{0, 0} secondResponse
        (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.original.{0}
          (Navier.FreeSurface.MixedSupport.observation origin actual choices selected a b containsWindow extra
            extra_inside)) →
      ∀ {gain oscillation : ℝ},
        LE.le.{0} 0 gain →
          LE.le.{0} 0 oscillation →
            (∀ᵐ (z :
                Navier.Semantics.FreeSurfaceAffineCameraFinite.Source
                  (Aeneas.Std.Slice.length.{0}
                    branches)) ∂Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.original.{0}
                  (Navier.FreeSurface.MixedSupport.observation origin actual choices selected a b containsWindow extra
                    extra_inside),
                LE.le.{0} (abs.{0} (HSub.hSub.{0, 0, 0} (secondResponse z) (firstResponse z))) oscillation) →
              (∀ᵐ (z :
                  Navier.Semantics.FreeSurfaceAffineCameraFinite.Source
                    (Aeneas.Std.Slice.length.{0}
                      branches)) ∂Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.retained.{0}
                    (Navier.FreeSurface.MixedSupport.observation origin actual choices selected a b containsWindow extra
                      extra_inside),
                  LE.le.{0} (abs.{0} (HSub.hSub.{0, 0, 0} (secondResponse z) (firstResponse z)))
                    (HMul.hMul.{0, 0, 0} gain
                      (Norm.norm.{0}
                        (Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.slopeError.{0}
                          (Navier.FreeSurface.MixedSupport.diffuse origin actual choices selected a b containsWindow
                            extra extra_inside positive)
                          ordered u v z)))) →
                Navier.FreeSurface.CameraSource.PublicView branches window receipt ∧
                  LE.le.{0}
                    (abs.{0}
                      (HSub.hSub.{0, 0, 0}
                        (Navier.Semantics.FreeSurfaceVisibilityCoverage.output.{0}
                          (Navier.FreeSurface.MixedSupport.observation origin actual choices selected a b containsWindow
                            extra extra_inside)
                          secondResponse)
                        (Navier.Semantics.FreeSurfaceVisibilityCoverage.output.{0}
                          (Navier.FreeSurface.MixedSupport.observation origin actual choices selected a b containsWindow
                            extra extra_inside)
                          firstResponse)))
                    (HDiv.hDiv.{0, 0, 0}
                      (HAdd.hAdd.{0, 0, 0}
                        (HMul.hMul.{0, 0, 0} gain
                          (HMul.hMul.{0, 0, 0} ↑↑receipt.retained_mass
                            √(Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.energyAverage.{0}
                                (Navier.FreeSurface.MixedSupport.diffuse origin actual choices selected a b
                                  containsWindow extra extra_inside positive)
                                u v)))
                        (HMul.hMul.{0, 0, 0} oscillation
                          (HAdd.hAdd.{0, 0, 0} (↑↑receipt.omitted_mass)
                            (MeasureTheory.Measure.real.{0} extra Set.univ.{0}))))
                      (HAdd.hAdd.{0, 0, 0} (↑↑receipt.original_mass)
                        (MeasureTheory.Measure.real.{0} extra Set.univ.{0}))) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupport.public_response

/-- info: @Navier.FreeSurface.MixedSupport.public_view : ∀ {window : Navier.FreeSurface.CameraSource.Window}
  {branches : Aeneas.Std.Slice.{0} Navier.FreeSurface.CameraSource.Branch}
  {receipt : Navier.FreeSurface.CameraSource.Receipt},
  Eq.{1} (NavierFreeSurfaceCameraSource.free_surface.camera.admit window branches)
      (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} receipt)) →
    Navier.FreeSurface.CameraSource.PublicView branches window receipt -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupport.public_view

/-- info: @Navier.FreeSurface.MixedSupport.public_zero_response : ∀ {window : Navier.FreeSurface.CameraSource.Window}
  {branches : Aeneas.Std.Slice.{0} Navier.FreeSurface.CameraSource.Branch}
  {receipt : Navier.FreeSurface.CameraSource.Receipt} (origin : ℝ)
  (actual :
    Eq.{1} (NavierFreeSurfaceCameraSource.free_surface.camera.admit window branches)
      (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} receipt)))
  (choices : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Choices branches)
  (selected : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Selected branches choices) (a b : ℝ)
  (containsWindow :
    HasSubset.Subset.{0}
      (Set.Icc.{0} (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.first origin window)
        (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.last origin window))
      (Set.Icc.{0} a b))
  (extra :
    MeasureTheory.Measure.{0}
      (Navier.Semantics.FreeSurfaceAffineCameraFinite.Source (Aeneas.Std.Slice.length.{0} branches)))
  [inst : MeasureTheory.IsFiniteMeasure.{0} extra]
  (extra_inside :
    ∀ᵐ (z : Navier.Semantics.FreeSurfaceAffineCameraFinite.Source (Aeneas.Std.Slice.length.{0} branches)) ∂extra,
      Membership.mem.{0, 0} (Set.Icc.{0} a b)
        (Navier.Semantics.FreeSurfaceAffineCameraFinite.time
          (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.times origin branches) z)),
  Eq.{1} (↑receipt.retained_mass) 0 →
    ∀
      {firstResponse secondResponse :
        Navier.Semantics.FreeSurfaceAffineCameraFinite.Source (Aeneas.Std.Slice.length.{0} branches) → ℝ},
      MeasureTheory.Integrable.{0, 0} firstResponse
          (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.original.{0}
            (Navier.FreeSurface.MixedSupport.observation origin actual choices selected a b containsWindow extra
              extra_inside)) →
        MeasureTheory.Integrable.{0, 0} secondResponse
            (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.original.{0}
              (Navier.FreeSurface.MixedSupport.observation origin actual choices selected a b containsWindow extra
                extra_inside)) →
          ∀ {oscillation : ℝ},
            LE.le.{0} 0 oscillation →
              (∀ᵐ (z :
                  Navier.Semantics.FreeSurfaceAffineCameraFinite.Source
                    (Aeneas.Std.Slice.length.{0}
                      branches)) ∂Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.original.{0}
                    (Navier.FreeSurface.MixedSupport.observation origin actual choices selected a b containsWindow extra
                      extra_inside),
                  LE.le.{0} (abs.{0} (HSub.hSub.{0, 0, 0} (secondResponse z) (firstResponse z))) oscillation) →
                Navier.FreeSurface.CameraSource.PublicView branches window receipt ∧
                  LE.le.{0}
                    (abs.{0}
                      (HSub.hSub.{0, 0, 0}
                        (Navier.Semantics.FreeSurfaceVisibilityCoverage.output.{0}
                          (Navier.FreeSurface.MixedSupport.observation origin actual choices selected a b containsWindow
                            extra extra_inside)
                          secondResponse)
                        (Navier.Semantics.FreeSurfaceVisibilityCoverage.output.{0}
                          (Navier.FreeSurface.MixedSupport.observation origin actual choices selected a b containsWindow
                            extra extra_inside)
                          firstResponse)))
                    (HDiv.hDiv.{0, 0, 0}
                      (HAdd.hAdd.{0, 0, 0} 0
                        (HMul.hMul.{0, 0, 0} oscillation
                          (HAdd.hAdd.{0, 0, 0} (↑↑receipt.omitted_mass)
                            (MeasureTheory.Measure.real.{0} extra Set.univ.{0}))))
                      (HAdd.hAdd.{0, 0, 0} (↑↑receipt.original_mass)
                        (MeasureTheory.Measure.real.{0} extra Set.univ.{0}))) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupport.public_zero_response

/-- info: @Navier.FreeSurface.MixedSupport.retainedAdmissible : ∀ {window : Navier.FreeSurface.CameraSource.Window}
  {branches : Aeneas.Std.Slice.{0} Navier.FreeSurface.CameraSource.Branch}
  {receipt : Navier.FreeSurface.CameraSource.Receipt} (origin : ℝ),
  Eq.{1} (NavierFreeSurfaceCameraSource.free_surface.camera.admit window branches)
      (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} receipt)) →
    ∀ (choices : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Choices branches),
      Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Selected branches choices →
        ∀ (a b : ℝ),
          HasSubset.Subset.{0}
              (Set.Icc.{0} (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.first origin window)
                (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.last origin window))
              (Set.Icc.{0} a b) →
            LT.lt.{0} 0 ↑receipt.retained_mass →
              Navier.Semantics.FreeSurfaceAffineCameraFinite.Admissible
                (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.matrices choices)
                (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.offsets choices)
                (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.times origin branches)
                (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.retainedWeights branches)
                (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.densityBound receipt) a b -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupport.retainedAdmissible

/-- info: @Navier.FreeSurface.MixedSupport.retainedCamera : {window : Navier.FreeSurface.CameraSource.Window} →
  {branches : Aeneas.Std.Slice.{0} Navier.FreeSurface.CameraSource.Branch} →
    {receipt : Navier.FreeSurface.CameraSource.Receipt} →
      (origin : ℝ) →
        Eq.{1} (NavierFreeSurfaceCameraSource.free_surface.camera.admit window branches)
            (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} receipt)) →
          (choices : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Choices branches) →
            Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Selected branches choices →
              (a b : ℝ) →
                HasSubset.Subset.{0}
                    (Set.Icc.{0} (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.first origin window)
                      (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.last origin window))
                    (Set.Icc.{0} a b) →
                  LT.lt.{0} 0 ↑receipt.retained_mass →
                    Navier.Semantics.FreeSurfaceCamera.Camera.{0}
                      (Navier.Semantics.FreeSurfaceAffineCameraFinite.Source (Aeneas.Std.Slice.length.{0} branches)) a b -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupport.retainedCamera

/-- info: @Navier.FreeSurface.MixedSupport.retainedCamera.eq_1 : ∀ {window : Navier.FreeSurface.CameraSource.Window}
  {branches : Aeneas.Std.Slice.{0} Navier.FreeSurface.CameraSource.Branch}
  {receipt : Navier.FreeSurface.CameraSource.Receipt} (origin : ℝ)
  (actual :
    Eq.{1} (NavierFreeSurfaceCameraSource.free_surface.camera.admit window branches)
      (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} receipt)))
  (choices : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Choices branches)
  (selected : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Selected branches choices) (a b : ℝ)
  (containsWindow :
    HasSubset.Subset.{0}
      (Set.Icc.{0} (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.first origin window)
        (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.last origin window))
      (Set.Icc.{0} a b))
  (positive : LT.lt.{0} 0 ↑receipt.retained_mass),
  Eq.{1} (Navier.FreeSurface.MixedSupport.retainedCamera origin actual choices selected a b containsWindow positive)
    (Navier.Semantics.FreeSurfaceAffineCameraFinite.camera
      (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.matrices choices)
      (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.offsets choices)
      (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.times origin branches)
      (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.retainedWeights branches)
      (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.densityBound receipt) a b ⋯) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupport.retainedCamera.eq_1

/-- info: @Navier.FreeSurface.MixedSupport.retained_camera_joint : ∀ {window : Navier.FreeSurface.CameraSource.Window}
  {branches : Aeneas.Std.Slice.{0} Navier.FreeSurface.CameraSource.Branch}
  {receipt : Navier.FreeSurface.CameraSource.Receipt} (origin : ℝ)
  (actual :
    Eq.{1} (NavierFreeSurfaceCameraSource.free_surface.camera.admit window branches)
      (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} receipt)))
  (choices : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Choices branches)
  (selected : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Selected branches choices) (a b : ℝ)
  (containsWindow :
    HasSubset.Subset.{0}
      (Set.Icc.{0} (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.first origin window)
        (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.last origin window))
      (Set.Icc.{0} a b))
  (positive : LT.lt.{0} 0 ↑receipt.retained_mass),
  LE.le.{0}
    (Navier.Semantics.FreeSurfaceCamera.Camera.joint.{0}
      (Navier.FreeSurface.MixedSupport.retainedCamera origin actual choices selected a b containsWindow positive))
    (Navier.Semantics.FreeSurfaceCamera.Camera.product.{0}
      (Navier.FreeSurface.MixedSupport.retainedCamera origin actual choices selected a b containsWindow positive)) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupport.retained_camera_joint

/-- info: @Navier.FreeSurface.MixedSupport.retained_camera_marginal : ∀ {window : Navier.FreeSurface.CameraSource.Window}
  {branches : Aeneas.Std.Slice.{0} Navier.FreeSurface.CameraSource.Branch}
  {receipt : Navier.FreeSurface.CameraSource.Receipt} (origin : ℝ)
  (actual :
    Eq.{1} (NavierFreeSurfaceCameraSource.free_surface.camera.admit window branches)
      (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} receipt)))
  (choices : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Choices branches)
  (selected : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Selected branches choices) (a b : ℝ)
  (containsWindow :
    HasSubset.Subset.{0}
      (Set.Icc.{0} (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.first origin window)
        (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.last origin window))
      (Set.Icc.{0} a b))
  (positive : LT.lt.{0} 0 ↑receipt.retained_mass),
  Eq.{1}
    (Navier.Semantics.FreeSurfaceCamera.Camera.timeMarginal.{0}
      (Navier.FreeSurface.MixedSupport.retainedCamera origin actual choices selected a b containsWindow positive))
    (MeasureTheory.Measure.sum.{0, 0} fun j ↦
      HSMul.hSMul.{0, 0, 0} (↑(Navier.Semantics.FreeSurfaceCameraAdmissionBridge.retainedWeights branches j))
        (MeasureTheory.Measure.dirac.{0} (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.times origin branches j))) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupport.retained_camera_marginal

/-- info: @Navier.FreeSurface.MixedSupport.retained_camera_mass : ∀ {window : Navier.FreeSurface.CameraSource.Window}
  {branches : Aeneas.Std.Slice.{0} Navier.FreeSurface.CameraSource.Branch}
  {receipt : Navier.FreeSurface.CameraSource.Receipt} (origin : ℝ)
  (actual :
    Eq.{1} (NavierFreeSurfaceCameraSource.free_surface.camera.admit window branches)
      (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} receipt)))
  (choices : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Choices branches)
  (selected : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Selected branches choices) (a b : ℝ)
  (containsWindow :
    HasSubset.Subset.{0}
      (Set.Icc.{0} (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.first origin window)
        (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.last origin window))
      (Set.Icc.{0} a b))
  (positive : LT.lt.{0} 0 ↑receipt.retained_mass),
  Eq.{1}
    (Navier.Semantics.FreeSurfaceCamera.Camera.mass.{0}
      (Navier.FreeSurface.MixedSupport.retainedCamera origin actual choices selected a b containsWindow positive))
    ↑↑receipt.retained_mass -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupport.retained_camera_mass

/-- info: @Navier.FreeSurface.MixedSupport.retained_mass : ∀ {window : Navier.FreeSurface.CameraSource.Window}
  {branches : Aeneas.Std.Slice.{0} Navier.FreeSurface.CameraSource.Branch}
  {receipt : Navier.FreeSurface.CameraSource.Receipt} (origin : ℝ)
  (actual :
    Eq.{1} (NavierFreeSurfaceCameraSource.free_surface.camera.admit window branches)
      (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} receipt)))
  (choices : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Choices branches)
  (selected : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Selected branches choices) (a b : ℝ)
  (containsWindow :
    HasSubset.Subset.{0}
      (Set.Icc.{0} (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.first origin window)
        (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.last origin window))
      (Set.Icc.{0} a b))
  (extra :
    MeasureTheory.Measure.{0}
      (Navier.Semantics.FreeSurfaceAffineCameraFinite.Source (Aeneas.Std.Slice.length.{0} branches)))
  [inst : MeasureTheory.IsFiniteMeasure.{0} extra]
  (extra_inside :
    ∀ᵐ (z : Navier.Semantics.FreeSurfaceAffineCameraFinite.Source (Aeneas.Std.Slice.length.{0} branches)) ∂extra,
      Membership.mem.{0, 0} (Set.Icc.{0} a b)
        (Navier.Semantics.FreeSurfaceAffineCameraFinite.time
          (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.times origin branches) z)),
  Eq.{1}
    (MeasureTheory.Measure.real.{0}
      (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.retained.{0}
        (Navier.FreeSurface.MixedSupport.observation origin actual choices selected a b containsWindow extra
          extra_inside))
      Set.univ.{0})
    ↑↑receipt.retained_mass -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupport.retained_mass

/-- info: @Navier.FreeSurface.MixedSupport.retained_nonzero_original : ∀ {window : Navier.FreeSurface.CameraSource.Window}
  {branches : Aeneas.Std.Slice.{0} Navier.FreeSurface.CameraSource.Branch}
  {receipt : Navier.FreeSurface.CameraSource.Receipt},
  Eq.{1} (NavierFreeSurfaceCameraSource.free_surface.camera.admit window branches)
      (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} receipt)) →
    ∀ (j : Fin (Aeneas.Std.Slice.length.{0} branches)),
      Ne.{1} (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.retainedWeights branches j) 0 →
        Ne.{1} (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.originalWeights branches j) 0 -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupport.retained_nonzero_original

/-- info: @Navier.FreeSurface.MixedSupport.zero_retained : ∀ {window : Navier.FreeSurface.CameraSource.Window}
  {branches : Aeneas.Std.Slice.{0} Navier.FreeSurface.CameraSource.Branch}
  {receipt : Navier.FreeSurface.CameraSource.Receipt} (origin : ℝ)
  (actual :
    Eq.{1} (NavierFreeSurfaceCameraSource.free_surface.camera.admit window branches)
      (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} receipt)))
  (choices : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Choices branches)
  (selected : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Selected branches choices) (a b : ℝ)
  (containsWindow :
    HasSubset.Subset.{0}
      (Set.Icc.{0} (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.first origin window)
        (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.last origin window))
      (Set.Icc.{0} a b))
  (extra :
    MeasureTheory.Measure.{0}
      (Navier.Semantics.FreeSurfaceAffineCameraFinite.Source (Aeneas.Std.Slice.length.{0} branches)))
  [inst : MeasureTheory.IsFiniteMeasure.{0} extra]
  (extra_inside :
    ∀ᵐ (z : Navier.Semantics.FreeSurfaceAffineCameraFinite.Source (Aeneas.Std.Slice.length.{0} branches)) ∂extra,
      Membership.mem.{0, 0} (Set.Icc.{0} a b)
        (Navier.Semantics.FreeSurfaceAffineCameraFinite.time
          (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.times origin branches) z)),
  Eq.{1} (↑receipt.retained_mass) 0 →
    Eq.{1}
      (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.retained.{0}
        (Navier.FreeSurface.MixedSupport.observation origin actual choices selected a b containsWindow extra
          extra_inside))
      0 -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupport.zero_retained

/-- info: Navier.FreeSurface.MixedSupportRegressions.atom : MeasureTheory.Measure.{0}
  (Navier.Semantics.FreeSurfaceAffineCameraFinite.Source
    (Aeneas.Std.Slice.length.{0} (Navier.FreeSurface.MixedSupportRegressions.oneBranch 1#u32))) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.atom

/-- info: Navier.FreeSurface.MixedSupportRegressions.atom.eq_1 : Eq.{1} Navier.FreeSurface.MixedSupportRegressions.atom
  (MeasureTheory.Measure.dirac.{0} (Prod.mk.{0, 0} 0 0)) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.atom.eq_1

/-- info: Navier.FreeSurface.MixedSupportRegressions.atomResponse : Navier.Semantics.FreeSurfaceAffineCameraFinite.Source
    (Aeneas.Std.Slice.length.{0} (Navier.FreeSurface.MixedSupportRegressions.oneBranch 1#u32)) →
  ℝ -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.atomResponse

/-- info: Navier.FreeSurface.MixedSupportRegressions.atomResponse.eq_1 : ∀
  (z :
    Navier.Semantics.FreeSurfaceAffineCameraFinite.Source
      (Aeneas.Std.Slice.length.{0} (Navier.FreeSurface.MixedSupportRegressions.oneBranch 1#u32))),
  Eq.{1} (Navier.FreeSurface.MixedSupportRegressions.atomResponse z)
    (ite.{1}
      (Eq.{1}
        (Navier.Semantics.FreeSurfaceAffineCameraFinite.hit
          (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.matrices
            (Navier.FreeSurface.MixedSupportRegressions.identityChoices 1#u32))
          (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.offsets
            (Navier.FreeSurface.MixedSupportRegressions.identityChoices 1#u32))
          z)
        0)
      1 0) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.atomResponse.eq_1

/-- info: Navier.FreeSurface.MixedSupportRegressions.atom_finite : MeasureTheory.IsFiniteMeasure.{0}
  Navier.FreeSurface.MixedSupportRegressions.atom -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.atom_finite

/-- info: Navier.FreeSurface.MixedSupportRegressions.excessive_retention_refused : Eq.{1}
  (NavierFreeSurfaceCameraSource.free_surface.camera.admit Navier.FreeSurface.MixedSupportRegressions.window
    (Navier.FreeSurface.MixedSupportRegressions.oneBranch 4#u32))
  (Aeneas.Std.Result.ok.{0}
    (Aeneas.Std.core.result.Result.Err.{0, 0}
      (NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.RetentionExceedsOriginal 0#usize))) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.excessive_retention_refused

/-- info: Navier.FreeSurface.MixedSupportRegressions.fixtureReceipt : Aeneas.Std.U32 →
  Aeneas.Std.U64 → Aeneas.Std.U64 → Navier.FreeSurface.CameraSource.Receipt -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.fixtureReceipt

/-- info: Navier.FreeSurface.MixedSupportRegressions.fixtureReceipt.eq_1 : ∀ (retained : Aeneas.Std.U32)
  (retainedMass omittedMass : Aeneas.Std.U64),
  Eq.{1} (Navier.FreeSurface.MixedSupportRegressions.fixtureReceipt retained retainedMass omittedMass)
    {
      branches :=
        Aeneas.Std.Array.make.{0} 16#usize
          (List.cons.{0} (Navier.FreeSurface.MixedSupportRegressions.identityBranch retained)
            (List.replicate.{0} 15 NavierFreeSurfaceCameraSource.free_surface.camera.ZERO_BRANCH))
          ⋯,
      count := 1#usize, window := Navier.FreeSurface.MixedSupportRegressions.window, original_mass := 3#u64,
      retained_mass := retainedMass, omitted_mass := omittedMass, density_cap := { raw := 4294967296#u128 } } -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.fixtureReceipt.eq_1

/-- info: Navier.FreeSurface.MixedSupportRegressions.fixture_hit : ∀ (retained : Aeneas.Std.U32)
  (z :
    Navier.Semantics.FreeSurfaceAffineCameraFinite.Source
      (Aeneas.Std.Slice.length.{0} (Navier.FreeSurface.MixedSupportRegressions.oneBranch retained))),
  Eq.{1}
    (Navier.Semantics.FreeSurfaceAffineCameraFinite.hit
      (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.matrices
        (Navier.FreeSurface.MixedSupportRegressions.identityChoices retained))
      (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.offsets
        (Navier.FreeSurface.MixedSupportRegressions.identityChoices retained))
      z)
    (Navier.Semantics.FreeSurfaceAffineCameraMeasure.physicalScale z.2) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.fixture_hit

/-- info: Navier.FreeSurface.MixedSupportRegressions.fullObservation : Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.{0}
  (Navier.Semantics.FreeSurfaceAffineCameraFinite.Source
    (Aeneas.Std.Slice.length.{0} (Navier.FreeSurface.MixedSupportRegressions.oneBranch 3#u32)))
  0 1 -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.fullObservation

/-- info: Navier.FreeSurface.MixedSupportRegressions.fullObservation.eq_1 : Eq.{1}
  Navier.FreeSurface.MixedSupportRegressions.fullObservation
  (Navier.FreeSurface.MixedSupport.observation 0 Navier.FreeSurface.MixedSupportRegressions.full_admitted
    (Navier.FreeSurface.MixedSupportRegressions.identityChoices 3#u32)
    Navier.FreeSurface.MixedSupportRegressions.fullObservation._proof_1 0 1
    Navier.FreeSurface.MixedSupportRegressions.contains_window✝ 0
    Navier.FreeSurface.MixedSupportRegressions.fullObservation._proof_4) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.fullObservation.eq_1

/-- info: Navier.FreeSurface.MixedSupportRegressions.full_admitted : Eq.{1}
  (NavierFreeSurfaceCameraSource.free_surface.camera.admit Navier.FreeSurface.MixedSupportRegressions.window
    (Navier.FreeSurface.MixedSupportRegressions.oneBranch 3#u32))
  (Aeneas.Std.Result.ok.{0}
    (Aeneas.Std.core.result.Result.Ok.{0, 0}
      (Navier.FreeSurface.MixedSupportRegressions.fixtureReceipt 3#u32 3#u64 0#u64))) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.full_admitted

/-- info: Navier.FreeSurface.MixedSupportRegressions.full_masses : Eq.{1}
    (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.mass.{0}
      Navier.FreeSurface.MixedSupportRegressions.fullObservation)
    3 ∧
  Eq.{1}
      (MeasureTheory.Measure.real.{0}
        (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.retained.{0}
          Navier.FreeSurface.MixedSupportRegressions.fullObservation)
        Set.univ.{0})
      3 ∧
    Eq.{1}
      (MeasureTheory.Measure.real.{0}
        (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.omitted.{0}
          Navier.FreeSurface.MixedSupportRegressions.fullObservation)
        Set.univ.{0})
      0 -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.full_masses

/-- info: Navier.FreeSurface.MixedSupportRegressions.full_public_getters : Eq.{1}
    (NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.original_mass
      (Navier.FreeSurface.MixedSupportRegressions.fixtureReceipt 3#u32 3#u64 0#u64))
    (Aeneas.Std.Result.ok.{0} 3#u64) ∧
  Eq.{1}
      (NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.retained_mass
        (Navier.FreeSurface.MixedSupportRegressions.fixtureReceipt 3#u32 3#u64 0#u64))
      (Aeneas.Std.Result.ok.{0} 3#u64) ∧
    Eq.{1}
      (NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.omitted_mass
        (Navier.FreeSurface.MixedSupportRegressions.fixtureReceipt 3#u32 3#u64 0#u64))
      (Aeneas.Std.Result.ok.{0} 0#u64) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.full_public_getters

/-- info: Navier.FreeSurface.MixedSupportRegressions.identityBranch : Aeneas.Std.U32 → Navier.FreeSurface.CameraSource.Branch -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.identityBranch

/-- info: Navier.FreeSurface.MixedSupportRegressions.identityBranch.eq_1 : ∀ (retained : Aeneas.Std.U32),
  Eq.{1} (Navier.FreeSurface.MixedSupportRegressions.identityBranch retained)
    {
      coefficients :=
        Aeneas.Std.Array.make.{0} 6#usize
          (List.cons.{0} (Navier.FreeSurface.MixedSupportRegressions.interval✝ 4294967296#i64)
            (List.cons.{0} (Navier.FreeSurface.MixedSupportRegressions.interval✝ 0#i64)
              (List.cons.{0} (Navier.FreeSurface.MixedSupportRegressions.interval✝ 0#i64)
                (List.cons.{0} (Navier.FreeSurface.MixedSupportRegressions.interval✝ 4294967296#i64)
                  (List.cons.{0} (Navier.FreeSurface.MixedSupportRegressions.interval✝ 0#i64)
                    (List.cons.{0} (Navier.FreeSurface.MixedSupportRegressions.interval✝ 0#i64) List.nil.{0}))))))
          Navier.FreeSurface.MixedSupportRegressions.identityBranch._proof_4,
      time_q32 := 0#u64, original_weight := 3#u32, retained_weight := retained } -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.identityBranch.eq_1

/-- info: Navier.FreeSurface.MixedSupportRegressions.identityChoices : (retained : Aeneas.Std.U32) →
  Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Choices
    (Navier.FreeSurface.MixedSupportRegressions.oneBranch retained) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.identityChoices

/-- info: Navier.FreeSurface.MixedSupportRegressions.identityChoices.eq_1 : ∀ (retained : Aeneas.Std.U32)
  (x : Fin (Aeneas.Std.Slice.length.{0} (Navier.FreeSurface.MixedSupportRegressions.oneBranch retained))),
  Eq.{1} (Navier.FreeSurface.MixedSupportRegressions.identityChoices retained x)
    (Matrix.vecCons.{0} 4294967296
      (Matrix.vecCons.{0} 0
        (Matrix.vecCons.{0} 0
          (Matrix.vecCons.{0} 4294967296 (Matrix.vecCons.{0} 0 (Matrix.vecCons.{0} 0 Matrix.vecEmpty.{0})))))) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.identityChoices.eq_1

/-- info: Navier.FreeSurface.MixedSupportRegressions.identity_selected : ∀ (retained : Aeneas.Std.U32),
  Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Selected
    (Navier.FreeSurface.MixedSupportRegressions.oneBranch retained)
    (Navier.FreeSurface.MixedSupportRegressions.identityChoices retained) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.identity_selected

/-- info: Navier.FreeSurface.MixedSupportRegressions.matrices_identity : ∀ (retained : Aeneas.Std.U32),
  Eq.{1}
    (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.matrices
      (Navier.FreeSurface.MixedSupportRegressions.identityChoices retained))
    fun x ↦ 1 -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.matrices_identity

/-- info: Navier.FreeSurface.MixedSupportRegressions.mixedObservation : Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.{0}
  (Navier.Semantics.FreeSurfaceAffineCameraFinite.Source
    (Aeneas.Std.Slice.length.{0} (Navier.FreeSurface.MixedSupportRegressions.oneBranch 1#u32)))
  0 1 -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.mixedObservation

/-- info: Navier.FreeSurface.MixedSupportRegressions.mixedObservation.eq_1 : Eq.{1}
  Navier.FreeSurface.MixedSupportRegressions.mixedObservation
  (Navier.FreeSurface.MixedSupport.observation 0 Navier.FreeSurface.MixedSupportRegressions.partial_admitted
    (Navier.FreeSurface.MixedSupportRegressions.identityChoices 1#u32)
    Navier.FreeSurface.MixedSupportRegressions.partialObservation._proof_4 0 1
    Navier.FreeSurface.MixedSupportRegressions.contains_window✝
    (HAdd.hAdd.{0, 0, 0} Navier.FreeSurface.MixedSupportRegressions.atom
      Navier.FreeSurface.MixedSupportRegressions.atom)
    Navier.FreeSurface.MixedSupportRegressions.atoms_inside✝) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.mixedObservation.eq_1

/-- info: Navier.FreeSurface.MixedSupportRegressions.mixed_atom_exact : Eq.{1}
  (Navier.Semantics.FreeSurfaceVisibilityCoverage.output.{0} Navier.FreeSurface.MixedSupportRegressions.mixedObservation
    Navier.FreeSurface.MixedSupportRegressions.atomResponse)
  (2 / 5) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.mixed_atom_exact

/-- info: Navier.FreeSurface.MixedSupportRegressions.mixed_masses : Eq.{1}
    (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.mass.{0}
      Navier.FreeSurface.MixedSupportRegressions.mixedObservation)
    5 ∧
  Eq.{1}
      (MeasureTheory.Measure.real.{0}
        (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.retained.{0}
          Navier.FreeSurface.MixedSupportRegressions.mixedObservation)
        Set.univ.{0})
      1 ∧
    Eq.{1}
      (MeasureTheory.Measure.real.{0}
        (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.omitted.{0}
          Navier.FreeSurface.MixedSupportRegressions.mixedObservation)
        Set.univ.{0})
      4 -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.mixed_masses

/-- info: Navier.FreeSurface.MixedSupportRegressions.offsets_zero : ∀ (retained : Aeneas.Std.U32),
  Eq.{1}
    (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.offsets
      (Navier.FreeSurface.MixedSupportRegressions.identityChoices retained))
    fun x ↦ 0 -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.offsets_zero

/-- info: Navier.FreeSurface.MixedSupportRegressions.oneBranch : Aeneas.Std.U32 →
  Aeneas.Std.Slice.{0} Navier.FreeSurface.CameraSource.Branch -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.oneBranch

/-- info: Navier.FreeSurface.MixedSupportRegressions.oneBranch.eq_1 : ∀ (retained : Aeneas.Std.U32),
  Eq.{1} (Navier.FreeSurface.MixedSupportRegressions.oneBranch retained)
    (Subtype.mk.{1} (List.cons.{0} (Navier.FreeSurface.MixedSupportRegressions.identityBranch retained) List.nil.{0}) ⋯) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.oneBranch.eq_1

/-- info: Navier.FreeSurface.MixedSupportRegressions.oneBranch_length : ∀ (retained : Aeneas.Std.U32),
  Eq.{1} (Aeneas.Std.Slice.length.{0} (Navier.FreeSurface.MixedSupportRegressions.oneBranch retained)) 1 -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.oneBranch_length

/-- info: Navier.FreeSurface.MixedSupportRegressions.oneBranch_nonempty : ∀ (retained : Aeneas.Std.U32),
  NeZero.{0} (Aeneas.Std.Slice.length.{0} (Navier.FreeSurface.MixedSupportRegressions.oneBranch retained)) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.oneBranch_nonempty

/-- info: Navier.FreeSurface.MixedSupportRegressions.partialCamera : Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.{0}
  Navier.FreeSurface.MixedSupportRegressions.partialObservation -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.partialCamera

/-- info: Navier.FreeSurface.MixedSupportRegressions.partialObservation : Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.{0}
  (Navier.Semantics.FreeSurfaceAffineCameraFinite.Source
    (Aeneas.Std.Slice.length.{0} (Navier.FreeSurface.MixedSupportRegressions.oneBranch 1#u32)))
  0 1 -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.partialObservation

/-- info: Navier.FreeSurface.MixedSupportRegressions.partialObservation.eq_1 : Eq.{1}
  Navier.FreeSurface.MixedSupportRegressions.partialObservation
  (Navier.FreeSurface.MixedSupport.observation 0 Navier.FreeSurface.MixedSupportRegressions.partial_admitted
    (Navier.FreeSurface.MixedSupportRegressions.identityChoices 1#u32)
    Navier.FreeSurface.MixedSupportRegressions.partialObservation._proof_4 0 1
    Navier.FreeSurface.MixedSupportRegressions.contains_window✝ 0
    Navier.FreeSurface.MixedSupportRegressions.partialObservation._proof_7) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.partialObservation.eq_1

/-- info: Navier.FreeSurface.MixedSupportRegressions.partial_admitted : Eq.{1}
  (NavierFreeSurfaceCameraSource.free_surface.camera.admit Navier.FreeSurface.MixedSupportRegressions.window
    (Navier.FreeSurface.MixedSupportRegressions.oneBranch 1#u32))
  (Aeneas.Std.Result.ok.{0}
    (Aeneas.Std.core.result.Result.Ok.{0, 0}
      (Navier.FreeSurface.MixedSupportRegressions.fixtureReceipt 1#u32 1#u64 2#u64))) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.partial_admitted

/-- info: Navier.FreeSurface.MixedSupportRegressions.partial_camera_identities : Eq.{1}
    (Navier.Semantics.FreeSurfaceCamera.Camera.original.{0}
      (Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.camera.{0}
        Navier.FreeSurface.MixedSupportRegressions.partialCamera))
    (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.retained.{0}
      Navier.FreeSurface.MixedSupportRegressions.partialObservation) ∧
  Eq.{1}
      (Navier.Semantics.FreeSurfaceCamera.Camera.time.{0}
        (Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.camera.{0}
          Navier.FreeSurface.MixedSupportRegressions.partialCamera))
      (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.time.{0}
        Navier.FreeSurface.MixedSupportRegressions.partialObservation) ∧
    Eq.{1}
        (Navier.Semantics.FreeSurfaceCamera.Camera.hit.{0}
          (Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.camera.{0}
            Navier.FreeSurface.MixedSupportRegressions.partialCamera))
        (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.hit.{0}
          Navier.FreeSurface.MixedSupportRegressions.partialObservation) ∧
      Eq.{1}
        (Navier.Semantics.FreeSurfaceCamera.Camera.mass.{0}
          (Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.camera.{0}
            Navier.FreeSurface.MixedSupportRegressions.partialCamera))
        1 -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.partial_camera_identities

/-- info: Navier.FreeSurface.MixedSupportRegressions.partial_masses : Eq.{1}
    (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.mass.{0}
      Navier.FreeSurface.MixedSupportRegressions.partialObservation)
    3 ∧
  Eq.{1}
      (MeasureTheory.Measure.real.{0}
        (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.retained.{0}
          Navier.FreeSurface.MixedSupportRegressions.partialObservation)
        Set.univ.{0})
      1 ∧
    Eq.{1}
      (MeasureTheory.Measure.real.{0}
        (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.omitted.{0}
          Navier.FreeSurface.MixedSupportRegressions.partialObservation)
        Set.univ.{0})
      2 -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.partial_masses

/-- info: Navier.FreeSurface.MixedSupportRegressions.partial_public_getters : Eq.{1}
    (NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.original_mass
      (Navier.FreeSurface.MixedSupportRegressions.fixtureReceipt 1#u32 1#u64 2#u64))
    (Aeneas.Std.Result.ok.{0} 3#u64) ∧
  Eq.{1}
      (NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.retained_mass
        (Navier.FreeSurface.MixedSupportRegressions.fixtureReceipt 1#u32 1#u64 2#u64))
      (Aeneas.Std.Result.ok.{0} 1#u64) ∧
    Eq.{1}
      (NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.omitted_mass
        (Navier.FreeSurface.MixedSupportRegressions.fixtureReceipt 1#u32 1#u64 2#u64))
      (Aeneas.Std.Result.ok.{0} 2#u64) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.partial_public_getters

/-- info: Navier.FreeSurface.MixedSupportRegressions.partial_time_hit : ∀
  (z :
    Navier.Semantics.FreeSurfaceAffineCameraFinite.Source
      (Aeneas.Std.Slice.length.{0} (Navier.FreeSurface.MixedSupportRegressions.oneBranch 1#u32))),
  Eq.{1}
      (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.time.{0}
        Navier.FreeSurface.MixedSupportRegressions.partialObservation z)
      0 ∧
    Eq.{1}
      (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.hit.{0}
        Navier.FreeSurface.MixedSupportRegressions.partialObservation z)
      (Navier.Semantics.FreeSurfaceAffineCameraMeasure.physicalScale z.2) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.partial_time_hit

/-- info: Navier.FreeSurface.MixedSupportRegressions.partial_time_marginal : Eq.{1}
  (Navier.Semantics.FreeSurfaceCamera.Camera.timeMarginal.{0}
    (Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.camera.{0}
      Navier.FreeSurface.MixedSupportRegressions.partialCamera))
  (MeasureTheory.Measure.dirac.{0} 0) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.partial_time_marginal

/-- info: Navier.FreeSurface.MixedSupportRegressions.times_zero : ∀ (retained : Aeneas.Std.U32),
  Eq.{1}
    (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.times 0
      (Navier.FreeSurface.MixedSupportRegressions.oneBranch retained))
    fun x ↦ 0 -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.times_zero

/-- info: Navier.FreeSurface.MixedSupportRegressions.window : Navier.FreeSurface.CameraSource.Window -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.window

/-- info: Navier.FreeSurface.MixedSupportRegressions.window.eq_1 : Eq.{1} Navier.FreeSurface.MixedSupportRegressions.window
  { first_q32 := 0#u64, last_q32 := 0#u64 } -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.window.eq_1

/-- info: Navier.FreeSurface.MixedSupportRegressions.zeroObservation : Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.{0}
  (Navier.Semantics.FreeSurfaceAffineCameraFinite.Source
    (Aeneas.Std.Slice.length.{0} (Navier.FreeSurface.MixedSupportRegressions.oneBranch 0#u32)))
  0 1 -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.zeroObservation

/-- info: Navier.FreeSurface.MixedSupportRegressions.zeroObservation.eq_1 : Eq.{1}
  Navier.FreeSurface.MixedSupportRegressions.zeroObservation
  (Navier.FreeSurface.MixedSupport.observation 0 Navier.FreeSurface.MixedSupportRegressions.zero_admitted
    (Navier.FreeSurface.MixedSupportRegressions.identityChoices 0#u32)
    Navier.FreeSurface.MixedSupportRegressions.zeroObservation._proof_2 0 1
    Navier.FreeSurface.MixedSupportRegressions.contains_window✝ 0
    Navier.FreeSurface.MixedSupportRegressions.zeroObservation._proof_5) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.zeroObservation.eq_1

/-- info: Navier.FreeSurface.MixedSupportRegressions.zero_admitted : Eq.{1}
  (NavierFreeSurfaceCameraSource.free_surface.camera.admit Navier.FreeSurface.MixedSupportRegressions.window
    (Navier.FreeSurface.MixedSupportRegressions.oneBranch 0#u32))
  (Aeneas.Std.Result.ok.{0}
    (Aeneas.Std.core.result.Result.Ok.{0, 0}
      (Navier.FreeSurface.MixedSupportRegressions.fixtureReceipt 0#u32 0#u64 3#u64))) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.zero_admitted

/-- info: Navier.FreeSurface.MixedSupportRegressions.zero_has_no_camera : IsEmpty.{1}
  (Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.{0}
    Navier.FreeSurface.MixedSupportRegressions.zeroObservation) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.zero_has_no_camera

/-- info: Navier.FreeSurface.MixedSupportRegressions.zero_masses : Eq.{1}
    (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.mass.{0}
      Navier.FreeSurface.MixedSupportRegressions.zeroObservation)
    3 ∧
  Eq.{1}
      (MeasureTheory.Measure.real.{0}
        (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.retained.{0}
          Navier.FreeSurface.MixedSupportRegressions.zeroObservation)
        Set.univ.{0})
      0 ∧
    Eq.{1}
      (MeasureTheory.Measure.real.{0}
        (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.omitted.{0}
          Navier.FreeSurface.MixedSupportRegressions.zeroObservation)
        Set.univ.{0})
      3 -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.zero_masses

/-- info: Navier.FreeSurface.MixedSupportRegressions.zero_public_getters : Eq.{1}
    (NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.original_mass
      (Navier.FreeSurface.MixedSupportRegressions.fixtureReceipt 0#u32 0#u64 3#u64))
    (Aeneas.Std.Result.ok.{0} 3#u64) ∧
  Eq.{1}
      (NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.retained_mass
        (Navier.FreeSurface.MixedSupportRegressions.fixtureReceipt 0#u32 0#u64 3#u64))
      (Aeneas.Std.Result.ok.{0} 0#u64) ∧
    Eq.{1}
      (NavierFreeSurfaceCameraSource.free_surface.camera.AdmittedAffineCamera.impl.omitted_mass
        (Navier.FreeSurface.MixedSupportRegressions.fixtureReceipt 0#u32 0#u64 3#u64))
      (Aeneas.Std.Result.ok.{0} 3#u64) -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.zero_public_getters

/-- info: Navier.FreeSurface.MixedSupportRegressions.zero_response_all_charged : Navier.FreeSurface.CameraSource.PublicView
    (Navier.FreeSurface.MixedSupportRegressions.oneBranch 0#u32) Navier.FreeSurface.MixedSupportRegressions.window
    (Navier.FreeSurface.MixedSupportRegressions.fixtureReceipt 0#u32 0#u64 3#u64) ∧
  LE.le.{0}
    (abs.{0}
      (HSub.hSub.{0, 0, 0}
        (Navier.Semantics.FreeSurfaceVisibilityCoverage.output.{0}
          Navier.FreeSurface.MixedSupportRegressions.zeroObservation fun x ↦ 1)
        (Navier.Semantics.FreeSurfaceVisibilityCoverage.output.{0}
          Navier.FreeSurface.MixedSupportRegressions.zeroObservation fun x ↦ 0)))
    1 -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.zero_response_all_charged

/-- info: Navier.FreeSurface.MixedSupportRegressions.zero_retained_empty : Eq.{1}
  (Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.retained.{0}
    Navier.FreeSurface.MixedSupportRegressions.zeroObservation)
  0 -/
#guard_msgs in
#check @Navier.FreeSurface.MixedSupportRegressions.zero_retained_empty

/-- info: @Navier.Semantics.FreeSurfaceAffineCameraFinite.hit.eq_1 : ∀ {n : ℕ}
  (A : Fin n → Navier.Semantics.FreeSurfaceAffineCameraMeasure.Matrix2)
  (offset : Fin n → Navier.Semantics.FreeSurfaceHorizontalRealization.Horizontal)
  (z : Navier.Semantics.FreeSurfaceAffineCameraFinite.Source n),
  Eq.{1} (Navier.Semantics.FreeSurfaceAffineCameraFinite.hit A offset z)
    (Navier.Semantics.FreeSurfaceAffineCameraMeasure.hit (A z.1) (offset z.1) z.2) -/
#guard_msgs in
#check @Navier.Semantics.FreeSurfaceAffineCameraFinite.hit.eq_1

/-- info: @Navier.Semantics.FreeSurfaceAffineCameraFinite.time.eq_1 : ∀ {n : ℕ} (times : Fin n → ℝ)
  (z : Navier.Semantics.FreeSurfaceAffineCameraFinite.Source n),
  Eq.{1} (Navier.Semantics.FreeSurfaceAffineCameraFinite.time times z) (times z.1) -/
#guard_msgs in
#check @Navier.Semantics.FreeSurfaceAffineCameraFinite.time.eq_1

/-- info: Navier.Semantics.FreeSurfaceAffineCameraGeometry.matrix.eq_1 : ∀ (v : Fin 6 → ℝ),
  Eq.{1} (Navier.Semantics.FreeSurfaceAffineCameraGeometry.matrix v)
    (Matrix.vecCons.{0}
      (Matrix.vecCons.{0} (HDiv.hDiv.{0, 0, 0} (v 0) ↑Navier.FreeSurface.CameraModel.scale)
        (Matrix.vecCons.{0} (HDiv.hDiv.{0, 0, 0} (v 1) ↑Navier.FreeSurface.CameraModel.scale) Matrix.vecEmpty.{0}))
      (Matrix.vecCons.{0}
        (Matrix.vecCons.{0} (HDiv.hDiv.{0, 0, 0} (v 2) ↑Navier.FreeSurface.CameraModel.scale)
          (Matrix.vecCons.{0} (HDiv.hDiv.{0, 0, 0} (v 3) ↑Navier.FreeSurface.CameraModel.scale) Matrix.vecEmpty.{0}))
        Matrix.vecEmpty.{0})) -/
#guard_msgs in
#check @Navier.Semantics.FreeSurfaceAffineCameraGeometry.matrix.eq_1

/-- info: Navier.Semantics.FreeSurfaceAffineCameraGeometry.selection.eq_1 : ∀ (c : Navier.FreeSurface.CameraModel.Coefficients)
  (v : Fin 6 → ℝ),
  Eq.{1} (Navier.Semantics.FreeSurfaceAffineCameraGeometry.selection c v)
    (∀ (i : Fin 6), LE.le.{0} (↑(c i).lower) (v i) ∧ LE.le.{0} (v i) ↑(c i).upper) -/
#guard_msgs in
#check @Navier.Semantics.FreeSurfaceAffineCameraGeometry.selection.eq_1

/-- info: Navier.Semantics.FreeSurfaceAffineCameraMeasure.affine.eq_1 : ∀
  (A : Navier.Semantics.FreeSurfaceAffineCameraMeasure.Matrix2)
  (b y : Navier.Semantics.FreeSurfaceHorizontalRealization.Horizontal),
  Eq.{1} (Navier.Semantics.FreeSurfaceAffineCameraMeasure.affine A b y)
    (HAdd.hAdd.{0, 0, 0} ((Matrix.toLin'.{0, 0, 0} A) y) b) -/
#guard_msgs in
#check @Navier.Semantics.FreeSurfaceAffineCameraMeasure.affine.eq_1

/-- info: Navier.Semantics.FreeSurfaceAffineCameraMeasure.hit.eq_1 : ∀
  (A : Navier.Semantics.FreeSurfaceAffineCameraMeasure.Matrix2)
  (b y : Navier.Semantics.FreeSurfaceHorizontalRealization.Horizontal),
  Eq.{1} (Navier.Semantics.FreeSurfaceAffineCameraMeasure.hit A b y)
    (Navier.Semantics.FreeSurfaceAffineCameraMeasure.physicalScale
      (Navier.Semantics.FreeSurfaceAffineCameraMeasure.affine A b y)) -/
#guard_msgs in
#check @Navier.Semantics.FreeSurfaceAffineCameraMeasure.hit.eq_1

/-- info: Navier.Semantics.FreeSurfaceCameraAdmissionBridge.cameraOfMeaning.congr_simp : ∀ (origin : ℝ)
  (branches : Aeneas.Std.Slice.{0} Navier.FreeSurface.CameraSource.Branch)
  (window : Navier.FreeSurface.CameraSource.Window) (receipt receipt_1 : Navier.FreeSurface.CameraSource.Receipt)
  (e_receipt : Eq.{1} receipt receipt_1) (meaning : Navier.FreeSurface.CameraSource.Meaning branches window receipt)
  (choices choices_1 : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Choices branches)
  (e_choices : Eq.{1} choices choices_1)
  (selected : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Selected branches choices),
  Eq.{1}
    (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.cameraOfMeaning origin branches window receipt meaning choices
      selected)
    (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.cameraOfMeaning origin branches window receipt_1 ⋯ choices_1 ⋯) -/
#guard_msgs in
#check @Navier.Semantics.FreeSurfaceCameraAdmissionBridge.cameraOfMeaning.congr_simp

/-- info: Navier.Semantics.FreeSurfaceCameraAdmissionBridge.first.eq_1 : ∀ (origin : ℝ)
  (window : Navier.FreeSurface.CameraSource.Window),
  Eq.{1} (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.first origin window)
    (HAdd.hAdd.{0, 0, 0} origin (HDiv.hDiv.{0, 0, 0} ↑↑window.first_q32 ↑Navier.FreeSurface.CameraModel.scale)) -/
#guard_msgs in
#check @Navier.Semantics.FreeSurfaceCameraAdmissionBridge.first.eq_1

/-- info: Navier.Semantics.FreeSurfaceCameraAdmissionBridge.last.eq_1 : ∀ (origin : ℝ)
  (window : Navier.FreeSurface.CameraSource.Window),
  Eq.{1} (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.last origin window)
    (HAdd.hAdd.{0, 0, 0} origin (HDiv.hDiv.{0, 0, 0} ↑↑window.last_q32 ↑Navier.FreeSurface.CameraModel.scale)) -/
#guard_msgs in
#check @Navier.Semantics.FreeSurfaceCameraAdmissionBridge.last.eq_1

/-- info: @Navier.Semantics.FreeSurfaceCameraAdmissionBridge.matrices.eq_1 : ∀
  {branches : Aeneas.Std.Slice.{0} Navier.FreeSurface.CameraSource.Branch}
  (choices : Navier.Semantics.FreeSurfaceCameraAdmissionBridge.Choices branches)
  (j : Fin (Aeneas.Std.Slice.length.{0} branches)),
  Eq.{1} (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.matrices choices j)
    (Navier.Semantics.FreeSurfaceAffineCameraGeometry.matrix (choices j)) -/
#guard_msgs in
#check @Navier.Semantics.FreeSurfaceCameraAdmissionBridge.matrices.eq_1

/-- info: Navier.Semantics.FreeSurfaceCameraAdmissionBridge.times.eq_1 : ∀ (origin : ℝ)
  (branches : Aeneas.Std.Slice.{0} Navier.FreeSurface.CameraSource.Branch)
  (j : Fin (Aeneas.Std.Slice.length.{0} branches)),
  Eq.{1} (Navier.Semantics.FreeSurfaceCameraAdmissionBridge.times origin branches j)
    (HAdd.hAdd.{0, 0, 0} origin
      (HDiv.hDiv.{0, 0, 0} ↑↑(Navier.Semantics.FreeSurfaceCameraAdmissionBridge.branch branches j).time_q32
        ↑Navier.FreeSurface.CameraModel.scale)) -/
#guard_msgs in
#check @Navier.Semantics.FreeSurfaceCameraAdmissionBridge.times.eq_1

/-- info: NavierFreeSurfaceCameraSource.free_surface.camera.admit.eq_1 : ∀
  (window : NavierFreeSurfaceCameraSource.free_surface.camera.TimeWindow)
  (branches : Aeneas.Std.Slice.{0} NavierFreeSurfaceCameraSource.free_surface.camera.AffineBranch),
  Eq.{1} (NavierFreeSurfaceCameraSource.free_surface.camera.admit window branches)
    (ite.{1} (GT.gt.{0} window.first_q32 window.last_q32)
      (Aeneas.Std.Result.ok.{0}
        (Aeneas.Std.core.result.Result.Err.{0, 0}
          NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.InvalidTimeWindow))
      (have count := Aeneas.Std.Slice.len.{0} branches;
      ite.{1} (GT.gt.{0} count NavierFreeSurfaceCameraSource.free_surface.camera.MAX_AFFINE_BRANCHES)
        (Aeneas.Std.Result.ok.{0}
          (Aeneas.Std.core.result.Result.Err.{0, 0}
            NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.WorkLimit))
        (have stored :=
          Aeneas.Std.Array.repeat.{0} 16#usize NavierFreeSurfaceCameraSource.free_surface.camera.ZERO_BRANCH;
        do
        let (stored1, original_mass, retained_mass, cap, refusal) ←
          NavierFreeSurfaceCameraSource.free_surface.camera.admit_loop window.first_q32 window.last_q32 branches count
              stored 0#u64 0#u64 0#u128 Option.none.{0} 0#usize
        match refusal with
          | Option.none.{0} =>
            ite.{1} (Eq.{1} original_mass 0#u64)
              (Aeneas.Std.Result.ok.{0}
                (Aeneas.Std.core.result.Result.Err.{0, 0}
                  NavierFreeSurfaceCameraSource.free_surface.camera.CameraAdmissionError.ZeroOriginalMass))
              do
              let i ← HSub.hSub.{0, 0, 0} original_mass retained_mass
              Aeneas.Std.Result.ok.{0}
                  (Aeneas.Std.core.result.Result.Ok.{0, 0}
                    { branches := stored1, count := count, window := window, original_mass := original_mass,
                      retained_mass := retained_mass, omitted_mass := i, density_cap := { raw := cap } })
          | Option.some.{0} error => Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Err.{0, 0} error)))) -/
#guard_msgs in
#check @NavierFreeSurfaceCameraSource.free_surface.camera.admit.eq_1

/-- info: @Option.isNone.eq_1.{u_1} : ∀ {α : Type u_1} (val : α), Eq.{1} (Option.isNone.{u_1} (Option.some.{u_1} val)) Bool.false -/
#guard_msgs in
#check @Option.isNone.eq_1

/-- info: @Option.isNone.eq_2.{u_1} : ∀ {α : Type u_1}, Eq.{1} (Option.isNone.{u_1} Option.none.{u_1}) Bool.true -/
#guard_msgs in
#check @Option.isNone.eq_2

end PrincipalTypes

import Lean
import Navier.Semantics.FreeSurfaceCameraMeasure
import Navier.Semantics.FreeSurfaceCameraEnergy
import Navier.Semantics.FreeSurfaceCameraRegressions

/-! Complete type, value, opaque and causal-kernel audit of common-hit camera energy. -/

namespace Navier.Semantics.FreeSurfaceCameraEnergyAudit

open Lean Elab Command

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

private def typeValue (c : ConstantInfo) : NameSet :=
  c.type.getUsedConstantsAsSet ++ match c.value? (allowOpaque := true) with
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

private partial def closure (edges : ConstantInfo → NameSet) (env : Environment)
    (pending : List Name) (seen : NameSet := {}) : Except String NameSet :=
  match pending with
  | [] => .ok seen
  | n :: rest =>
    if seen.contains n then closure edges env rest seen
    else match env.find? n with
      | none => .error s!"missing dependency: {n}"
      | some c => closure edges env ((edges c).toList ++ rest) (seen.insert n)

syntax "#audit_free_surface_camera_energy" : command

elab_rules : command
  | `(#audit_free_surface_camera_energy) => do
    let env ← getEnv
    let modules := ["Navier.Semantics.FreeSurfaceCameraMeasure",
      "Navier.Semantics.FreeSurfaceCameraEnergy",
      "Navier.Semantics.FreeSurfaceCameraRegressions"]
    let owned := env.constants.toList.filterMap fun (n, _) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some n else none
    let publicNames := owned.filter fun n => !n.isInternal
    unless !owned.isEmpty do throwError "empty camera energy qualification"
    for moduleName in modules do
      unless owned.any (fun n => match env.getModuleIdxFor? n with
        | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "owned module absent: {moduleName}"
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    let explicit ← match closure typeValue env owned with
      | .ok names => pure names
      | .error error => throwError error
    let broad ← match closure ConstantInfo.getUsedConstantsAsSet env owned with
      | .ok names => pure names
      | .error error => throwError error
    for n in explicit.toList do
      unless broad.contains n do throwError "kernel API omitted explicit dependency: {n}"
    unless env.mainModule.toString == "Navier.Semantics.FreeSurfaceCameraEnergyAudit" do
      throwError "unexpected auditor implementation module"
    let auditor := env.constants.toList.filter fun (n, _) => !env.isImportedConst n
    unless !auditor.isEmpty do throwError "missing auditor implementation inventory"
    let mut auditorRows : Array Json := #[]
    for (n, c) in auditor do
      unless !explicit.contains n && !broad.contains n do
        throwError "semantic closure reaches elaboration-time auditor implementation: {n}"
      let statement ← liftTermElabM <| withOptions (fun options =>
        ((options.setBool `pp.fullNames true).setBool `pp.universes true).setBool `pp.proofs true)
        (Meta.ppExpr c.type)
      let value := c.value? (allowOpaque := true)
      auditorRows := auditorRows.push (Json.mkObj [
        ("name", toJson n.toString), ("kind", toJson (kind c)),
        ("classification", toJson "elaboration-time auditor implementation; outside semantic roots"),
        ("is_unsafe", toJson c.isUnsafe), ("is_partial", toJson c.isPartial),
        ("statement", toJson statement.pretty), ("value_available", toJson value.isSome),
        ("type_constants", toJson (c.type.getUsedConstantsAsSet.toList.map Name.toString)),
        ("value_constants", toJson (match value with
          | some body => body.getUsedConstantsAsSet.toList.map Name.toString
          | none => []))])
    let contacts : List Name := [``Navier.Semantics.FreeSurfaceCamera.E2_weighted_time,
      ``Navier.Semantics.FreeSurfaceCamera.E1_sq_le_retained_E2,
      ``Navier.Semantics.FreeSurfaceCamera.productSlope_sections,
      ``Navier.Semantics.FreeSurfaceCamera.sampleSlope_representative_independent,
      ``Navier.Semantics.FreeSurfaceCamera.actual_finite_sample_converges,
      ``Navier.Semantics.FreeSurfaceCamera.productSlope_difference,
      ``Navier.Semantics.FreeSurfaceCamera.spatial_atom_zero,
      ``Navier.Semantics.FreeSurfaceCameraRegressions.atomic_time_weighted_comparison,
      ``Navier.Semantics.FreeSurfaceCameraRegressions.two_atomic_times_weighted_comparison,
      ``Navier.Semantics.FreeSurfaceCameraRegressions.half_coverage_errors,
      ``Navier.Semantics.FreeSurfaceCameraRegressions.zero_coverage_errors,
      ``Navier.Semantics.FreeSurfaceCameraRegressions.signed_cancellation_strong_error,
      ``Navier.Semantics.FreeSurfaceCameraRegressions.spatial_point_sampling_rejected,
      ``Navier.Semantics.FreeSurfaceCameraRegressions.null_spatial_changes_independent,
      ``Navier.Semantics.FreeSurfaceCameraRegressions.actual_solution_finite_completion,
      ``Navier.Semantics.FreeSurfaceGlobalEvolution.solution_exists,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.slopeL2_energy_bound,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.slopeL2_finite,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.finiteGradient]
    for n in contacts do
      unless explicit.contains n do throwError "camera contact absent: {n}"
    let physicalRoot := ``Navier.Semantics.FreeSurfaceCamera.E2_weighted_time
    let physicalContacts : List Name := [``Navier.Semantics.FreeSurfaceCamera.productSlope,
      ``Navier.Semantics.FreeSurfaceCamera.finiteProduct,
      ``Navier.Semantics.FreeSurfaceCamera.finiteProduct_sub_norm_sq,
      ``Navier.Semantics.FreeSurfaceCamera.sample,
      ``Navier.Semantics.FreeSurfaceCamera.clippedTrace,
      ``Navier.Semantics.FreeSurfaceGlobalEnergy.differenceSolution,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.slopeL2_finite,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.slopeL2_energy_bound,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.finiteGradient,
      ``Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight,
      ``Navier.Semantics.FreeSurfaceHorizontalRealization.slope]
    let physicalClosure ← match closure typeValue env [physicalRoot] with
      | .ok names => pure names
      | .error error => throwError error
    for n in physicalContacts do
      unless physicalClosure.contains n do throwError "camera physical-gradient contact absent: {n}"
    let mut ownedRows : Array Json := #[]
    for n in owned do
      let some c := env.find? n | throwError "missing owned declaration: {n}"
      unless !c.isUnsafe && !c.isPartial do throwError "unsafe or partial owned declaration: {n}"
      unless kind c != "axiom" do throwError "owned axiom: {n}"
      match c with
      | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
        unless (c.value? (allowOpaque := true)).isSome do throwError "owned value unavailable: {n}"
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throwError "unexpected owned kernel kind: {n}"
      let some index := env.getModuleIdxFor? n | throwError "missing owner: {n}"
      let statement ← liftTermElabM <| withOptions (fun options =>
        ((options.setBool `pp.fullNames true).setBool `pp.universes true).setBool `pp.proofs true)
        (Meta.ppExpr c.type)
      let declarationAxioms ← collectAxioms n
      for axiomName in declarationAxioms do
        unless allowed.contains axiomName do
          throwError "unapproved axiom in owned declaration {n}: {axiomName}"
      ownedRows := ownedRows.push (Json.mkObj [
        ("name", toJson n.toString), ("kind", toJson (kind c)),
        ("module", toJson env.header.moduleNames[index.toNat]!.toString),
        ("statement", toJson statement.pretty),
        ("axioms", toJson (declarationAxioms.toList.map Name.toString)),
        ("value_available", toJson (c.value? (allowOpaque := true)).isSome)])
    let mut edges : Array Json := #[]
    let mut opaques : Array Json := #[]
    let mut metadata : Array Json := #[]
    let mut metadataRoots : List Name := []
    let mut axioms : List Name := []
    for n in broad.toList do
      let some c := env.find? n | throwError "missing reached declaration: {n}"
      if kind c == "axiom" then
        unless allowed.contains n do throwError "unapproved axiom: {n}"
        axioms := n :: axioms
      let value := c.value? (allowOpaque := true)
      edges := edges.push (Json.mkObj [
        ("name", toJson n.toString), ("kind", toJson (kind c)),
        ("type_constants", toJson (c.type.getUsedConstantsAsSet.toList.map Name.toString)),
        ("value_available", toJson value.isSome),
        ("value_constants", toJson (match value with
          | some body => body.getUsedConstantsAsSet.toList.map Name.toString
          | none => []))])
      if kind c == "opaque" then
        let some body := value | throwError "reached opaque body unavailable: {n}"
        let rendered ← liftTermElabM <| withOptions (fun options =>
          ((options.setBool `pp.fullNames true).setBool `pp.universes true).setBool `pp.proofs true)
          (Meta.ppExpr body)
        opaques := opaques.push (Json.mkObj [
          ("name", toJson n.toString), ("body", toJson rendered.pretty),
          ("body_constants", toJson (body.getUsedConstantsAsSet.toList.map Name.toString))])
      let direct := typeValue c
      for child in c.getUsedConstantsAsSet.toList do
        unless direct.contains child do
          let lawful := match c with
            | .inductInfo data => data.ctors.contains child
            | .ctorInfo data => data.name == child
            | .recInfo data => data.all.contains child
            | _ => false
          unless lawful do throwError "unexplained kernel metadata edge: {n} -> {child}"
          metadataRoots := child :: metadataRoots
          metadata := metadata.push (Json.mkObj [
            ("parent", toJson n.toString), ("kind", toJson (kind c)), ("child", toJson child.toString)])
    let causal ← match closure typeValue env metadataRoots with
      | .ok names => pure names
      | .error error => throwError error
    for n in broad.toList do
      unless explicit.contains n || causal.contains n do
        throwError "unexplained transitive kernel metadata: {n}"
    let mut imports : Array Json := #[]
    for moduleName in env.header.moduleNames do
      let file ← liftIO (Lean.findOLean moduleName)
      imports := imports.push (Json.mkObj [
        ("module", toJson moduleName.toString), ("artifact", toJson file.toString)])
    let report := Json.mkObj [
      ("status", toJson "pass"), ("qualification", toJson "semantic-common-hit-camera-l2-only"),
      ("modules", toJson modules), ("owned_count", toJson owned.length), ("owned", Json.arr ownedRows),
      ("public_count", toJson publicNames.length), ("public_names", toJson (publicNames.map Name.toString)),
      ("semantic_root_scope", toJson "all declarations in three camera semantic/regression modules; accepted physical Fourier providers remain inherited"),
      ("auditor_implementation_scope", toJson "inventoried elaboration-time code; excluded explicitly from semantic logical qualification"),
      ("auditor_implementation", Json.arr auditorRows),
      ("required_contacts", toJson (contacts.map Name.toString)),
      ("physical_gradient_reachability", Json.mkObj [
        ("root", toJson physicalRoot.toString),
        ("required_contacts", toJson (physicalContacts.map Name.toString)),
        ("reachable_constant_count", toJson physicalClosure.size)]),
      ("explicit_count", toJson explicit.size), ("kernel_api_count", toJson broad.size),
      ("explicit_names", toJson (explicit.toList.map Name.toString)),
      ("kernel_api_names", toJson (broad.toList.map Name.toString)),
      ("axioms", toJson (axioms.map Name.toString)), ("dependency_edges", Json.arr edges),
      ("opaque_bodies", Json.arr opaques), ("causal_metadata_edges", Json.arr metadata),
      ("actual_import_modules", Json.arr imports)]
    if let some destination ← liftIO (IO.getEnv "NAVIER_CAMERA_ENERGY_AUDIT") then
      let file := System.FilePath.mk destination
      unless file.isAbsolute do throwError "audit report path must be absolute"
      if ← liftIO file.pathExists then throwError "audit report path already exists"
      liftIO (IO.FS.writeFile file (report.pretty ++ "\n"))


/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.beta

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.beta_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.beta_integrable

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.beta_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.beta_measurable

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.casesOn

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.ctorIdx

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.density

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.density_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.density_le

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.finite

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.hit

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.hit_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.hit_measurable

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.joint

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.joint.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.joint.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.joint_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.joint_finite

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.joint_preserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.joint_preserving

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.mass

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.mass.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.mass.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.mass_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.mass_pos

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.mk

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.mk.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.mk.congr_simp

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.mk.inj

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.mk.injEq

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.mk.noConfusion

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.mk.sizeOf_spec

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.noConfusion

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.noConfusionType

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.original

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.original_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.original_finite

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.positive

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.product

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.product.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.product.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.product_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.product_finite

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.product_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.product_inside

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.rec

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.recOn

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.time

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.timeMarginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.timeMarginal

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.timeMarginal.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.timeMarginal.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.time_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.time_finite

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.time_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.time_inside

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.time_inside_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.time_inside_ae

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.time_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.time_measurable

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.weightedTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.weightedTime

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.weightedTime.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.weightedTime.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.weightedTime_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.weightedTime_finite

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.weightedTime_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.weightedTime_inside

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Camera.weightedTime_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Camera.weightedTime_integral

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Coverage

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Coverage.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Coverage.casesOn

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Coverage.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Coverage.ctorIdx

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Coverage.empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Coverage.empty

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Coverage.empty.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Coverage.empty.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Coverage.fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Coverage.fraction

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Coverage.fraction.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Coverage.fraction.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Coverage.fraction_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Coverage.fraction_nonnegative

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Coverage.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Coverage.full

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Coverage.full.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Coverage.full.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Coverage.le_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Coverage.le_original

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Coverage.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Coverage.mk

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Coverage.mk.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Coverage.mk.congr_simp

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Coverage.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Coverage.mk.inj

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Coverage.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Coverage.mk.injEq

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Coverage.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Coverage.mk.noConfusion

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Coverage.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Coverage.mk.sizeOf_spec

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Coverage.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Coverage.noConfusion

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Coverage.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Coverage.noConfusionType

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Coverage.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Coverage.rec

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Coverage.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Coverage.recOn

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Coverage.retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Coverage.retained

/-- info: 'Navier.Semantics.FreeSurfaceCamera.Coverage.retained_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.Coverage.retained_finite

/-- info: 'Navier.Semantics.FreeSurfaceCamera.E1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.E1

/-- info: 'Navier.Semantics.FreeSurfaceCamera.E1.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.E1.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceCamera.E1_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.E1_nonnegative

/-- info: 'Navier.Semantics.FreeSurfaceCamera.E1_original_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.E1_original_representative

/-- info: 'Navier.Semantics.FreeSurfaceCamera.E1_sq_le_retained_E2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.E1_sq_le_retained_E2

/-- info: 'Navier.Semantics.FreeSurfaceCamera.E2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.E2

/-- info: 'Navier.Semantics.FreeSurfaceCamera.E2.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.E2.congr_simp

/-- info: 'Navier.Semantics.FreeSurfaceCamera.E2.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.E2.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceCamera.E2_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.E2_nonnegative

/-- info: 'Navier.Semantics.FreeSurfaceCamera.E2_original_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.E2_original_representative

/-- info: 'Navier.Semantics.FreeSurfaceCamera.E2_weighted_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.E2_weighted_time

/-- info: 'Navier.Semantics.FreeSurfaceCamera.actual_finite_sample_converges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.actual_finite_sample_converges

/-- info: 'Navier.Semantics.FreeSurfaceCamera.clip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.clip

/-- info: 'Navier.Semantics.FreeSurfaceCamera.clip.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.clip.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceCamera.clip_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.clip_continuous

/-- info: 'Navier.Semantics.FreeSurfaceCamera.clip_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.clip_eq

/-- info: 'Navier.Semantics.FreeSurfaceCamera.clip_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.clip_inside

/-- info: 'Navier.Semantics.FreeSurfaceCamera.clippedTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.clippedTrace

/-- info: 'Navier.Semantics.FreeSurfaceCamera.clippedTrace.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.clippedTrace.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceCamera.clippedTrace_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.clippedTrace_continuous

/-- info: 'Navier.Semantics.FreeSurfaceCamera.clippedTrace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.clippedTrace_eq

/-- info: 'Navier.Semantics.FreeSurfaceCamera.clipped_heads_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.clipped_heads_uniform

/-- info: 'Navier.Semantics.FreeSurfaceCamera.finiteField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.finiteField

/-- info: 'Navier.Semantics.FreeSurfaceCamera.finiteField.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.finiteField.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceCamera.finiteField_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.finiteField_memLp

/-- info: 'Navier.Semantics.FreeSurfaceCamera.finiteGradient_joint_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.finiteGradient_joint_continuous

/-- info: 'Navier.Semantics.FreeSurfaceCamera.finiteGradient_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.finiteGradient_sub

/-- info: 'Navier.Semantics.FreeSurfaceCamera.finiteProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.finiteProduct

/-- info: 'Navier.Semantics.FreeSurfaceCamera.finiteProduct.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.finiteProduct.congr_simp

/-- info: 'Navier.Semantics.FreeSurfaceCamera.finiteProduct.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.finiteProduct.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceCamera.finiteProduct_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.finiteProduct_difference

/-- info: 'Navier.Semantics.FreeSurfaceCamera.finiteProduct_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.finiteProduct_energy_bound

/-- info: 'Navier.Semantics.FreeSurfaceCamera.finiteProduct_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.finiteProduct_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceCamera.finiteProduct_sub_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.finiteProduct_sub_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceCamera.finiteSample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.finiteSample

/-- info: 'Navier.Semantics.FreeSurfaceCamera.finiteSample_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.finiteSample_eq

/-- info: 'Navier.Semantics.FreeSurfaceCamera.finite_product_converges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.finite_product_converges

/-- info: 'Navier.Semantics.FreeSurfaceCamera.finite_sample_converges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.finite_sample_converges

/-- info: 'Navier.Semantics.FreeSurfaceCamera.integral_norm_sq_toLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.integral_norm_sq_toLp

/-- info: 'Navier.Semantics.FreeSurfaceCamera.l2_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.l2_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceCamera.norm_squared_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.norm_squared_integrable

/-- info: 'Navier.Semantics.FreeSurfaceCamera.physical_area_noAtoms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.physical_area_noAtoms

/-- info: 'Navier.Semantics.FreeSurfaceCamera.productSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.productSlope

/-- info: 'Navier.Semantics.FreeSurfaceCamera.productSlope_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.productSlope_difference

/-- info: 'Navier.Semantics.FreeSurfaceCamera.productSlope_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.productSlope_energy_bound

/-- info: 'Navier.Semantics.FreeSurfaceCamera.productSlope_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.productSlope_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceCamera.productSlope_representative_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.productSlope_representative_independent

/-- info: 'Navier.Semantics.FreeSurfaceCamera.productSlope_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.productSlope_sections

/-- info: 'Navier.Semantics.FreeSurfaceCamera.product_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.product_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceCamera.pullback_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.pullback_ae

/-- info: 'Navier.Semantics.FreeSurfaceCamera.rawFinite_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.rawFinite_memLp

/-- info: 'Navier.Semantics.FreeSurfaceCamera.representative_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.representative_memLp

/-- info: 'Navier.Semantics.FreeSurfaceCamera.restrictL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.restrictL2

/-- info: 'Navier.Semantics.FreeSurfaceCamera.restrictL2_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.restrictL2_ae

/-- info: 'Navier.Semantics.FreeSurfaceCamera.restrictL2_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.restrictL2_norm

/-- info: 'Navier.Semantics.FreeSurfaceCamera.restrictL2_norm_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.restrictL2_norm_of_eq

/-- info: 'Navier.Semantics.FreeSurfaceCamera.restrictL2_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.restrictL2_self

/-- info: 'Navier.Semantics.FreeSurfaceCamera.restrictL2_toLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.restrictL2_toLp

/-- info: 'Navier.Semantics.FreeSurfaceCamera.sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.sample

/-- info: 'Navier.Semantics.FreeSurfaceCamera.sampleSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.sampleSlope

/-- info: 'Navier.Semantics.FreeSurfaceCamera.sampleSlope.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.sampleSlope.congr_simp

/-- info: 'Navier.Semantics.FreeSurfaceCamera.sampleSlope_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.sampleSlope_difference

/-- info: 'Navier.Semantics.FreeSurfaceCamera.sampleSlope_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.sampleSlope_energy_bound

/-- info: 'Navier.Semantics.FreeSurfaceCamera.sampleSlope_representative_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.sampleSlope_representative_independent

/-- info: 'Navier.Semantics.FreeSurfaceCamera.sampleSlope_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.sampleSlope_restrict

/-- info: 'Navier.Semantics.FreeSurfaceCamera.sample_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.sample_ae

/-- info: 'Navier.Semantics.FreeSurfaceCamera.sample_full_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.sample_full_norm

/-- info: 'Navier.Semantics.FreeSurfaceCamera.sample_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.sample_norm

/-- info: 'Navier.Semantics.FreeSurfaceCamera.sample_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.sample_restrict

/-- info: 'Navier.Semantics.FreeSurfaceCamera.sample_toLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.sample_toLp

/-- info: 'Navier.Semantics.FreeSurfaceCamera.spatial_atom_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.spatial_atom_zero

/-- info: 'Navier.Semantics.FreeSurfaceCamera.truncate_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.truncate_continuous

/-- info: 'Navier.Semantics.FreeSurfaceCamera.truncate_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCamera.truncate_norm_le

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.actual_solution_finite_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.actual_solution_finite_completion

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.atomic_initial_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.atomic_initial_sample

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.atomic_time_exact_E2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.atomic_time_exact_E2

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.atomic_time_weighted_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.atomic_time_weighted_comparison

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.gradient_signed_mean_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.gradient_signed_mean_zero

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.halfCoverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.halfCoverage

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.halfCoverage.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.halfCoverage.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.half_coverage_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.half_coverage_errors

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.half_original_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.half_original_mass

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.null_spatial_changes_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.null_spatial_changes_independent

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.oneTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.oneTime

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.oneTime.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.oneTime.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.productCamera' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.productCamera

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.productCamera.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.productCamera.congr_simp

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.productCamera.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.productCamera.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.productCamera_exact_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.productCamera_exact_density

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.productCamera_marginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.productCamera_marginal

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.productCamera_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.productCamera_mass

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.productCamera_weightedTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.productCamera_weightedTime

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.signed_cancellation_strong_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.signed_cancellation_strong_error

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.singleSine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.singleSine

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.singleSine.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.singleSine.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.singleSine_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.singleSine_slope

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.singleSine_strong_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.singleSine_strong_error

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.spatial_point_sampling_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.spatial_point_sampling_rejected

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.twoTimes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.twoTimes

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.twoTimes.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.twoTimes.congr_simp

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.twoTimes.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.twoTimes.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.two_atomic_times_weighted_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.two_atomic_times_weighted_comparison

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.unitSine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.unitSine

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.unitSine.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.unitSine.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceCameraRegressions.zero_coverage_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceCameraRegressions.zero_coverage_errors

#audit_free_surface_camera_energy

end Navier.Semantics.FreeSurfaceCameraEnergyAudit

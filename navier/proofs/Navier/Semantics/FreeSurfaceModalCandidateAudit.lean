import Lean
import Navier.Semantics.FreeSurfaceModalCandidateRegressions

/-! Complete type, value and opaque-body audit of the owned modal source bridge. -/

namespace Navier.Semantics.FreeSurfaceModalCandidateAudit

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

syntax "#audit_free_surface_modal_candidate" : command

elab_rules : command
  | `(#audit_free_surface_modal_candidate) => do
    let env ← getEnv
    let modules : List String := [
      "Navier.Semantics.FreeSurfaceModalCandidateLift",
      "Navier.Semantics.FreeSurfaceModalCandidateResidual",
      "Navier.Semantics.FreeSurfaceModalCandidateStability",
      "Navier.Semantics.FreeSurfaceModalCandidateBounds",
      "Navier.Semantics.FreeSurfaceModalCandidateUnit",
      "Navier.Semantics.FreeSurfaceModalCandidateComparison",
      "Navier.Semantics.FreeSurfaceModalCandidatePrefix",
      "Navier.Semantics.FreeSurfaceModalCandidatePhysical",
      "Navier.Semantics.FreeSurfaceModalCandidateReference",
      "Navier.Semantics.FreeSurfaceModalCandidateActions",
      "Navier.Semantics.FreeSurfaceModalCandidateFixtures",
      "Navier.Semantics.FreeSurfaceModalCandidateRegressions"]
    let sourceRoots : List Name := []
    let contacts : List Name := [
      `Navier.FreeSurface.ObservationExecution.transcript_view,
      `Navier.FreeSurface.ObservationExecution.transcript_execution,
      `Navier.FreeSurface.ObservationExecution.advance_refusal,
      `Navier.FreeSurface.Success.step_total,
      `Navier.FreeSurface.Observation.advance_success,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.advance,
      `NavierFreeSurfaceSource.free_surface.commit.Producer.advance,
      `NavierFreeSurfaceSource.free_surface.evolution.Producer.candidate,
      `Navier.Semantics.FreeSurfaceSourceJoin.consecutive_raw_fields,
      `Navier.Semantics.FreeSurfaceModalCandidateLift.candidateState,
      `Navier.Semantics.FreeSurfaceModalCandidateLift.candidateForm,
      `Navier.Semantics.FreeSurfaceModalCandidateLift.candidateRate,
      `Navier.Semantics.FreeSurfaceModalCandidateResidual.reconstruction_balance,
      `Navier.Semantics.FreeSurfaceModalCandidateResidual.residual,
      `Navier.Semantics.FreeSurfaceModalCandidateBounds.residual_bound,
      `Navier.Semantics.FreeSurfaceModalCandidateBounds.residual_squared_integral,
      `Navier.Semantics.FreeSurfaceModalCandidateBounds.kinematic_bound,
      `Navier.Semantics.FreeSurfaceModalCandidateBounds.massDual_bound,
      `Navier.Semantics.FreeSurfaceModalCandidateComparison.cell_conservative_comparison,
      `Navier.Semantics.FreeSurfaceModalCandidateComparison.cell_comparison,
      `Navier.Semantics.FreeSurfaceModalCandidateComparison.reference_subtraction,
      `Navier.Semantics.FreeSurfaceModalCandidateStability.weak_stability,
      `Navier.Semantics.FreeSurfaceModalCandidatePrefix.adjacent_join,
      `Navier.Semantics.FreeSurfaceModalCandidatePrefix.jump_bound,
      `Navier.Semantics.FreeSurfaceModalCandidatePrefix.prefix_pre_bound,
      `Navier.Semantics.FreeSurfaceModalCandidatePhysical.physical_gradient_error,
      `Navier.Semantics.FreeSurfacePhysicalFourier.gradient,
      `Navier.Semantics.FreeSurfaceHorizontalRealization.height_hasDerivAt]
    let constructedContacts := contacts ++ [
      `Navier.Semantics.FreeSurfaceModalCandidatePhysical.transcript_modal_comparison,
      `Navier.Semantics.FreeSurfaceModalCandidateReference.singleton_reference_exists,
      `Navier.Semantics.FreeSurfaceModalCandidateReference.cell_reference_exists,
      `Navier.Semantics.FreeSurfaceModeTractionContinuous.physical_traction_solution_exists_unique]
    let composed : List (Name × List Name) := [
      (`Navier.Semantics.FreeSurfaceModalCandidatePhysical.transcript_modal_comparison, contacts),
      (`Navier.Semantics.FreeSurfaceModalCandidateRegressions.actual_mixed_constructed_reference, constructedContacts)]
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    let owned := (env.constants.toList.filterMap fun (constantName, _) => do
      let index ← env.getModuleIdxFor? constantName
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some constantName else none).mergeSort
        (fun a b => a.toString ≤ b.toString)
    unless !owned.isEmpty do throwError "empty modal candidate audit"
    for moduleName in modules do
      unless owned.any (fun constantName => match env.getModuleIdxFor? constantName with
        | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "owned module absent {moduleName}"
    for root in sourceRoots do
      unless owned.contains root do throwError "source root outside owned inventory {root}"
    let guards := owned.filter (fun constantName => !constantName.isInternal)
    let allOwned ← match reachable env owned with
      | .ok names => pure names
      | .error error => throwError error
    let mut graph : Std.HashMap Name (List Name) := {}
    for constantName in allOwned.toList do
      let some info := env.find? constantName | throwError "missing graph dependency {constantName}"
      graph := graph.insert constantName (typeValue info).toList
    for (root, contacts) in composed do
      unless !contacts.isEmpty do throwError "empty physical source-contact requirement {root}"
      let all ← match reachableCached graph [root] with
        | .ok names => pure names
        | .error error => throwError error
      for contact in contacts do
        unless all.contains contact do throwError "public theorem {root} misses contact {contact}"
    let mut inventory : Array Json := #[]
    for constantName in owned do
      let some info := env.find? constantName | throwError "missing owned declaration {constantName}"
      unless !info.isUnsafe && !info.isPartial do throwError "unsafe or partial owned declaration {constantName}"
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
        ("is_partial", toJson info.isPartial), ("value_available", toJson value.isSome)])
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
      if sourceRoots.contains root && !isDefinition then throwError "not an emitted definition {root}"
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
      ("status", toJson "strict-free-surface-modal-candidate-type-and-value-dependencies"),
      ("checks_type_and_value_dependencies", toJson true),
      ("guard_roots", toJson (guards.map Name.toString)), ("owned_modules", toJson modules),
      ("owned_declarations", Json.arr inventory), ("opaque_dependencies", Json.arr opaques),
      ("roots", Json.arr rows),
      ("union_transitive_type_and_value_constants", toJson (allOwned.toList.map Name.toString)),
      ("actual_import_modules", toJson (env.header.moduleNames.toList.map Name.toString |>.mergeSort (· ≤ ·))),
      ("composed_root_reachability", toJson (composed.map fun (root, required) => Json.mkObj [
        ("root", toJson root.toString), ("required_contacts", toJson (required.map Name.toString))]))]
    if let some destination ← liftIO (IO.getEnv "NAVIER_MODAL_CANDIDATE_AUDIT") then
      let file := System.FilePath.mk destination
      unless file.isAbsolute do throwError "dependency report must be absolute"
      if ← liftIO file.pathExists then throwError "dependency report already exists"
      liftIO (IO.FS.writeFile file report.compress)

#audit_free_surface_modal_candidate

end Navier.Semantics.FreeSurfaceModalCandidateAudit

/-- info: 'Navier.FreeSurface.Success.swap.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.Success.swap.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateActions.longitudinalData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateActions.longitudinalData

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateActions.longitudinalData.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateActions.longitudinalData.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateActions.massAction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateActions.massAction

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateActions.massAction_difference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateActions.massAction_difference

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateActions.massAction_realized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateActions.massAction_realized

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateActions.strainAction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateActions.strainAction

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateActions.strainAction_difference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateActions.strainAction_difference

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateActions.strainAction_realized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateActions.strainAction_realized

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.K_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.K_contract

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.chartLift_mass_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.chartLift_mass_norm

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.chartLift_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.chartLift_norm

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.chartScalar_form_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.chartScalar_form_bound

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.chartScalar_mass_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.chartScalar_mass_bound

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.curvatureMoment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.curvatureMoment

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.curvatureMoment_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.curvatureMoment_norm

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.curvatureSize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.curvatureSize

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.curvatureSize.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.curvatureSize.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.curvatureSize_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.curvatureSize_eq

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.inclusionCap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.inclusionCap

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.inclusionCap_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.inclusionCap_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.inclusion_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.inclusion_bound

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.kinematicCap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.kinematicCap

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.kinematicCap.congr_simp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.kinematicCap.congr_simp

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.kinematicCap.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.kinematicCap.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.kinematic_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.kinematic_bound

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.massDual_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.massDual_bound

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.massMap_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.massMap_upper

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.massUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.massUpper

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.massUpper.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.massUpper.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.massUpper_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.massUpper_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.normalLoad_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.normalLoad_bound

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.primitiveData_contract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.primitiveData_contract

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.qCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.qCap

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.qCap.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.qCap.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.qCap_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.qCap_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.q_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.q_bound

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.residualCap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.residualCap

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.residualCap.congr_simp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.residualCap.congr_simp

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.residualCap.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.residualCap.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.residualCap_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.residualCap_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.residual_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.residual_bound

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.residual_squared_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.residual_squared_integral

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.scalarInclusion_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.scalarInclusion_bound

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.shapeFormCap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.shapeFormCap

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.shapeFormCap.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.shapeFormCap.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.shapeFormCap_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.shapeFormCap_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.shapeMassCap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.shapeMassCap

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.shapeMassCap_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.shapeMassCap_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.strainUpper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.strainUpper

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.strainUpper.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.strainUpper.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.targetCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.targetCap

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.targetCap_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.targetCap_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.targetQ_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.targetQ_affine

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.targetQ_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.targetQ_bound

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.traceCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.traceCap

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateBounds.traceCap.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateBounds.traceCap.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateComparison.announced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateComparison.announced

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateComparison.announced.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateComparison.announced.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateComparison.announced_memLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateComparison.announced_memLp

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateComparison.candidate_weak_time_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateComparison.candidate_weak_time_derivative

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateComparison.cell_comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateComparison.cell_comparison

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateComparison.cell_conservative_comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateComparison.cell_conservative_comparison

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateComparison.classical_weak_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateComparison.classical_weak_identity

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateComparison.combinedResidual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateComparison.combinedResidual

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateComparison.combinedResidual.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateComparison.combinedResidual.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateComparison.combined_integral_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateComparison.combined_integral_bound

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateComparison.kinematic_integral_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateComparison.kinematic_integral_bound

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateComparison.loadCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateComparison.loadCharge

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateComparison.loadCharge.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateComparison.loadCharge.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateComparison.loadCharge_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateComparison.loadCharge_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateComparison.loadDefect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateComparison.loadDefect

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateComparison.loadDefect.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateComparison.loadDefect.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateComparison.norm_add_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateComparison.norm_add_sq_le

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateComparison.reference_subtraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateComparison.reference_subtraction

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.rampInitial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.rampInitial

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.rampInitial.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.rampInitial.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.rampOwner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.rampOwner

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.rampOwner.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.rampOwner.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.rampPacket' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.rampPacket

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.rampPacket.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.rampPacket.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.rampPayload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.rampPayload

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.rampPayload.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.rampPayload.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.ramp_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.ramp_actual

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.ramp_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.ramp_admitted

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.ramp_byte' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.ramp_byte

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.ramp_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.ramp_end

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.ramp_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.ramp_invariant

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.ramp_legal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.ramp_legal

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.ramp_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.ramp_start

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.ramp_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.ramp_swap

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryForce' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryForce

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryForce.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryForce.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryHeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryHeight

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryHeight.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryHeight.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryInitial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryInitial

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryInitial.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryInitial.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryOwner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryOwner

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryOwner.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryOwner.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryPacket' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryPacket

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryPacket.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryPacket.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryPayload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryPayload

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryPayload.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryPayload.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryReconstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryReconstruction

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryReconstruction.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryReconstruction.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationary_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationary_actual

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationary_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationary_admitted

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationary_amplitude' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationary_amplitude

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationary_byte' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationary_byte

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationary_end' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationary_end

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationary_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationary_invariant

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationary_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationary_start

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.tinyForce' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.tinyForce

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.tinyForce.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.tinyForce.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateFixtures.zero_initial_rounding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateFixtures.zero_initial_rounding

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateLift.candidateForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateLift.candidateForm

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateLift.candidateForm.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateLift.candidateForm.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateLift.candidateForm_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateLift.candidateForm_continuous

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateLift.candidateForm_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateLift.candidateForm_deriv

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateLift.candidateForm_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateLift.candidateForm_unit

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateLift.candidateRate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateLift.candidateRate

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateLift.candidateRate.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateLift.candidateRate.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateLift.candidateState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateLift.candidateState

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateLift.candidateState.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateLift.candidateState.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateLift.candidateState_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateLift.candidateState_continuous

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateLift.candidateState_encode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateLift.candidateState_encode

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateLift.candidateState_physicalHeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateLift.candidateState_physicalHeight

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateLift.candidateState_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateLift.candidateState_unit

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateLift.chartLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateLift.chartLift

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateLift.chartLift_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateLift.chartLift_apply

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateLift.chartLift_normalTrace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateLift.chartLift_normalTrace

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateLift.chartLift_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateLift.chartLift_unit

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateLift.chartScalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateLift.chartScalar

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateLift.chartScalar.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateLift.chartScalar.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateLift.continuous_memLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateLift.continuous_memLp

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePhysical.gradient_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePhysical.gradient_bound

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePhysical.gradient_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePhysical.gradient_derivative

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePhysical.gradient_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePhysical.gradient_norm

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePhysical.gradient_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePhysical.gradient_sub

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePhysical.physicalHeight_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePhysical.physicalHeight_bound

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePhysical.physical_gradient_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePhysical.physical_gradient_error

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePhysical.prefixCandidate_physicalHeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePhysical.prefixCandidate_physicalHeight

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePhysical.prefix_slope_post_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePhysical.prefix_slope_post_bound

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePhysical.prefix_slope_pre_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePhysical.prefix_slope_pre_bound

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePhysical.slopeFactor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePhysical.slopeFactor

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePhysical.slopeFactor_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePhysical.slopeFactor_pos

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePhysical.transcript_modal_comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePhysical.transcript_modal_comparison

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePhysical.transport_physicalHeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePhysical.transport_physicalHeight

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.CompatiblePrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.CompatiblePrefix

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.CompatiblePrefix.casesOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.CompatiblePrefix.casesOn

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.CompatiblePrefix.continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.CompatiblePrefix.continuous

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.CompatiblePrefix.load_memLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.CompatiblePrefix.load_memLp

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.CompatiblePrefix.mk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.CompatiblePrefix.mk

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.CompatiblePrefix.rec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.CompatiblePrefix.rec

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.CompatiblePrefix.recOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.CompatiblePrefix.recOn

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.CompatiblePrefix.reference_memLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.CompatiblePrefix.reference_memLp

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.CompatiblePrefix.represents' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.CompatiblePrefix.represents

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.CompatiblePrefix.weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.CompatiblePrefix.weak

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.accumulated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.accumulated

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.accumulated.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.accumulated.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.accumulated_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.accumulated_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.accumulated_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.accumulated_succ

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.accumulated_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.accumulated_zero

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.adjacent_join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.adjacent_join

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.boundaryState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.boundaryState

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.boundaryState.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.boundaryState.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.candidate_end' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.candidate_end

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.candidate_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.candidate_start

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.cell_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.cell_post

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.cell_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.cell_pre

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.cell_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.cell_subset

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.encodeState_difference_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.encodeState_difference_norm

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.endpoint_join_of_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.endpoint_join_of_fields

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.energyCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.energyCost

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.energyCost.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.energyCost.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.energyCost_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.energyCost_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.instDecidableEqChart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.instDecidableEqChart

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.jumpCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.jumpCap

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.jumpCap.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.jumpCap.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.jumpCap_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.jumpCap_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.jumpCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.jumpCost

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.jump_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.jump_bound

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.kinematicCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.kinematicCost

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.kinematicCost.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.kinematicCost.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.kinematicCost_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.kinematicCost_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.linearCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.linearCost

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.linearCost.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.linearCost.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.linearCost_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.linearCost_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.prefixBefore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.prefixBefore

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.prefixCandidate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.prefixCandidate

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.prefixCandidate.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.prefixCandidate.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.prefix_jump_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.prefix_jump_bound

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.prefix_post_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.prefix_post_bound

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.prefix_pre_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.prefix_pre_bound

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.radius_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.radius_step

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.same_reference_jump' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.same_reference_jump

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.stateTransport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.stateTransport

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.stateTransport_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.stateTransport_apply

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.stateTransport_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.stateTransport_trans

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.transport

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.transport.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.transport.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateReference.cell_reference_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateReference.cell_reference_exists

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateReference.displacedLoad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateReference.displacedLoad

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateReference.displacedLoad.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateReference.displacedLoad.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateReference.displacedLoad_defect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateReference.displacedLoad_defect

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateReference.displacedLoad_memLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateReference.displacedLoad_memLp

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateReference.singleton_reference_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateReference.singleton_reference_exists

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateReference.singleton_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateReference.singleton_transport

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.actual_affine_and_swapped_phases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.actual_affine_and_swapped_phases

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.actual_mixed_constructed_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.actual_mixed_constructed_reference

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.axis_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.axis_unit

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.both_unit_identifications' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.both_unit_identifications

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.diagonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.diagonal

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.diagonal.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.diagonal.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.diagonal_mass_change' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.diagonal_mass_change

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.diagonal_residual_is_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.diagonal_residual_is_small

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.diagonal_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.diagonal_square

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.diagonal_stationary_mismatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.diagonal_stationary_mismatch

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.diagonal_strain_change' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.diagonal_strain_change

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.jumpTrace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.jumpTrace

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.jumpTrace.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.jumpTrace.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.jumpTrace_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.jumpTrace_formula

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.normal_testPhase_nonzero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.normal_testPhase_nonzero

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationaryParameters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationaryParameters

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationaryPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationaryPoint

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationary_actual_nonunit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationary_actual_nonunit

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationary_comparison_useful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationary_comparison_useful

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationary_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationary_decode

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationary_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationary_fields

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationary_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationary_height

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationary_height_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationary_height_norm

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationary_kappa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationary_kappa

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationary_kinematic_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationary_kinematic_cap

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationary_primary_residual_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationary_primary_residual_zero

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationary_q' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationary_q

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationary_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationary_rate

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationary_residual_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationary_residual_cap

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationary_target_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.stationary_target_cap

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.testPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.testPhase

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateRegressions.testPhase.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateRegressions.testPhase.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateResidual.kinematic_defect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateResidual.kinematic_defect

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateResidual.massDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateResidual.massDual

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateResidual.massDual.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateResidual.massDual.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateResidual.massDual_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateResidual.massDual_apply

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateResidual.reconstruction_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateResidual.reconstruction_balance

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateResidual.residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateResidual.residual

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateResidual.residual.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateResidual.residual.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateResidual.residual_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateResidual.residual_apply

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateResidual.residual_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateResidual.residual_continuous

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateResidual.restoringGap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateResidual.restoringGap

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateResidual.restoringGap.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateResidual.restoringGap.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateResidual.restoringGap_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateResidual.restoringGap_eq

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateResidual.stationary_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateResidual.stationary_residual

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateResidual.targetQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateResidual.targetQ

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateResidual.targetQ.congr_simp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateResidual.targetQ.congr_simp

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateResidual.targetQ.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateResidual.targetQ.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateResidual.targetQ_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateResidual.targetQ_continuous

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateResidual.targetQ_primary_difference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateResidual.targetQ_primary_difference

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateStability.coupledDerivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateStability.coupledDerivative

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateStability.coupledDerivative.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateStability.coupledDerivative.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateStability.coupledDerivative_memL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateStability.coupledDerivative_memL2

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateStability.coupledDerivative_pairing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateStability.coupledDerivative_pairing

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateStability.coupledDerivative_pairing_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateStability.coupledDerivative_pairing_bound

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateStability.weak_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateStability.weak_stability

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateUnit.candidateRate_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateUnit.candidateRate_unit

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateUnit.formPivot_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateUnit.formPivot_unit

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateUnit.normalLoad_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateUnit.normalLoad_unit

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateUnit.residual_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateUnit.residual_unit

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidateUnit.residual_unit_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidateUnit.residual_unit_norm

/-- info: 'Navier.Semantics.FreeSurfaceModeFamily.waveNumber.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeFamily.waveNumber.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModeIndex.yAxis.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeIndex.yAxis.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModeStateSpace.unitFormDualPullback.congr_simp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeStateSpace.unitFormDualPullback.congr_simp

/-- info: 'Navier.Semantics.FreeSurfaceModeTraction.normalVelocityTrace.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTraction.normalVelocityTrace.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionContinuous.physicalLoad.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModeTractionContinuous.physicalLoad.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceSourceDual.actualPhysicalPoint.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceSourceDual.actualPhysicalPoint.eq_1

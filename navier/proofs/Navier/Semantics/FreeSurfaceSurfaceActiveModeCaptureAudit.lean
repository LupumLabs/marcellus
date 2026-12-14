import Lean.Util.CollectAxioms
import Navier.Semantics.FreeSurfaceSurfaceActiveModeCaptureRegressions

/-! Exact owned declaration/body/safety/axiom census for the four new modal-contact
mathematical modules. Imported providers retain their independently recorded scope. -/

namespace Navier.Semantics.FreeSurfaceSurfaceActiveModeCaptureAudit

open Lean Elab Command

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

run_cmd do
  let env ← getEnv
  let modules := ["Navier.Semantics.FreeSurfaceSurfaceActiveModeBridgePolynomial", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCaptureRegressions"]
  let owned := env.constants.toList.filterMap fun (declName, constInfo) => do
    let index ← env.getModuleIdxFor? declName
    if modules.contains env.header.moduleNames[index.toNat]!.toString then some (declName, constInfo) else none
  for moduleName in modules do
    unless owned.any (fun (declName, _) => match env.getModuleIdxFor? declName with
      | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
      | none => false) do throwError "modal-contact module absent: {moduleName}"
  let publicNames := owned.filterMap fun (declName, _) =>
    if !declName.isInternal && modules.contains declName.getPrefix.toString then some declName.toString else none
  let expected := ["Navier.Semantics.FreeSurfaceSurfaceActiveModeBridgePolynomial.monomial", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridgePolynomial.monomial_coe", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridgePolynomial.monomial_zero", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridgePolynomial.primitive_zero_class", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridgePolynomial.primitive_monomial", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridgePolynomial.K_monomial", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridgePolynomial.trace_monomial", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridgePolynomial.inner_monomial", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.diagonal", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.frequency", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.diagonal_waveNumber_sq", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.diagonal_waveNumber_four", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.frequency_waveNumber_sq", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.normalization", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.normalization_sq", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.sqrt_mul_normalization", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.cosine", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.sine", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.cosine_one", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.cosine_norm_sq", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.curvature", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.shearSlope", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.shearSlope_coefficients", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.rawData", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.rawVelocity", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.modalVelocity", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.kineticVelocity", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.kineticVelocity_coordinates", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.verticalValue_kineticVelocity", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.curvature_primitive", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.curvature_double_primitive", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.shear_primitive", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.vertical_phase", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.normal_trace", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.heightPhase", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.modalForm", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.modalForm_velocity", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.modalForm_physicalHeight", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.modalForm_state", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.height_cosine", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.height_sine", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.rotate_cosine", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.slopePhase", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.transversePhase", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.verticalPhase", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.slopePhase_eq", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.transversePhase_eq", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.slopePhase_ae", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.transversePhase_ae", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.modalField", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.modalField_formula", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.cartesian_velocity", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.cartesian_height", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.raw_inclusion_coordinates", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.kinetic_inner", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.velocity_inner", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.modal_mass", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.modal_stiffness", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.modalVelocityLinear", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.modalVelocityCLM", "Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.modalVelocityCLM_apply", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.JointH", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.embedded", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.embedded_inner", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.normalForce", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.projectedCoefficients", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.projectedForce", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.normalResidual", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.inner_cosine", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.normalForce_inner", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.projectedCoefficients_rates", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.projectedForce_inner", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.normalResidual_orthogonal", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.projectedForce_orthogonal", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.normalResidual_load", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.projectedForce_norm_sq", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.normalForce_norm_sq_le", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.normalResidual_norm_sq_le", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.raw_unit_capture", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.raw_unit_normal_bound", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.raw_unit_residual_bound", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.raw_unit_full_mass_orthogonality", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.inner_sine", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.transverse_trace", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.shearPhase", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.normalVelocity_trace", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.physical_modal_work", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.physical_modal_restoring", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.physical_state_energy", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.heightPhaseLinear", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.modalFormLinear", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.modalFormCLM", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.modalFormCLM_apply", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.projected_curvature", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.projected_shearSlope", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.projectedForce_mode_norm_sq", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.normalForce_mode_inner", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.normalResidual_mode_orthogonal", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.normalResidual_mode_norm_sq_le", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.raw_unit_mode_residual_bounds", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCaptureRegressions.basis", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCaptureRegressions.raw_cosine_normalization", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCaptureRegressions.D_E_coupling", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCaptureRegressions.diagonalOnly", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCaptureRegressions.diagonal_only_fails_projection", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCaptureRegressions.actual_full_mass_rates", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCaptureRegressions.both_normal_directions_nonzero", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCaptureRegressions.signed_nonunit_load", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCaptureRegressions.opposite_raw_force_changes_D_sign", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCaptureRegressions.zero_load_control", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCaptureRegressions.sine_cosine_orthogonal", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCaptureRegressions.sine_force_no_cosine_capture", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCaptureRegressions.normal_projection_transverse_data_zero", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCaptureRegressions.nonunit_original_kinetic_bound", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCaptureRegressions.retained_initial_height", "Navier.Semantics.FreeSurfaceSurfaceActiveModeCaptureRegressions.retained_shear_work"]
  unless publicNames.length == expected.length && expected.all publicNames.contains do
    throwError "modal-contact public inventory changed: {publicNames}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut rows : Array Json := #[]
  for (declName, constInfo) in owned do
    if constInfo.isUnsafe || constInfo.isPartial then throwError "unsafe or partial modal-contact declaration: {declName}"
    match constInfo with
    | .axiomInfo _ => throwError "new axiom in modal-contact module: {declName}"
    | _ => pure ()
    unless (constInfo.value? (allowOpaque := true)).isSome do throwError "body unavailable: {declName}"
    let axioms ← Lean.collectAxioms declName
    for axiomName in axioms do
      unless allowed.contains axiomName do throwError "unapproved axiom {axiomName} reachable from {declName}"
    let statement ← liftTermElabM <| withOptions (fun options =>
      ((options.setBool `pp.fullNames true).setBool `pp.universes true).setBool `pp.proofs false)
      (Meta.ppExpr constInfo.type)
    rows := rows.push (Json.mkObj [
      ("name", toJson declName.toString), ("statement", toJson statement.pretty),
      ("is_unsafe", toJson constInfo.isUnsafe), ("is_partial", toJson constInfo.isPartial),
      ("body_available", toJson true), ("axioms", toJson (axioms.toList.map Name.toString))])
  let mut imports : Array Json := #[]
  for moduleName in env.header.moduleNames do
    let file ← liftIO (Lean.findOLean moduleName)
    imports := imports.push (Json.mkObj [
      ("module", toJson moduleName.toString), ("lookup", toJson file.toString)])
  let report := Json.mkObj [
    ("status", toJson "pass"), ("scope", toJson "four new mathematical surface-active modal-contact modules only"),
    ("modules", toJson modules), ("owned_count", toJson owned.length),
    ("public_names", toJson publicNames), ("owned", Json.arr rows),
    ("allowed_axioms", toJson (allowed.map Name.toString)), ("imports", Json.arr imports)]
  if let some destination ← liftIO (IO.getEnv "NAVIER_SURFACE_ACTIVE_MODE_AUDIT") then
    let file := System.FilePath.mk destination
    unless file.isAbsolute do throwError "modal-contact audit path must be absolute"
    if ← liftIO file.pathExists then throwError "modal-contact audit path already exists"
    liftIO (IO.FS.writeFile file (report.pretty ++ "\n"))

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveModeBridgePolynomial.K_monomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveModeBridgePolynomial.K_monomial

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.cartesian_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.cartesian_velocity

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.cartesian_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.cartesian_height

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.modal_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.modal_mass

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.modal_stiffness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.modal_stiffness

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.normal_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge.normal_trace

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.normalResidual_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.normalResidual_orthogonal

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.normalResidual_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.normalResidual_load

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.raw_unit_capture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.raw_unit_capture

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.raw_unit_residual_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.raw_unit_residual_bound

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.normalResidual_mode_norm_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.normalResidual_mode_norm_sq_le

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.physical_modal_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.physical_modal_work

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.physical_state_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture.physical_state_energy

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveModeCaptureRegressions.diagonal_only_fails_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveModeCaptureRegressions.diagonal_only_fails_projection

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveModeCaptureRegressions.retained_initial_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveModeCaptureRegressions.retained_initial_height

end Navier.Semantics.FreeSurfaceSurfaceActiveModeCaptureAudit

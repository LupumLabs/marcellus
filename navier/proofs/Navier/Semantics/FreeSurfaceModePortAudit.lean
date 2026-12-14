import Lean.Util.CollectAxioms
import Navier.Semantics.FreeSurfaceModePortCandidate
import Navier.FreeSurface.PiecewiseCharge.WindAllowance
import Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope

/-! Exact owned declaration, body, safety and axiom census for the sharp
kinetic trace, the port stability, port candidate, modal port stability,
modal stored stability, piecewise wind envelope, wind allowance and stored wind
envelope modules. Imported providers retain their independently recorded scope. -/

namespace Navier.Semantics.FreeSurfaceModePortAudit

open Lean Elab Command

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

run_cmd do
  let env ← getEnv
  let modules := ["Navier.Semantics.FreeSurfaceModeSharpTrace",
    "Navier.Semantics.FreeSurfaceModePortStability",
    "Navier.Semantics.FreeSurfaceModePortCandidate",
    "Navier.Semantics.FreeSurfaceModalPortStability",
    "Navier.Semantics.FreeSurfaceModalStoredStability",
    "Navier.FreeSurface.PiecewiseCharge.WindEnvelope",
    "Navier.FreeSurface.PiecewiseCharge.WindAllowance",
    "Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope"]
  let owned := env.constants.toList.filterMap fun (declName, constInfo) => do
    let index ← env.getModuleIdxFor? declName
    if modules.contains env.header.moduleNames[index.toNat]!.toString then some (declName, constInfo) else none
  for moduleName in modules do
    unless owned.any (fun (declName, _) => match env.getModuleIdxFor? declName with
      | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
      | none => false) do throwError "port module absent: {moduleName}"
  let publicNames := owned.filterMap fun (declName, _) =>
    if !declName.isInternal && modules.contains declName.getPrefix.toString then some declName.toString else none
  let expected := ["Navier.Semantics.FreeSurfaceModeSharpTrace.primitive_toLp",
    "Navier.Semantics.FreeSurfaceModeSharpTrace.sinhWeight",
    "Navier.Semantics.FreeSurfaceModeSharpTrace.coshWeight",
    "Navier.Semantics.FreeSurfaceModeSharpTrace.primitive_sinhWeight",
    "Navier.Semantics.FreeSurfaceModeSharpTrace.primitive_coshWeight",
    "Navier.Semantics.FreeSurfaceModeSharpTrace.K_sinhWeight",
    "Navier.Semantics.FreeSurfaceModeSharpTrace.K_coshWeight",
    "Navier.Semantics.FreeSurfaceModeSharpTrace.trace_sinhWeight",
    "Navier.Semantics.FreeSurfaceModeSharpTrace.trace_coshWeight",
    "Navier.Semantics.FreeSurfaceModeSharpTrace.trace_sharp",
    "Navier.Semantics.FreeSurfaceModeSharpTrace.sharpTraceConstant",
    "Navier.Semantics.FreeSurfaceModeSharpTrace.sharpTraceConstant_pos",
    "Navier.Semantics.FreeSurfaceModeSharpTrace.sharpTraceConstant_le",
    "Navier.Semantics.FreeSurfaceModeSharpTrace.normalTrace_sharp_norm_sq_le",
    "Navier.Semantics.FreeSurfaceModePortStability.portRate",
    "Navier.Semantics.FreeSurfaceModePortStability.portRate_nonneg",
    "Navier.Semantics.FreeSurfaceModePortStability.portRate_zero",
    "Navier.Semantics.FreeSurfaceModePortStability.port_quadratic_le",
    "Navier.Semantics.FreeSurfaceModePortStability.portRate_mono_left",
    "Navier.Semantics.FreeSurfaceModePortStability.portRate_anti_right",
    "Navier.Semantics.FreeSurfaceModePortStability.portRate_le_half",
    "Navier.Semantics.FreeSurfaceModePortStability.portRate_le_of_check",
    "Navier.Semantics.FreeSurfaceModePortStability.exp_le_quadratic",
    "Navier.Semantics.FreeSurfaceModePortStability.port_step_of_checks",
    "Navier.Semantics.FreeSurfaceModePortStability.feedbackExponent",
    "Navier.Semantics.FreeSurfaceModePortStability.feedbackExponent_characteristic",
    "Navier.Semantics.FreeSurfaceModePortStability.feedbackExponent_le",
    "Navier.Semantics.FreeSurfaceModePortStability.feedbackExponent_lt",
    "Navier.Semantics.FreeSurfaceModePortStability.scalar_growth_comparison",
    "Navier.Semantics.FreeSurfaceModePortStability.PortBound",
    "Navier.Semantics.FreeSurfaceModePortStability.portLoad",
    "Navier.Semantics.FreeSurfaceModePortStability.portLoad_memL2",
    "Navier.Semantics.FreeSurfaceModePortStability.port_pairing_bound",
    "Navier.Semantics.FreeSurfaceModePortStability.port_forcing_state_bound",
    "Navier.Semantics.FreeSurfaceModePortStability.phaseTurn_orthogonal",
    "Navier.Semantics.FreeSurfaceModePortStability.height_response_norm",
    "Navier.Semantics.FreeSurfaceModePortStability.windNormal",
    "Navier.Semantics.FreeSurfaceModePortStability.windLoad",
    "Navier.Semantics.FreeSurfaceModePortStability.windRate",
    "Navier.Semantics.FreeSurfaceModePortStability.windRate_nonneg",
    "Navier.Semantics.FreeSurfaceModePortStability.windRate_slope",
    "Navier.Semantics.FreeSurfaceModePortStability.windRate_mono",
    "Navier.Semantics.FreeSurfaceModePortStability.windRate_le_of_shifted_check",
    "Navier.Semantics.FreeSurfaceModePortStability.windRate_le_of_check",
    "Navier.Semantics.FreeSurfaceModePortStability.wind_work_le",
    "Navier.Semantics.FreeSurfaceModePortStability.windLoad_portBound",
    "Navier.Semantics.FreeSurfaceModePortStability.wind_state_bound",
    "Navier.Semantics.FreeSurfaceModePortStability.wind_state_bound_deep",
    "Navier.Semantics.FreeSurfaceModePortStability.modalMass",
    "Navier.Semantics.FreeSurfaceModePortStability.modalFrequency",
    "Navier.Semantics.FreeSurfaceModePortStability.modalFrequency_sq",
    "Navier.Semantics.FreeSurfaceModePortStability.windRate_slope_modal",
    "Navier.Semantics.FreeSurfaceModePortStability.wind_state_bound_depth",
    "Navier.Semantics.FreeSurfaceModePortStability.normalKineticInsert_norm_le",
    "Navier.Semantics.FreeSurfaceModePortCandidate.mixed_velocity_pairing_bound",
    "Navier.Semantics.FreeSurfaceModePortCandidate.storage_forcing_state_bound",
    "Navier.Semantics.FreeSurfaceModePortCandidate.defectResidual",
    "Navier.Semantics.FreeSurfaceModePortCandidate.defectResidual_norm_le",
    "Navier.Semantics.FreeSurfaceModePortCandidate.wind_candidate_difference",
    "Navier.Semantics.FreeSurfaceModePortCandidate.wind_candidate_state_bound",
    "Navier.Semantics.FreeSurfaceModePortCandidate.physicalHeight_square",
    "Navier.Semantics.FreeSurfaceModePortCandidate.storedEnergy",
    "Navier.Semantics.FreeSurfaceModePortCandidate.physicalHeight_norm_sq",
    "Navier.Semantics.FreeSurfaceModePortCandidate.storedEnergy_eq",
    "Navier.Semantics.FreeSurfaceModePortCandidate.reactiveFloor",
    "Navier.Semantics.FreeSurfaceModePortCandidate.reactiveCeiling",
    "Navier.Semantics.FreeSurfaceModePortCandidate.reactiveFloor_pos",
    "Navier.Semantics.FreeSurfaceModePortCandidate.storedEnergy_lower",
    "Navier.Semantics.FreeSurfaceModePortCandidate.storedEnergy_upper",
    "Navier.Semantics.FreeSurfaceModePortCandidate.storedRate",
    "Navier.Semantics.FreeSurfaceModePortCandidate.storedRate_nonneg",
    "Navier.Semantics.FreeSurfaceModePortCandidate.reactiveRate",
    "Navier.Semantics.FreeSurfaceModePortCandidate.reactiveRate_nonneg",
    "Navier.Semantics.FreeSurfaceModePortCandidate.storedRate_self",
    "Navier.Semantics.FreeSurfaceModePortCandidate.windLoad_shift",
    "Navier.Semantics.FreeSurfaceModePortCandidate.windLoad_split",
    "Navier.Semantics.FreeSurfaceModePortCandidate.stored_work_le",
    "Navier.Semantics.FreeSurfaceModePortCandidate.slope_work_le",
    "Navier.Semantics.FreeSurfaceModePortCandidate.stored_wind_state_bound",
    "Navier.Semantics.FreeSurfaceModePortCandidate.reactive_wind_state_bound",
    "Navier.Semantics.FreeSurfaceModePortCandidate.stored_wind_candidate_state_bound",
    "Navier.Semantics.FreeSurfaceModePortCandidate.reactive_wind_candidate_state_bound",
    "Navier.Semantics.FreeSurfaceModePortCandidate.stored_wind_candidate_norm_bound",
    "Navier.Semantics.FreeSurfaceModePortCandidate.reactive_wind_candidate_norm_bound",
    "Navier.Semantics.FreeSurfaceModePortCandidate.reactiveRate_anti",
    "Navier.Semantics.FreeSurfaceModePortCandidate.storedRate_le_of_check",
    "Navier.Semantics.FreeSurfaceModePortCandidate.reactiveRate_le_of_check",
    "Navier.Semantics.FreeSurfaceModalPortStability.portForcing",
    "Navier.Semantics.FreeSurfaceModalPortStability.portForcing_memL2",
    "Navier.Semantics.FreeSurfaceModalPortStability.coupled_port_pairing_bound",
    "Navier.Semantics.FreeSurfaceModalPortStability.port_weak_stability",
    "Navier.Semantics.FreeSurfaceModalStoredStability.coupled_height_square",
    "Navier.Semantics.FreeSurfaceModalStoredStability.stored_port_weak_stability",
    "Navier.FreeSurface.PiecewiseCharge.WindEnvelope.actualResidual_add",
    "Navier.FreeSurface.PiecewiseCharge.WindEnvelope.wind_error_derivative",
    "Navier.FreeSurface.PiecewiseCharge.WindEnvelope.wind_mode_cell_bound_memLp",
    "Navier.FreeSurface.PiecewiseCharge.WindEnvelope.wind_mode_cell_bound",
    "Navier.FreeSurface.PiecewiseCharge.WindEnvelope.scaled_aggregation",
    "Navier.FreeSurface.PiecewiseCharge.WindEnvelope.wind_cell_bound_memLp",
    "Navier.FreeSurface.PiecewiseCharge.WindEnvelope.wind_cell_bound",
    "Navier.FreeSurface.PiecewiseCharge.WindEnvelope.wind_outward_cell_bound",
    "Navier.FreeSurface.PiecewiseCharge.WindAllowance.defectCost",
    "Navier.FreeSurface.PiecewiseCharge.WindAllowance.defectCost_nonneg",
    "Navier.FreeSurface.PiecewiseCharge.WindAllowance.allowance_of_moments_memLp",
    "Navier.FreeSurface.PiecewiseCharge.WindAllowance.allowance_of_moments",
    "Navier.FreeSurface.PiecewiseCharge.WindAllowance.allowance_split_memLp",
    "Navier.FreeSurface.PiecewiseCharge.WindAllowance.allowance_split",
    "Navier.FreeSurface.PiecewiseCharge.WindAllowance.spread_moment",
    "Navier.FreeSurface.PiecewiseCharge.WindAllowance.allowance_checked",
    "Navier.FreeSurface.PiecewiseCharge.WindAllowance.allowance_checked3",
    "Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope.modeWeight",
    "Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope.modeWeight_eq",
    "Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope.storedRatio",
    "Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope.storedK",
    "Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope.storedCeiling",
    "Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope.storedFloor",
    "Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope.storedErrorRoot",
    "Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope.stored_wind_mode_cell_bound",
    "Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope.stored_wind_cell_bound",
    "Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope.stored_wind_outward_cell_bound",
    "Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope.stored_entry",
    "Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope.stored_readout"]
  unless publicNames.length == expected.length && expected.all publicNames.contains do
    throwError "port public inventory changed: {publicNames}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut rows : Array Json := #[]
  for (declName, constInfo) in owned do
    if constInfo.isUnsafe || constInfo.isPartial then throwError "unsafe or partial port declaration: {declName}"
    match constInfo with
    | .axiomInfo _ => throwError "new axiom in port module: {declName}"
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
  let report := Json.mkObj [
    ("status", toJson "pass"), ("scope", toJson "sharp kinetic trace and port modules only"),
    ("modules", toJson modules), ("owned_count", toJson owned.length),
    ("public_names", toJson publicNames), ("owned", Json.arr rows),
    ("allowed_axioms", toJson (allowed.map Name.toString))]
  if let some destination ← liftIO (IO.getEnv "NAVIER_MODE_PORT_AUDIT") then
    let file := System.FilePath.mk destination
    unless file.isAbsolute do throwError "port audit path must be absolute"
    if ← liftIO file.pathExists then throwError "port audit path already exists"
    liftIO (IO.FS.writeFile file (report.pretty ++ "\n"))

/-- info: 'Navier.Semantics.FreeSurfaceModeSharpTrace.trace_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeSharpTrace.trace_sharp

/-- info: 'Navier.Semantics.FreeSurfaceModeSharpTrace.normalTrace_sharp_norm_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeSharpTrace.normalTrace_sharp_norm_sq_le

/-- info: 'Navier.Semantics.FreeSurfaceModePortStability.port_quadratic_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortStability.port_quadratic_le

/-- info: 'Navier.Semantics.FreeSurfaceModePortStability.portRate_le_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortStability.portRate_le_of_check

/-- info: 'Navier.Semantics.FreeSurfaceModePortStability.exp_le_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortStability.exp_le_quadratic

/-- info: 'Navier.Semantics.FreeSurfaceModePortStability.port_step_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortStability.port_step_of_checks

/-- info: 'Navier.Semantics.FreeSurfaceModePortStability.feedbackExponent_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortStability.feedbackExponent_lt

/-- info: 'Navier.Semantics.FreeSurfaceModePortStability.scalar_growth_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortStability.scalar_growth_comparison

/-- info: 'Navier.Semantics.FreeSurfaceModePortStability.port_forcing_state_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortStability.port_forcing_state_bound

/-- info: 'Navier.Semantics.FreeSurfaceModePortStability.windRate_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortStability.windRate_mono

/-- info: 'Navier.Semantics.FreeSurfaceModePortStability.windRate_le_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortStability.windRate_le_of_check

/-- info: 'Navier.Semantics.FreeSurfaceModePortStability.wind_work_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortStability.wind_work_le

/-- info: 'Navier.Semantics.FreeSurfaceModePortStability.wind_state_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortStability.wind_state_bound

/-- info: 'Navier.Semantics.FreeSurfaceModePortStability.wind_state_bound_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortStability.wind_state_bound_depth

/-- info: 'Navier.Semantics.FreeSurfaceModePortStability.windRate_slope_modal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortStability.windRate_slope_modal

/-- info: 'Navier.Semantics.FreeSurfaceModePortStability.normalKineticInsert_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortStability.normalKineticInsert_norm_le

/-- info: 'Navier.Semantics.FreeSurfaceModePortCandidate.storage_forcing_state_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortCandidate.storage_forcing_state_bound

/-- info: 'Navier.Semantics.FreeSurfaceModePortCandidate.wind_candidate_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortCandidate.wind_candidate_difference

/-- info: 'Navier.Semantics.FreeSurfaceModePortCandidate.wind_candidate_state_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortCandidate.wind_candidate_state_bound

/-- info: 'Navier.Semantics.FreeSurfaceModePortCandidate.physicalHeight_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortCandidate.physicalHeight_square

/-- info: 'Navier.Semantics.FreeSurfaceModePortCandidate.slope_work_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortCandidate.slope_work_le

/-- info: 'Navier.Semantics.FreeSurfaceModePortCandidate.reactive_wind_state_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortCandidate.reactive_wind_state_bound

/-- info: 'Navier.Semantics.FreeSurfaceModePortCandidate.reactive_wind_candidate_state_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortCandidate.reactive_wind_candidate_state_bound

/-- info: 'Navier.Semantics.FreeSurfaceModePortCandidate.reactive_wind_candidate_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortCandidate.reactive_wind_candidate_norm_bound

/-- info: 'Navier.Semantics.FreeSurfaceModePortCandidate.reactiveRate_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortCandidate.reactiveRate_anti

/-- info: 'Navier.Semantics.FreeSurfaceModePortCandidate.reactiveRate_le_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortCandidate.reactiveRate_le_of_check

/-- info: 'Navier.Semantics.FreeSurfaceModalPortStability.coupled_port_pairing_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModalPortStability.coupled_port_pairing_bound

/-- info: 'Navier.Semantics.FreeSurfaceModalPortStability.port_weak_stability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModalPortStability.port_weak_stability

/-- info: 'Navier.FreeSurface.PiecewiseCharge.WindEnvelope.wind_mode_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.WindEnvelope.wind_mode_cell_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.WindEnvelope.wind_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.WindEnvelope.wind_cell_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.WindEnvelope.wind_outward_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.WindEnvelope.wind_outward_cell_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.WindAllowance.allowance_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.WindAllowance.allowance_of_moments

/-- info: 'Navier.FreeSurface.PiecewiseCharge.WindAllowance.allowance_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.WindAllowance.allowance_split

/-- info: 'Navier.FreeSurface.PiecewiseCharge.WindAllowance.allowance_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.WindAllowance.allowance_checked

/-- info: 'Navier.Semantics.FreeSurfaceModePortStability.windRate_le_of_shifted_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortStability.windRate_le_of_shifted_check

/-- info: 'Navier.Semantics.FreeSurfaceModePortCandidate.mixed_velocity_pairing_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortCandidate.mixed_velocity_pairing_bound

/-- info: 'Navier.Semantics.FreeSurfaceModePortCandidate.stored_work_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortCandidate.stored_work_le

/-- info: 'Navier.Semantics.FreeSurfaceModePortCandidate.stored_wind_state_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortCandidate.stored_wind_state_bound

/-- info: 'Navier.Semantics.FreeSurfaceModePortCandidate.stored_wind_candidate_state_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortCandidate.stored_wind_candidate_state_bound

/-- info: 'Navier.Semantics.FreeSurfaceModePortCandidate.stored_wind_candidate_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortCandidate.stored_wind_candidate_norm_bound

/-- info: 'Navier.Semantics.FreeSurfaceModePortCandidate.storedRate_le_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModePortCandidate.storedRate_le_of_check

/-- info: 'Navier.Semantics.FreeSurfaceModalStoredStability.coupled_height_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModalStoredStability.coupled_height_square

/-- info: 'Navier.Semantics.FreeSurfaceModalStoredStability.stored_port_weak_stability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModalStoredStability.stored_port_weak_stability

/-- info: 'Navier.FreeSurface.PiecewiseCharge.WindEnvelope.wind_error_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.WindEnvelope.wind_error_derivative

/-- info: 'Navier.FreeSurface.PiecewiseCharge.WindEnvelope.wind_mode_cell_bound_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.WindEnvelope.wind_mode_cell_bound_memLp

/-- info: 'Navier.FreeSurface.PiecewiseCharge.WindEnvelope.wind_cell_bound_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.WindEnvelope.wind_cell_bound_memLp

/-- info: 'Navier.FreeSurface.PiecewiseCharge.WindAllowance.allowance_of_moments_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.WindAllowance.allowance_of_moments_memLp

/-- info: 'Navier.FreeSurface.PiecewiseCharge.WindAllowance.allowance_split_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.WindAllowance.allowance_split_memLp

/-- info: 'Navier.FreeSurface.PiecewiseCharge.WindAllowance.allowance_checked3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.WindAllowance.allowance_checked3

/-- info: 'Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope.stored_wind_mode_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope.stored_wind_mode_cell_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope.stored_wind_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope.stored_wind_cell_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope.stored_wind_outward_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope.stored_wind_outward_cell_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope.stored_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope.stored_entry

/-- info: 'Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope.stored_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.StoredWindEnvelope.stored_readout

end Navier.Semantics.FreeSurfaceModePortAudit

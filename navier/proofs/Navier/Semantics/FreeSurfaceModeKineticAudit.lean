import Lean.Util.CollectAxioms
import Navier.Semantics.FreeSurfaceModeKineticRegressions

/-! Exact owned declaration/body/safety/axiom census for the five new kinetic
mathematical modules. Imported providers retain their independently recorded scope. -/

namespace Navier.Semantics.FreeSurfaceModeKineticAudit

open Lean Elab Command

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

run_cmd do
  let env ← getEnv
  let modules := ["Navier.Semantics.FreeSurfaceModeKineticTrace",
    "Navier.Semantics.FreeSurfaceModeKineticStability",
    "Navier.Semantics.FreeSurfaceModeKineticCandidate",
    "Navier.Semantics.FreeSurfaceModeKineticHeight",
    "Navier.Semantics.FreeSurfaceModeKineticRegressions"]
  let owned := env.constants.toList.filterMap fun (declName, constInfo) => do
    let index ← env.getModuleIdxFor? declName
    if modules.contains env.header.moduleNames[index.toNat]!.toString then some (declName, constInfo) else none
  for moduleName in modules do
    unless owned.any (fun (declName, _) => match env.getModuleIdxFor? declName with
      | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
      | none => false) do throwError "kinetic module absent: {moduleName}"
  let publicNames := owned.filterMap fun (declName, _) =>
    if !declName.isInternal && modules.contains declName.getPrefix.toString then some declName.toString else none
  let expected := ["Navier.Semantics.FreeSurfaceModeKineticTrace.normalTrace_norm_sq_le",
    "Navier.Semantics.FreeSurfaceModeKineticTrace.normalTrace_depth_norm_sq_le",
    "Navier.Semantics.FreeSurfaceModeKineticTrace.normalTrace_norm_le",
    "Navier.Semantics.FreeSurfaceModeKineticTrace.kineticLoad",
    "Navier.Semantics.FreeSurfaceModeKineticTrace.kineticLoad_apply",
    "Navier.Semantics.FreeSurfaceModeKineticTrace.normalLoad_eq_kineticLoad",
    "Navier.Semantics.FreeSurfaceModeKineticTrace.normalKineticInsert_norm_sq_le",
    "Navier.Semantics.FreeSurfaceModeKineticTrace.normal_projection_residual_norm_sq_le",
    "Navier.Semantics.FreeSurfaceModeKineticStability.mixedLoad",
    "Navier.Semantics.FreeSurfaceModeKineticStability.mixedLoad_memL2",
    "Navier.Semantics.FreeSurfaceModeKineticStability.mixed_pairing_bound",
    "Navier.Semantics.FreeSurfaceModeKineticStability.intervalIntegrable_of_time",
    "Navier.Semantics.FreeSurfaceModeKineticStability.mixed_forcing_state_bound",
    "Navier.Semantics.FreeSurfaceModeKineticCandidate.candidateAcceleration",
    "Navier.Semantics.FreeSurfaceModeKineticCandidate.candidateMomentum",
    "Navier.Semantics.FreeSurfaceModeKineticCandidate.candidateMomentum_apply",
    "Navier.Semantics.FreeSurfaceModeKineticCandidate.candidateLoad",
    "Navier.Semantics.FreeSurfaceModeKineticCandidate.kineticResidual",
    "Navier.Semantics.FreeSurfaceModeKineticCandidate.formResidual",
    "Navier.Semantics.FreeSurfaceModeKineticCandidate.stateInclusion_physicalHeight",
    "Navier.Semantics.FreeSurfaceModeKineticCandidate.candidate_balance",
    "Navier.Semantics.FreeSurfaceModeKineticCandidate.reference_candidate_state_bound",
    "Navier.Semantics.FreeSurfaceModeKineticCandidate.reference_candidate_height_integral",
    "Navier.Semantics.FreeSurfaceModeKineticHeight.residualRadius",
    "Navier.Semantics.FreeSurfaceModeKineticHeight.residualRadius_continuousOn",
    "Navier.Semantics.FreeSurfaceModeKineticHeight.reference_candidate_height_bound",
    "Navier.Semantics.FreeSurfaceModeKineticHeight.residualRadius_polynomial_bound",
    "Navier.Semantics.FreeSurfaceModeKineticHeight.reference_candidate_height_polynomial",
    "Navier.Semantics.FreeSurfaceModeKineticRegressions.doubleY",
    "Navier.Semantics.FreeSurfaceModeKineticRegressions.doubleY_waveNumber",
    "Navier.Semantics.FreeSurfaceModeKineticRegressions.rawCosine",
    "Navier.Semantics.FreeSurfaceModeKineticRegressions.rawCosine_norm_sq",
    "Navier.Semantics.FreeSurfaceModeKineticRegressions.raw_two_direction_force_bound",
    "Navier.Semantics.FreeSurfaceModeKineticRegressions.raw_two_direction_projection_bound",
    "Navier.Semantics.FreeSurfaceModeKineticRegressions.nonunit_depth_and_frequency",
    "Navier.Semantics.FreeSurfaceModeKineticRegressions.normal_from_rest_height_upper",
    "Navier.Semantics.FreeSurfaceModeKineticRegressions.exact_candidate_recovered"]
  unless publicNames.length == expected.length && expected.all publicNames.contains do
    throwError "kinetic public inventory changed: {publicNames}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut rows : Array Json := #[]
  for (declName, constInfo) in owned do
    if constInfo.isUnsafe || constInfo.isPartial then throwError "unsafe or partial kinetic declaration: {declName}"
    match constInfo with
    | .axiomInfo _ => throwError "new axiom in kinetic module: {declName}"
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
    ("status", toJson "pass"), ("scope", toJson "five new mathematical kinetic modules only"),
    ("modules", toJson modules), ("owned_count", toJson owned.length),
    ("public_names", toJson publicNames), ("owned", Json.arr rows),
    ("allowed_axioms", toJson (allowed.map Name.toString)), ("imports", Json.arr imports)]
  if let some destination ← liftIO (IO.getEnv "NAVIER_MODE_KINETIC_AUDIT") then
    let file := System.FilePath.mk destination
    unless file.isAbsolute do throwError "kinetic audit path must be absolute"
    if ← liftIO file.pathExists then throwError "kinetic audit path already exists"
    liftIO (IO.FS.writeFile file (report.pretty ++ "\n"))

/-- info: 'Navier.Semantics.FreeSurfaceModeKineticTrace.normalTrace_norm_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeKineticTrace.normalTrace_norm_sq_le

/-- info: 'Navier.Semantics.FreeSurfaceModeKineticTrace.normalTrace_depth_norm_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeKineticTrace.normalTrace_depth_norm_sq_le

/-- info: 'Navier.Semantics.FreeSurfaceModeKineticTrace.normalLoad_eq_kineticLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeKineticTrace.normalLoad_eq_kineticLoad

/-- info: 'Navier.Semantics.FreeSurfaceModeKineticTrace.normal_projection_residual_norm_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeKineticTrace.normal_projection_residual_norm_sq_le

/-- info: 'Navier.Semantics.FreeSurfaceModeKineticStability.mixed_forcing_state_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeKineticStability.mixed_forcing_state_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeKineticCandidate.candidate_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeKineticCandidate.candidate_balance

/-- info: 'Navier.Semantics.FreeSurfaceModeKineticCandidate.reference_candidate_state_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeKineticCandidate.reference_candidate_state_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeKineticCandidate.reference_candidate_height_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeKineticCandidate.reference_candidate_height_integral

/-- info: 'Navier.Semantics.FreeSurfaceModeKineticHeight.reference_candidate_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeKineticHeight.reference_candidate_height_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeKineticHeight.reference_candidate_height_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeKineticHeight.reference_candidate_height_polynomial

/-- info: 'Navier.Semantics.FreeSurfaceModeKineticRegressions.raw_two_direction_projection_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeKineticRegressions.raw_two_direction_projection_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeKineticRegressions.normal_from_rest_height_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeKineticRegressions.normal_from_rest_height_upper

/-- info: 'Navier.Semantics.FreeSurfaceModeKineticRegressions.exact_candidate_recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeKineticRegressions.exact_candidate_recovered

end Navier.Semantics.FreeSurfaceModeKineticAudit

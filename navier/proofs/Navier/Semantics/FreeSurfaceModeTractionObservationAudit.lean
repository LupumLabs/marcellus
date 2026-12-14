import Lean.Util.CollectAxioms
import Navier.Semantics.FreeSurfaceModeTractionObservationRegressions

/-! Owned declaration/body/safety/axiom census for the two new observation
modules. Imported providers retain their independently recorded scope. -/

namespace Navier.Semantics.FreeSurfaceModeTractionObservationAudit

open Lean Elab Command

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

run_cmd do
  let env ← getEnv
  let modules := [
    "Navier.Semantics.FreeSurfaceModeTractionObservation",
    "Navier.Semantics.FreeSurfaceModeTractionObservationRegressions"]
  let owned := env.constants.toList.filterMap fun (declName, constInfo) => do
    let index ← env.getModuleIdxFor? declName
    if modules.contains env.header.moduleNames[index.toNat]!.toString then some (declName, constInfo) else none
  for moduleName in modules do
    unless owned.any (fun (declName, _) => match env.getModuleIdxFor? declName with
      | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
      | none => false) do throwError "observation module absent: {moduleName}"
  let publicNames := owned.filterMap fun (declName, _) =>
    if !declName.isInternal && modules.contains declName.getPrefix.toString then some declName.toString else none
  let expected := [
    "Navier.Semantics.FreeSurfaceModeTractionObservation.quarterGain",
    "Navier.Semantics.FreeSurfaceModeTractionObservation.quarterGain_pos",
    "Navier.Semantics.FreeSurfaceModeTractionObservation.heightMean",
    "Navier.Semantics.FreeSurfaceModeTractionObservation.heightMean_eq",
    "Navier.Semantics.FreeSurfaceModeTractionObservation.heightMean_zero",
    "Navier.Semantics.FreeSurfaceModeTractionObservation.boxDensity",
    "Navier.Semantics.FreeSurfaceModeTractionObservation.box_mass",
    "Navier.Semantics.FreeSurfaceModeTractionObservation.boxExposure",
    "Navier.Semantics.FreeSurfaceModeTractionObservation.box_exposure_eq",
    "Navier.Semantics.FreeSurfaceModeTractionObservation.scaled_box_exposure_eq",
    "Navier.Semantics.FreeSurfaceModeTractionObservation.normal_mean_response",
    "Navier.Semantics.FreeSurfaceModeTractionObservation.normal_box_response",
    "Navier.Semantics.FreeSurfaceModeTractionObservation.transverse_box_exposure_zero",
    "Navier.Semantics.FreeSurfaceModeTractionObservationRegressions.normal_from_rest_observation",
    "Navier.Semantics.FreeSurfaceModeTractionObservationRegressions.transverse_from_rest_observation",
    "Navier.Semantics.FreeSurfaceModeTractionObservationRegressions.phase_cancellation",
    "Navier.Semantics.FreeSurfaceModeTractionObservationRegressions.whole_period_exposure_zero",
    "Navier.Semantics.FreeSurfaceModeTractionObservationRegressions.rotatingPhases",
    "Navier.Semantics.FreeSurfaceModeTractionObservationRegressions.rotatingPhases_continuous",
    "Navier.Semantics.FreeSurfaceModeTractionObservationRegressions.rotatingPhases_nonzero",
    "Navier.Semantics.FreeSurfaceModeTractionObservationRegressions.temporal_cancellation",
    "Navier.Semantics.FreeSurfaceModeTractionObservationRegressions.zero_retained_exposure",
    "Navier.Semantics.FreeSurfaceModeTractionObservationRegressions.nonunit_partial_coverage",
    "Navier.Semantics.FreeSurfaceModeTractionObservationRegressions.constant_coefficients_exposure",
    "Navier.Semantics.FreeSurfaceModeTractionObservationRegressions.null_time_spike_observation",
    "Navier.Semantics.FreeSurfaceModeTractionObservationRegressions.equilibrium_observation_not_motion"]
  unless publicNames.length == expected.length && expected.all publicNames.contains do
    throwError "observation public inventory changed: {publicNames}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut rows : Array Json := #[]
  for (declName, constInfo) in owned do
    if constInfo.isUnsafe || constInfo.isPartial then throwError "unsafe or partial observation declaration: {declName}"
    match constInfo with
    | .axiomInfo _ => throwError "new axiom in observation module: {declName}"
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
    ("status", toJson "pass"), ("scope", toJson "two new mathematical observation modules only"),
    ("modules", toJson modules), ("owned_count", toJson owned.length),
    ("public_names", toJson publicNames), ("owned", Json.arr rows),
    ("allowed_axioms", toJson (allowed.map Name.toString)), ("imports", Json.arr imports)]
  if let some destination ← liftIO (IO.getEnv "NAVIER_TRACTION_OBSERVATION_AUDIT") then
    let file := System.FilePath.mk destination
    unless file.isAbsolute do throwError "observation audit path must be absolute"
    if ← liftIO file.pathExists then throwError "observation audit path already exists"
    liftIO (IO.FS.writeFile file (report.pretty ++ "\n"))

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionObservation.heightMean_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionObservation.heightMean_eq

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionObservation.normal_mean_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionObservation.normal_mean_response

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionObservation.normal_box_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionObservation.normal_box_response

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionObservation.transverse_box_exposure_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionObservation.transverse_box_exposure_zero

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionObservationRegressions.normal_from_rest_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionObservationRegressions.normal_from_rest_observation

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionObservationRegressions.transverse_from_rest_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionObservationRegressions.transverse_from_rest_observation

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionObservationRegressions.temporal_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionObservationRegressions.temporal_cancellation

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionObservationRegressions.nonunit_partial_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionObservationRegressions.nonunit_partial_coverage

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionObservationRegressions.null_time_spike_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionObservationRegressions.null_time_spike_observation

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionObservationRegressions.equilibrium_observation_not_motion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionObservationRegressions.equilibrium_observation_not_motion

end Navier.Semantics.FreeSurfaceModeTractionObservationAudit

import Lean.Util.CollectAxioms
import Navier.Semantics.FreeSurfaceModeTractionResponseRegressions

/-! Exhaustive guards for the two new response modules, including private and
generated declarations. Imported providers retain their separate qualification. -/

namespace Navier.Semantics.FreeSurfaceModeTractionResponseAudit

open Lean Elab Command

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

run_cmd do
  let env ← getEnv
  let modules := [
    "Navier.Semantics.FreeSurfaceModeTractionResponse",
    "Navier.Semantics.FreeSurfaceModeTractionResponseRegressions"]
  let owned := env.constants.toList.filterMap fun (name, info) => do
    let index ← env.getModuleIdxFor? name
    if modules.contains env.header.moduleNames[index.toNat]!.toString then
      some (name, info)
    else none
  for moduleName in modules do
    unless owned.any (fun (name, _) => match env.getModuleIdxFor? name with
      | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
      | none => false) do throwError "response module absent: {moduleName}"
  let publicNames := owned.filterMap fun (name, _) =>
    if !name.isInternal && modules.contains name.getPrefix.toString then some name.toString else none
  let expected := [
    "Navier.Semantics.FreeSurfaceModeTractionResponse.intervalIntegral_congr_time",
    "Navier.Semantics.FreeSurfaceModeTractionResponse.zero_work_rigidity",
    "Navier.Semantics.FreeSurfaceModeTractionResponse.ae_zero_load_from_rest",
    "Navier.Semantics.FreeSurfaceModeTractionResponse.integrated_load_eq_zero_of_zero_work",
    "Navier.Semantics.FreeSurfaceModeTractionResponse.work_pos_of_integrated_load_ne_zero",
    "Navier.Semantics.FreeSurfaceModeTractionResponse.constant_normal_work_eq_height",
    "Navier.Semantics.FreeSurfaceModeTractionResponseRegressions.normalPulse",
    "Navier.Semantics.FreeSurfaceModeTractionResponseRegressions.normalPulse_memL2",
    "Navier.Semantics.FreeSurfaceModeTractionResponseRegressions.normalPulse_integrated_test_load",
    "Navier.Semantics.FreeSurfaceModeTractionResponseRegressions.transversePulse_integrated_test_load",
    "Navier.Semantics.FreeSurfaceModeTractionResponseRegressions.normalAccumulatedWork",
    "Navier.Semantics.FreeSurfaceModeTractionResponseRegressions.transverseAccumulatedWork",
    "Navier.Semantics.FreeSurfaceModeTractionResponseRegressions.normal_pulse_response",
    "Navier.Semantics.FreeSurfaceModeTractionResponseRegressions.transverse_pulse_response",
    "Navier.Semantics.FreeSurfaceModeTractionResponseRegressions.normal_pulse_from_rest",
    "Navier.Semantics.FreeSurfaceModeTractionResponseRegressions.transverse_pulse_from_rest",
    "Navier.Semantics.FreeSurfaceModeTractionResponseRegressions.nonunit_from_rest_discrimination",
    "Navier.Semantics.FreeSurfaceModeTractionResponseRegressions.normalSpike",
    "Navier.Semantics.FreeSurfaceModeTractionResponseRegressions.normalSpike_ae_zero",
    "Navier.Semantics.FreeSurfaceModeTractionResponseRegressions.null_time_spike_from_rest",
    "Navier.Semantics.FreeSurfaceModeTractionResponseRegressions.nonzero_normal_equilibrium_zero_work"]
  unless publicNames.length == expected.length && expected.all publicNames.contains do
    throwError "response public declaration inventory changed: {publicNames}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut rows : Array Json := #[]
  for (name, info) in owned do
    if info.isUnsafe || info.isPartial then
      throwError "unsafe or partial response declaration: {name}"
    match info with
    | .axiomInfo _ => throwError "new axiom in response module: {name}"
    | _ => pure ()
    unless (info.value? (allowOpaque := true)).isSome do
      throwError "response declaration body unavailable: {name}"
    let axioms ← Lean.collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "unapproved axiom {axiomName} reachable from {name}"
    let statement ← liftTermElabM <| withOptions (fun options =>
      ((options.setBool `pp.fullNames true).setBool `pp.universes true).setBool `pp.proofs false)
      (Meta.ppExpr info.type)
    rows := rows.push (Json.mkObj [
      ("name", toJson name.toString), ("statement", toJson statement.pretty),
      ("is_unsafe", toJson info.isUnsafe), ("is_partial", toJson info.isPartial),
      ("body_available", toJson true), ("axioms", toJson (axioms.toList.map Name.toString))])
  let mut imports : Array Json := #[]
  for moduleName in env.header.moduleNames do
    let file ← liftIO (Lean.findOLean moduleName)
    imports := imports.push (Json.mkObj [
      ("module", toJson moduleName.toString), ("lookup", toJson file.toString)])
  let report := Json.mkObj [
    ("status", toJson "pass"), ("scope", toJson "two new mathematical response modules only"),
    ("modules", toJson modules), ("owned_count", toJson owned.length),
    ("public_names", toJson publicNames), ("owned", Json.arr rows),
    ("allowed_axioms", toJson (allowed.map Name.toString)), ("imports", Json.arr imports)]
  if let some destination ← liftIO (IO.getEnv "NAVIER_TRACTION_RESPONSE_AUDIT") then
    let file := System.FilePath.mk destination
    unless file.isAbsolute do throwError "response audit path must be absolute"
    if ← liftIO file.pathExists then throwError "response audit path already exists"
    liftIO (IO.FS.writeFile file (report.pretty ++ "\n"))

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionResponse.zero_work_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionResponse.zero_work_rigidity

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionResponse.ae_zero_load_from_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionResponse.ae_zero_load_from_rest

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionResponse.integrated_load_eq_zero_of_zero_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionResponse.integrated_load_eq_zero_of_zero_work

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionResponse.work_pos_of_integrated_load_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionResponse.work_pos_of_integrated_load_ne_zero

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionResponse.constant_normal_work_eq_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionResponse.constant_normal_work_eq_height

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionResponseRegressions.normal_pulse_from_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionResponseRegressions.normal_pulse_from_rest

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionResponseRegressions.transverse_pulse_from_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionResponseRegressions.transverse_pulse_from_rest

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionResponseRegressions.nonunit_from_rest_discrimination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionResponseRegressions.nonunit_from_rest_discrimination

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionResponseRegressions.null_time_spike_from_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionResponseRegressions.null_time_spike_from_rest

/-- info: 'Navier.Semantics.FreeSurfaceModeTractionResponseRegressions.nonzero_normal_equilibrium_zero_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeTractionResponseRegressions.nonzero_normal_equilibrium_zero_work

end Navier.Semantics.FreeSurfaceModeTractionResponseAudit

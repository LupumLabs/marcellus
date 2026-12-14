import Lean.Util.CollectAxioms
import Navier.Semantics.FreeSurfaceModeAirMass

/-! Exact owned declaration, body, safety and axiom census for the three-term
air storage module. Imported providers retain their independently recorded
scope (`FreeSurfaceModePortAudit`). -/

namespace Navier.Semantics.FreeSurfaceModeAirMassAudit

open Lean Elab Command

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

run_cmd do
  let env ← getEnv
  let modules := ["Navier.Semantics.FreeSurfaceModeAirMass"]
  let owned := env.constants.toList.filterMap fun (declName, constInfo) => do
    let index ← env.getModuleIdxFor? declName
    if modules.contains env.header.moduleNames[index.toNat]!.toString then some (declName, constInfo) else none
  for moduleName in modules do
    unless owned.any (fun (declName, _) => match env.getModuleIdxFor? declName with
      | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
      | none => false) do throwError "air mass module absent: {moduleName}"
  let publicNames := owned.filterMap fun (declName, _) =>
    if !declName.isInternal && modules.contains declName.getPrefix.toString then some declName.toString else none
  let expected := ["Navier.Semantics.FreeSurfaceModeAirMass.airNormal",
    "Navier.Semantics.FreeSurfaceModeAirMass.airLoad",
    "Navier.Semantics.FreeSurfaceModeAirMass.gyro_work_zero",
    "Navier.Semantics.FreeSurfaceModeAirMass.airLoad_zero",
    "Navier.Semantics.FreeSurfaceModeAirMass.massTrace",
    "Navier.Semantics.FreeSurfaceModeAirMass.massTrace_pos",
    "Navier.Semantics.FreeSurfaceModeAirMass.massTrace_le",
    "Navier.Semantics.FreeSurfaceModeAirMass.massTrace_zero",
    "Navier.Semantics.FreeSurfaceModeAirMass.massEnergy",
    "Navier.Semantics.FreeSurfaceModeAirMass.massEnergy_eq",
    "Navier.Semantics.FreeSurfaceModeAirMass.massEnergy_zero",
    "Navier.Semantics.FreeSurfaceModeAirMass.mass_trace_le",
    "Navier.Semantics.FreeSurfaceModeAirMass.mass_trace_sharp_le",
    "Navier.Semantics.FreeSurfaceModeAirMass.massCeiling",
    "Navier.Semantics.FreeSurfaceModeAirMass.massCeiling_zero",
    "Navier.Semantics.FreeSurfaceModeAirMass.massEnergy_lower",
    "Navier.Semantics.FreeSurfaceModeAirMass.massEnergy_upper",
    "Navier.Semantics.FreeSurfaceModeAirMass.mass_work_le",
    "Navier.Semantics.FreeSurfaceModeAirMass.storedRate_trace_mono",
    "Navier.Semantics.FreeSurfaceModeAirMass.massRate_le",
    "Navier.Semantics.FreeSurfaceModeAirMass.massRate_le_of_check",
    "Navier.Semantics.FreeSurfaceModeAirMass.SurfaceVelocityH1",
    "Navier.Semantics.FreeSurfaceModeAirMass.surfaceVelocityH1_of_hasDerivAt",
    "Navier.Semantics.FreeSurfaceModeAirMass.addedMassLoad",
    "Navier.Semantics.FreeSurfaceModeAirMass.addedMassLoad_memL2",
    "Navier.Semantics.FreeSurfaceModeAirMass.addedMass_work_eq",
    "Navier.Semantics.FreeSurfaceModeAirMass.mass_wind_state_bound",
    "Navier.Semantics.FreeSurfaceModeAirMass.mass_wind_norm_bound"]
  unless publicNames.length == expected.length && expected.all publicNames.contains do
    throwError "air mass public inventory changed: {publicNames}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut rows : Array Json := #[]
  for (declName, constInfo) in owned do
    if constInfo.isUnsafe || constInfo.isPartial then throwError "unsafe or partial air mass declaration: {declName}"
    match constInfo with
    | .axiomInfo _ => throwError "new axiom in air mass module: {declName}"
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
    ("status", toJson "pass"), ("scope", toJson "three-term air storage module only"),
    ("modules", toJson modules), ("owned_count", toJson owned.length),
    ("public_names", toJson publicNames), ("owned", Json.arr rows),
    ("allowed_axioms", toJson (allowed.map Name.toString))]
  if let some destination ← liftIO (IO.getEnv "NAVIER_MODE_AIR_MASS_AUDIT") then
    let file := System.FilePath.mk destination
    unless file.isAbsolute do throwError "air mass audit path must be absolute"
    if ← liftIO file.pathExists then throwError "air mass audit path already exists"
    liftIO (IO.FS.writeFile file (report.pretty ++ "\n"))

/-- info: 'Navier.Semantics.FreeSurfaceModeAirMass.gyro_work_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeAirMass.gyro_work_zero

/-- info: 'Navier.Semantics.FreeSurfaceModeAirMass.mass_trace_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeAirMass.mass_trace_le

/-- info: 'Navier.Semantics.FreeSurfaceModeAirMass.mass_trace_sharp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeAirMass.mass_trace_sharp_le

/-- info: 'Navier.Semantics.FreeSurfaceModeAirMass.massEnergy_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeAirMass.massEnergy_lower

/-- info: 'Navier.Semantics.FreeSurfaceModeAirMass.massEnergy_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeAirMass.massEnergy_upper

/-- info: 'Navier.Semantics.FreeSurfaceModeAirMass.mass_work_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeAirMass.mass_work_le

/-- info: 'Navier.Semantics.FreeSurfaceModeAirMass.storedRate_trace_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeAirMass.storedRate_trace_mono

/-- info: 'Navier.Semantics.FreeSurfaceModeAirMass.massRate_le_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeAirMass.massRate_le_of_check

/-- info: 'Navier.Semantics.FreeSurfaceModeAirMass.surfaceVelocityH1_of_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeAirMass.surfaceVelocityH1_of_hasDerivAt

/-- info: 'Navier.Semantics.FreeSurfaceModeAirMass.addedMass_work_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeAirMass.addedMass_work_eq

/-- info: 'Navier.Semantics.FreeSurfaceModeAirMass.mass_wind_state_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeAirMass.mass_wind_state_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeAirMass.mass_wind_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeAirMass.mass_wind_norm_bound

end Navier.Semantics.FreeSurfaceModeAirMassAudit

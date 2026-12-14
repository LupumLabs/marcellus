import Lean.Util.CollectAxioms
import Navier.Semantics.FreeSurfaceModeAirPairing
import Navier.Semantics.FreeSurfaceModalMassStability
import Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope

/-! Exact owned declaration, body, safety and axiom census for the added-mass
pairing module, the modal stability of its error and the added-mass wind cell
envelope. Imported providers retain their independently recorded scope
(`FreeSurfaceModeAirMassAudit`, `FreeSurfaceModePortAudit`). -/

namespace Navier.Semantics.FreeSurfaceModeAirPairingAudit

open Lean Elab Command

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

run_cmd do
  let env ← getEnv
  let modules := ["Navier.Semantics.FreeSurfaceModeAirPairing",
    "Navier.Semantics.FreeSurfaceModalMassStability",
    "Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope"]
  let owned := env.constants.toList.filterMap fun (declName, constInfo) => do
    let index ← env.getModuleIdxFor? declName
    if modules.contains env.header.moduleNames[index.toNat]!.toString then some (declName, constInfo) else none
  for moduleName in modules do
    unless owned.any (fun (declName, _) => match env.getModuleIdxFor? declName with
      | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
      | none => false) do throwError "air pairing module absent: {moduleName}"
  let publicNames := owned.filterMap fun (declName, _) =>
    if !declName.isInternal && modules.contains declName.getPrefix.toString then some declName.toString else none
  let expected := ["Navier.Semantics.FreeSurfaceModeAirPairing.surfaceTrace",
    "Navier.Semantics.FreeSurfaceModeAirPairing.surfaceTrace_inclusion",
    "Navier.Semantics.FreeSurfaceModeAirPairing.MassState",
    "Navier.Semantics.FreeSurfaceModeAirPairing.massInclusion",
    "Navier.Semantics.FreeSurfaceModeAirPairing.massInclusion_fst",
    "Navier.Semantics.FreeSurfaceModeAirPairing.massInclusion_snd",
    "Navier.Semantics.FreeSurfaceModeAirPairing.massPivot",
    "Navier.Semantics.FreeSurfaceModeAirPairing.massPivot_apply",
    "Navier.Semantics.FreeSurfaceModeAirPairing.massPivot_eq",
    "Navier.Semantics.FreeSurfaceModeAirPairing.HasMassTimeDerivative",
    "Navier.Semantics.FreeSurfaceModeAirPairing.hasMassTimeDerivative_iff",
    "Navier.Semantics.FreeSurfaceModeAirPairing.hasMassTimeDerivative_zero",
    "Navier.Semantics.FreeSurfaceModeAirPairing.mass_energy_representative",
    "Navier.Semantics.FreeSurfaceModeAirPairing.mass_weak_energy",
    "Navier.Semantics.FreeSurfaceModeAirPairing.mass_coupled_height_square",
    "Navier.Semantics.FreeSurfaceModeAirPairing.mass_height_square",
    "Navier.Semantics.FreeSurfaceModeAirPairing.balance_root_bound",
    "Navier.Semantics.FreeSurfaceModeAirPairing.mass_weak_state_bound",
    "Navier.Semantics.FreeSurfaceModeAirPairing.mass_weak_of_regular_load",
    "Navier.Semantics.FreeSurfaceModeAirPairing.mass_weak_of_regular",
    "Navier.Semantics.FreeSurfaceModalMassStability.mass_classical_weak_identity",
    "Navier.Semantics.FreeSurfaceModalMassStability.mass_weak_sub",
    "Navier.Semantics.FreeSurfaceModalMassStability.mass_weak_congr_ae",
    "Navier.Semantics.FreeSurfaceModalMassStability.mass_candidate_difference",
    "Navier.Semantics.FreeSurfaceModalMassStability.mass_candidate_state_bound",
    "Navier.Semantics.FreeSurfaceModalMassStability.mass_port_weak_stability",
    "Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.acceleration",
    "Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.acceleration_hasDerivAt",
    "Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.acceleration_continuous",
    "Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.mass_error_derivative",
    "Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.massErrorRoot",
    "Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.mass_wind_mode_cell_bound",
    "Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.mass_wind_cell_bound",
    "Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.mass_cell_rate_le",
    "Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.mass_wind_outward_cell_bound",
    "Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.massCellCeiling",
    "Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.mass_entry",
    "Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.mass_readout"]
  unless publicNames.length == expected.length && expected.all publicNames.contains do
    throwError "air pairing public inventory changed: {publicNames}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut rows : Array Json := #[]
  for (declName, constInfo) in owned do
    if constInfo.isUnsafe || constInfo.isPartial then throwError "unsafe or partial air pairing declaration: {declName}"
    match constInfo with
    | .axiomInfo _ => throwError "new axiom in air pairing module: {declName}"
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
    ("status", toJson "pass"), ("scope", toJson "added-mass pairing, modal mass stability and mass wind envelope modules only"),
    ("modules", toJson modules), ("owned_count", toJson owned.length),
    ("public_names", toJson publicNames), ("owned", Json.arr rows),
    ("allowed_axioms", toJson (allowed.map Name.toString))]
  if let some destination ← liftIO (IO.getEnv "NAVIER_MODE_AIR_PAIRING_AUDIT") then
    let file := System.FilePath.mk destination
    unless file.isAbsolute do throwError "air pairing audit path must be absolute"
    if ← liftIO file.pathExists then throwError "air pairing audit path already exists"
    liftIO (IO.FS.writeFile file (report.pretty ++ "\n"))

/-- info: 'Navier.Semantics.FreeSurfaceModeAirPairing.massPivot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeAirPairing.massPivot_eq

/-- info: 'Navier.Semantics.FreeSurfaceModeAirPairing.hasMassTimeDerivative_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeAirPairing.hasMassTimeDerivative_zero

/-- info: 'Navier.Semantics.FreeSurfaceModeAirPairing.mass_energy_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeAirPairing.mass_energy_representative

/-- info: 'Navier.Semantics.FreeSurfaceModeAirPairing.mass_weak_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeAirPairing.mass_weak_energy

/-- info: 'Navier.Semantics.FreeSurfaceModeAirPairing.mass_coupled_height_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeAirPairing.mass_coupled_height_square

/-- info: 'Navier.Semantics.FreeSurfaceModeAirPairing.mass_height_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeAirPairing.mass_height_square

/-- info: 'Navier.Semantics.FreeSurfaceModeAirPairing.balance_root_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeAirPairing.balance_root_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeAirPairing.mass_weak_state_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeAirPairing.mass_weak_state_bound

/-- info: 'Navier.Semantics.FreeSurfaceModeAirPairing.mass_weak_of_regular_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeAirPairing.mass_weak_of_regular_load

/-- info: 'Navier.Semantics.FreeSurfaceModeAirPairing.mass_weak_of_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeAirPairing.mass_weak_of_regular

/-- info: 'Navier.Semantics.FreeSurfaceModalMassStability.mass_classical_weak_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModalMassStability.mass_classical_weak_identity

/-- info: 'Navier.Semantics.FreeSurfaceModalMassStability.mass_weak_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModalMassStability.mass_weak_sub

/-- info: 'Navier.Semantics.FreeSurfaceModalMassStability.mass_candidate_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModalMassStability.mass_candidate_difference

/-- info: 'Navier.Semantics.FreeSurfaceModalMassStability.mass_candidate_state_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModalMassStability.mass_candidate_state_bound

/-- info: 'Navier.Semantics.FreeSurfaceModalMassStability.mass_port_weak_stability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModalMassStability.mass_port_weak_stability

/-- info: 'Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.acceleration_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.acceleration_hasDerivAt

/-- info: 'Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.mass_error_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.mass_error_derivative

/-- info: 'Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.mass_wind_mode_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.mass_wind_mode_cell_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.mass_wind_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.mass_wind_cell_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.mass_cell_rate_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.mass_cell_rate_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.mass_wind_outward_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.mass_wind_outward_cell_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.mass_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.mass_entry

/-- info: 'Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.mass_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.MassWindEnvelope.mass_readout

end Navier.Semantics.FreeSurfaceModeAirPairingAudit

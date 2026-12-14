import Lean.Util.CollectAxioms
import Navier.Semantics.FreeSurfaceMixedSupportObservationRegressions

/-! Portable exhaustive safety and exact public axiom guards for the mixed-support
semantic bridge. Auditor implementation is outside the semantic ownership set. -/

namespace Navier.Semantics.FreeSurfaceMixedSupportObservationAxioms

open Lean Elab Command
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

private def typeValue (c : ConstantInfo) : NameSet :=
  c.type.getUsedConstantsAsSet ++ match c.value? (allowOpaque := true) with
    | some value => value.getUsedConstantsAsSet
    | none => {}

private partial def closure (env : Environment) (pending : List Name)
    (seen : NameSet := {}) : Except String NameSet :=
  match pending with
  | [] => .ok seen
  | n :: rest =>
    if seen.contains n then closure env rest seen
    else match env.find? n with
      | none => .error s!"missing mixed-support dependency: {n}"
      | some c => closure env ((typeValue c).toList ++ rest) (seen.insert n)

run_cmd do
  let modules : List String := [
    "Navier.Semantics.FreeSurfaceMixedSupportObservation",
    "Navier.Semantics.FreeSurfaceMixedSupportObservationRegressions"]
  let publicNames : List String := [
    "Navier.Semantics.FreeSurfaceCamera.Camera.mass.eq_1",
    "Navier.Semantics.FreeSurfaceCamera.Coverage.full.eq_1",
    "Navier.Semantics.FreeSurfaceCamera.Coverage.mk.congr_simp",
    "Navier.Semantics.FreeSurfaceCamera.sampleSlope.congr_simp",
    "Navier.Semantics.FreeSurfaceCameraRegressions.oneTime.congr_simp",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.camera",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.casesOn",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.ctorIdx",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.energyAverage",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.energyAverage_nonnegative",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.full",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.hit_eq",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.lipschitz_response_bound",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.mass_eq",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.mk",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.mk.inj",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.mk.injEq",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.mk.noConfusion",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.mk.sizeOf_spec",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.noConfusion",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.noConfusionType",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.no_camera_of_zero",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.original_eq",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.rec",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.recOn",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.response_bound",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.response_bound_of_radius",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.retained_integral_bound",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.retained_positive",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.slopeError",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.slopeError.eq_1",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.slopeError_integrable",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.time_eq",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.retained_null_spatial_changes",
    "Navier.Semantics.FreeSurfaceMixedSupportObservation.zero_retention_bound",
    "Navier.Semantics.FreeSurfaceMixedSupportObservationRegressions.atom",
    "Navier.Semantics.FreeSurfaceMixedSupportObservationRegressions.atom.eq_1",
    "Navier.Semantics.FreeSurfaceMixedSupportObservationRegressions.atomResponse",
    "Navier.Semantics.FreeSurfaceMixedSupportObservationRegressions.atomResponse.eq_1",
    "Navier.Semantics.FreeSurfaceMixedSupportObservationRegressions.atom_finite",
    "Navier.Semantics.FreeSurfaceMixedSupportObservationRegressions.atomic_time_energy",
    "Navier.Semantics.FreeSurfaceMixedSupportObservationRegressions.mixed",
    "Navier.Semantics.FreeSurfaceMixedSupportObservationRegressions.mixed.congr_simp",
    "Navier.Semantics.FreeSurfaceMixedSupportObservationRegressions.mixedCamera",
    "Navier.Semantics.FreeSurfaceMixedSupportObservationRegressions.mixed_atom_exact",
    "Navier.Semantics.FreeSurfaceMixedSupportObservationRegressions.mixed_has_spatial_atom",
    "Navier.Semantics.FreeSurfaceMixedSupportObservationRegressions.mixed_omitted_mass",
    "Navier.Semantics.FreeSurfaceMixedSupportObservationRegressions.mixed_original_camera_rejected",
    "Navier.Semantics.FreeSurfaceMixedSupportObservationRegressions.mixed_original_mass",
    "Navier.Semantics.FreeSurfaceMixedSupportObservationRegressions.mixed_retained_mass",
    "Navier.Semantics.FreeSurfaceMixedSupportObservationRegressions.null_set_changes",
    "Navier.Semantics.FreeSurfaceMixedSupportObservationRegressions.oneTime_mass",
    "Navier.Semantics.FreeSurfaceMixedSupportObservationRegressions.ordinary_arrival_continuous",
    "Navier.Semantics.FreeSurfaceMixedSupportObservationRegressions.startup_uses_initial_state",
    "Navier.Semantics.FreeSurfaceMixedSupportObservationRegressions.temporal_atom_response",
    "Navier.Semantics.FreeSurfaceMixedSupportObservationRegressions.zero_retention",
    "Navier.Semantics.FreeSurfaceMixedSupportObservationRegressions.zero_retention_has_no_camera",
    "Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.empty.eq_1",
    "Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.mass.eq_1",
    "Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.mk.congr_simp"]
  let expected : List Name := [``Classical.choice, ``Quot.sound, ``propext]
  let env ← getEnv
  for moduleName in modules do
    unless (env.header.moduleNames.toList.map Name.toString).contains moduleName do
      throwError "missing owned mixed-support module: {moduleName}"
  let selected := env.header.moduleNames.map fun moduleName => modules.contains moduleName.toString
  let owned := (env.constants.toList.filterMap fun (n, c) => do
    let index ← env.getModuleIdxFor? n
    if selected[index.toNat]! then some (n, c) else none).mergeSort
      (fun first last => first.1.toString ≤ last.1.toString)
  unless owned.length == 90 do
    throwError "mixed-support declaration census drift: {owned.length} != 90"
  let publicOwned := owned.filter fun (n, _) => !n.isInternal
  unless publicOwned.map (fun (n, _) => n.toString) == publicNames do
    throwError "mixed-support exact public declaration inventory drift"
  for (n, c) in owned do
    if c.isUnsafe || c.isPartial then throwError "unsafe or partial mixed-support declaration: {n}"
    match c with
    | .axiomInfo _ => throwError "owned mixed-support axiom: {n}"
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
      unless (c.value? (allowOpaque := true)).isSome do
        throwError "missing owned mixed-support declaration value: {n}"
    | _ => pure ()
    let actual ← collectAxioms n
    for axiomName in actual do
      unless expected.contains axiomName do
        throwError "unapproved axiom {axiomName} reachable from {n}"
    unless n.isInternal do
      unless (actual.toList.mergeSort (·.toString ≤ ·.toString)) == expected do
        throwError "mixed-support exact public axiom-set mismatch: {n}: {actual.toList}"
  let root := ``Navier.Semantics.FreeSurfaceMixedSupportObservation.RetainedCamera.response_bound
  let reached ← match closure env [root] with
    | .ok names => pure names
    | .error error => throwError error
  let contacts : List Name := [
    ``Navier.Semantics.FreeSurfaceCamera.E2_weighted_time,
    ``Navier.Semantics.FreeSurfaceCamera.E1_sq_le_retained_E2,
    ``Navier.Semantics.FreeSurfaceCamera.sampleSlope,
    ``Navier.Semantics.FreeSurfaceGlobalEnergy.differenceSolution,
    ``Navier.Semantics.FreeSurfacePhysicalFourier.slopeL2_energy_bound,
    ``Navier.Semantics.FreeSurfaceVisibilityCoverage.retained_omitted_bound]
  for n in contacts do
    unless reached.contains n do throwError "missing actual camera/coverage consumer contact: {n}"
  for (n, _) in env.constants.toList.filter (fun (n, _) => !env.isImportedConst n) do
    if reached.contains n then throwError "semantic response reaches auditor implementation: {n}"
  logInfo m!"portable mixed-support guards PASS: {modules.length} owned modules, {owned.length} safe total declarations, {publicNames.length} exact public standard axiom sets, {contacts.length} actual consumer contacts"

end Navier.Semantics.FreeSurfaceMixedSupportObservationAxioms

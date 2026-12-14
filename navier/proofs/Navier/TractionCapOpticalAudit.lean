import Lean
import Navier.TractionCapSource.Types
import Navier.TractionCapSource.Funs
import Navier.TractionCap.Arithmetic
import Navier.TractionCap.Numeric
import Navier.TractionCap.Witness
import Navier.TractionCap.Regressions
import Navier.Semantics.TractionCapScalar
import Navier.Semantics.TractionCapWitness
import Navier.Semantics.TractionCapBoundary
import Navier.Semantics.TractionCapWork
import Navier.TractionCap.Work
import Navier.TractionCap.WorkRegressions
import Navier.Semantics.TractionCapStationaryMoments
import Navier.Semantics.TractionCapStationaryFootprint
import Navier.Semantics.FreeSurfaceOpticalHeight
import Navier.Semantics.FreeSurfaceOpticalHeightRegressions
import Navier.Semantics.FreeSurfacePerspectiveCamera
import Navier.Semantics.FreeSurfaceOpticalConeScene
import Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions
import Navier.TractionCap.OpticalHeight
import Navier.TractionCap.OpticalGeometry
import Navier.TractionCap.OpticalRegressions

/-! Complete type, value and opaque-body audit of conditional terminal physical height and graph/finite-emitter optical geometry from the actual stationary checker. -/

namespace Navier.TractionCapOpticalAudit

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

syntax "#audit_traction_cap_optical" : command

elab_rules : command
  | `(#audit_traction_cap_optical) => do
    let env ← getEnv
    let modules : List String := [
      "Navier.TractionCapSource.Types",
      "Navier.TractionCapSource.Funs",
      "Navier.TractionCap.Arithmetic",
      "Navier.TractionCap.Numeric",
      "Navier.TractionCap.Witness",
      "Navier.TractionCap.Regressions",
      "Navier.Semantics.TractionCapScalar",
      "Navier.Semantics.TractionCapWitness",
      "Navier.Semantics.TractionCapBoundary",
      "Navier.Semantics.TractionCapWork",
      "Navier.TractionCap.Work",
      "Navier.TractionCap.WorkRegressions",
      "Navier.Semantics.TractionCapStationaryMoments",
      "Navier.Semantics.TractionCapStationaryFootprint",
      "Navier.Semantics.FreeSurfaceOpticalHeight",
      "Navier.Semantics.FreeSurfaceOpticalHeightRegressions",
      "Navier.Semantics.FreeSurfacePerspectiveCamera",
      "Navier.Semantics.FreeSurfaceOpticalConeScene",
      "Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions",
      "Navier.TractionCap.OpticalHeight",
      "Navier.TractionCap.OpticalGeometry",
      "Navier.TractionCap.OpticalRegressions"]
    let sourceRoots : List Name := [
      `NavierTractionCapSource.reference.Register,
      `NavierTractionCapSource.free_surface.traction_cap.Stage,
      `NavierTractionCapSource.free_surface.traction_cap.Field,
      `NavierTractionCapSource.free_surface.traction_cap.Refusal,
      `NavierTractionCapSource.free_surface.traction_cap.RawRatio,
      `NavierTractionCapSource.free_surface.traction_cap.Parameters,
      `NavierTractionCapSource.free_surface.traction_cap.StationaryWitness,
      `NavierTractionCapSource.free_surface.traction_cap.Accuracy,
      `NavierTractionCapSource.free_surface.traction_cap.Checked,
      `NavierTractionCapSource.free_surface.traction_cap.arithmetic.LIMBS,
      `NavierTractionCapSource.reference.Register.mul_word_loop.body,
      `NavierTractionCapSource.reference.Register.mul_word_loop,
      `NavierTractionCapSource.reference.Register.mul_word,
      `NavierTractionCapSource.reference.Register.from_limbs,
      `NavierTractionCapSource.free_surface.traction_cap.arithmetic.product_loop.body,
      `NavierTractionCapSource.free_surface.traction_cap.arithmetic.product_loop,
      `NavierTractionCapSource.free_surface.traction_cap.arithmetic.product,
      `NavierTractionCapSource.reference.Register.overflowing_add_loop.body,
      `NavierTractionCapSource.reference.Register.overflowing_add_loop,
      `NavierTractionCapSource.reference.Register.overflowing_add,
      `NavierTractionCapSource.reference.Register.Insts.CoreCloneClone.clone,
      `NavierTractionCapSource.free_surface.traction_cap.arithmetic.add,
      `NavierTractionCapSource.reference.Register.impl.limbs,
      `NavierTractionCapSource.free_surface.traction_cap.arithmetic.compare_loop.body,
      `NavierTractionCapSource.free_surface.traction_cap.arithmetic.compare_loop,
      `NavierTractionCapSource.free_surface.traction_cap.arithmetic.compare,
      `NavierTractionCapSource.free_surface.traction_cap.Checked.impl.witness,
      `NavierTractionCapSource.free_surface.traction_cap.Checked.impl.accuracy,
      `NavierTractionCapSource.free_surface.traction_cap.Checked.height_upper,
      `NavierTractionCapSource.free_surface.traction_cap.Checked.radius_upper,
      `NavierTractionCapSource.free_surface.traction_cap.validate,
      `NavierTractionCapSource.free_surface.traction_cap.at_least,
      `NavierTractionCapSource.free_surface.traction_cap.initial_power,
      `NavierTractionCapSource.free_surface.traction_cap.cap_forcing,
      `NavierTractionCapSource.free_surface.traction_cap.radius,
      `NavierTractionCapSource.free_surface.traction_cap.height,
      `NavierTractionCapSource.free_surface.traction_cap.check_stationary]
    let generatedTypeRoots : List Name := [
      `NavierTractionCapSource.free_surface.traction_cap.Stage,
      `NavierTractionCapSource.free_surface.traction_cap.Field,
      `NavierTractionCapSource.free_surface.traction_cap.Refusal,
      `NavierTractionCapSource.free_surface.traction_cap.RawRatio,
      `NavierTractionCapSource.free_surface.traction_cap.Parameters,
      `NavierTractionCapSource.free_surface.traction_cap.StationaryWitness,
      `NavierTractionCapSource.free_surface.traction_cap.Accuracy,
      `NavierTractionCapSource.free_surface.traction_cap.Checked]
    let composed : List (Name × List Name) := [
      (`Navier.TractionCap.Witness.check_success, [
        `NavierTractionCapSource.free_surface.traction_cap.check_stationary,
        `NavierTractionCapSource.free_surface.traction_cap.initial_power,
        `NavierTractionCapSource.free_surface.traction_cap.cap_forcing,
        `NavierTractionCapSource.free_surface.traction_cap.radius,
        `NavierTractionCapSource.free_surface.traction_cap.height,
        `NavierTractionCapSource.free_surface.traction_cap.arithmetic.product,
        `NavierTractionCapSource.free_surface.traction_cap.arithmetic.add,
        `NavierTractionCapSource.free_surface.traction_cap.arithmetic.compare,
        `NavierTractionCapSource.reference.Register.mul_word,
        `NavierTractionCapSource.reference.Register.overflowing_add]),
      (`Navier.TractionCap.Witness.checked_radius_bound, [
        `NavierTractionCapSource.free_surface.traction_cap.check_stationary,
        `NavierTractionCapSource.free_surface.traction_cap.initial_power,
        `NavierTractionCapSource.free_surface.traction_cap.cap_forcing,
        `NavierTractionCapSource.free_surface.traction_cap.radius,
        `NavierTractionCapSource.free_surface.traction_cap.height,
        `NavierTractionCapSource.free_surface.traction_cap.arithmetic.product,
        `NavierTractionCapSource.free_surface.traction_cap.arithmetic.add,
        `NavierTractionCapSource.free_surface.traction_cap.arithmetic.compare,
        `NavierTractionCapSource.reference.Register.mul_word,
        `NavierTractionCapSource.reference.Register.overflowing_add,
        `Navier.TractionCap.Witness.check_success,
        `Navier.Semantics.TractionCap.PolynomialWitness.square_radius_bound]),
      (`Navier.TractionCap.Witness.checked_height_bound, [
        `NavierTractionCapSource.free_surface.traction_cap.check_stationary,
        `NavierTractionCapSource.free_surface.traction_cap.initial_power,
        `NavierTractionCapSource.free_surface.traction_cap.cap_forcing,
        `NavierTractionCapSource.free_surface.traction_cap.radius,
        `NavierTractionCapSource.free_surface.traction_cap.height,
        `NavierTractionCapSource.free_surface.traction_cap.arithmetic.product,
        `NavierTractionCapSource.free_surface.traction_cap.arithmetic.add,
        `NavierTractionCapSource.free_surface.traction_cap.arithmetic.compare,
        `NavierTractionCapSource.reference.Register.mul_word,
        `NavierTractionCapSource.reference.Register.overflowing_add,
        `Navier.TractionCap.Witness.check_success,
        `Navier.Semantics.TractionCap.PolynomialWitness.height_bound]),
      (`Navier.TractionCap.Witness.checked_strict_accuracy, [
        `NavierTractionCapSource.free_surface.traction_cap.check_stationary,
        `NavierTractionCapSource.free_surface.traction_cap.initial_power,
        `NavierTractionCapSource.free_surface.traction_cap.cap_forcing,
        `NavierTractionCapSource.free_surface.traction_cap.radius,
        `NavierTractionCapSource.free_surface.traction_cap.height,
        `NavierTractionCapSource.free_surface.traction_cap.arithmetic.product,
        `NavierTractionCapSource.free_surface.traction_cap.arithmetic.add,
        `NavierTractionCapSource.free_surface.traction_cap.arithmetic.compare,
        `NavierTractionCapSource.reference.Register.mul_word,
        `NavierTractionCapSource.reference.Register.overflowing_add,
        `Navier.TractionCap.Witness.checked_height_bound]),
      (`Navier.TractionCap.Witness.witness_accessor, [
        `NavierTractionCapSource.free_surface.traction_cap.Checked.impl.witness]),
      (`Navier.TractionCap.Witness.accuracy_accessor, [
        `NavierTractionCapSource.free_surface.traction_cap.Checked.impl.accuracy]),
      (`Navier.TractionCap.Witness.height_accessor, [
        `NavierTractionCapSource.free_surface.traction_cap.Checked.height_upper]),
      (`Navier.TractionCap.Witness.radius_accessor, [
        `NavierTractionCapSource.free_surface.traction_cap.Checked.radius_upper]),
      (`Navier.TractionCap.Regressions.source_success, [
        `NavierTractionCapSource.free_surface.traction_cap.check_stationary]),
      (`Navier.TractionCap.Regressions.source_refusal, [
        `NavierTractionCapSource.free_surface.traction_cap.check_stationary]),
      (`Navier.TractionCap.Regressions.source_tolerance_equality, [
        `NavierTractionCapSource.free_surface.traction_cap.check_stationary]),
      (`Navier.TractionCap.Regressions.source_radius_getter, [
        `NavierTractionCapSource.free_surface.traction_cap.Checked.radius_upper]),
      (`Navier.Semantics.TractionCapBoundary.stationary_all_graphs_cap, [
        `Navier.Semantics.TractionCapBoundary.integral_boundary_norm_sq_le_cap,
        `Navier.Semantics.TractionCapBoundary.boundary_norm_sq_le_cap]),
      (`Navier.TractionCap.OpticalHeight.returned_input_identity, [
        `NavierTractionCapSource.free_surface.traction_cap.check_stationary,
        `Navier.TractionCap.Witness.check_success]),
      (`Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.physical_square_integral, [
        `Navier.TractionCap.OpticalHeight.terminalGraph,
        `Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint,
        `Navier.Semantics.FreeSurfaceOpticalHeight.physicalCell,
        `Navier.Semantics.FreeSurfaceOpticalHeight.fundamentalArea,
        `Navier.Semantics.FreeSurfaceOpticalHeight.normalized_integral_eq_physicalCell,
        `Navier.Semantics.TractionCapStationaryMoments.area]),
      (`Navier.TractionCap.OpticalHeight.checked_uniform_height, [
        `NavierTractionCapSource.free_surface.traction_cap.check_stationary,
        `Navier.TractionCap.Witness.check_success,
        `Navier.TractionCap.Witness.checked_radius_bound,
        `Navier.TractionCap.OpticalHeight.terminalGraph,
        `Navier.TractionCap.OpticalHeight.uniformUpper,
        `Navier.TractionCap.OpticalHeight.TerminalSpatialPremises,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_sqrt_energy,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_energy,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_lipschitz,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_envelope,
        `Navier.Semantics.FreeSurfaceOpticalHeight.disk_pairing_le,
        `Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_l2_norm,
        `Navier.Semantics.FreeSurfaceOpticalHeight.normalized_square_bound_of_energy,
        `Navier.Semantics.TractionCapStationaryMoments.area]),
      (`Navier.TractionCap.OpticalHeight.checked_uniform_height_of_trace_korn, [
        `NavierTractionCapSource.free_surface.traction_cap.check_stationary,
        `Navier.TractionCap.Witness.check_success,
        `Navier.TractionCap.Witness.checked_radius_bound,
        `Navier.TractionCap.OpticalHeight.terminalGraph,
        `Navier.TractionCap.OpticalHeight.uniformUpper,
        `Navier.TractionCap.OpticalHeight.TerminalSpatialPremises,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_sqrt_energy,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_energy,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_lipschitz,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_envelope,
        `Navier.Semantics.FreeSurfaceOpticalHeight.disk_pairing_le,
        `Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_l2_norm,
        `Navier.Semantics.FreeSurfaceOpticalHeight.normalized_square_bound_of_energy,
        `Navier.Semantics.TractionCapStationaryMoments.area,
        `Navier.TractionCap.OpticalHeight.checked_uniform_height,
        `Navier.TractionCap.Work.WorkPremises.toEvolutionPremises_of_trace_korn,
        `Navier.Semantics.TractionCapWork.work_fourth_of_trace_korn,
        `Navier.Semantics.TractionCapWork.stationary_forcing_of_work]),
      (`Navier.TractionCap.OpticalGeometry.candidate_graph_admission, [
        `Navier.TractionCap.OpticalGeometry.CameraPremises,
        `Navier.TractionCap.OpticalHeight.TerminalSpatialPremises,
        `Navier.TractionCap.OpticalHeight.uniformUpper,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission]),
      (`Navier.TractionCap.OpticalGeometry.actual_graph_admission, [
        `NavierTractionCapSource.free_surface.traction_cap.check_stationary,
        `Navier.TractionCap.Witness.check_success,
        `Navier.TractionCap.Witness.checked_radius_bound,
        `Navier.TractionCap.OpticalHeight.terminalGraph,
        `Navier.TractionCap.OpticalHeight.uniformUpper,
        `Navier.TractionCap.OpticalHeight.TerminalSpatialPremises,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_sqrt_energy,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_energy,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_lipschitz,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_envelope,
        `Navier.Semantics.FreeSurfaceOpticalHeight.disk_pairing_le,
        `Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_l2_norm,
        `Navier.Semantics.FreeSurfaceOpticalHeight.normalized_square_bound_of_energy,
        `Navier.Semantics.TractionCapStationaryMoments.area,
        `Navier.TractionCap.OpticalGeometry.CameraPremises,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission]),
      (`Navier.TractionCap.OpticalGeometry.checked_primary_displacement, [
        `NavierTractionCapSource.free_surface.traction_cap.check_stationary,
        `Navier.TractionCap.Witness.check_success,
        `Navier.TractionCap.Witness.checked_radius_bound,
        `Navier.TractionCap.OpticalHeight.terminalGraph,
        `Navier.TractionCap.OpticalHeight.uniformUpper,
        `Navier.TractionCap.OpticalHeight.TerminalSpatialPremises,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_sqrt_energy,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_energy,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_lipschitz,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_envelope,
        `Navier.Semantics.FreeSurfaceOpticalHeight.disk_pairing_le,
        `Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_l2_norm,
        `Navier.Semantics.FreeSurfaceOpticalHeight.normalized_square_bound_of_energy,
        `Navier.Semantics.TractionCapStationaryMoments.area,
        `Navier.TractionCap.OpticalGeometry.CameraPremises,
        `Navier.TractionCap.OpticalGeometry.candidate_graph_admission,
        `Navier.TractionCap.OpticalGeometry.actual_graph_admission,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.primary_height_displacement,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.primary_horizontal_displacement,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.primary_point_displacement]),
      (`Navier.TractionCap.OpticalGeometry.checked_complete_branches, [
        `NavierTractionCapSource.free_surface.traction_cap.check_stationary,
        `Navier.TractionCap.Witness.check_success,
        `Navier.TractionCap.Witness.checked_radius_bound,
        `Navier.TractionCap.OpticalHeight.terminalGraph,
        `Navier.TractionCap.OpticalHeight.uniformUpper,
        `Navier.TractionCap.OpticalHeight.TerminalSpatialPremises,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_sqrt_energy,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_energy,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_lipschitz,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_envelope,
        `Navier.Semantics.FreeSurfaceOpticalHeight.disk_pairing_le,
        `Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_l2_norm,
        `Navier.Semantics.FreeSurfaceOpticalHeight.normalized_square_bound_of_energy,
        `Navier.Semantics.TractionCapStationaryMoments.area,
        `Navier.TractionCap.OpticalGeometry.CameraPremises,
        `Navier.TractionCap.OpticalGeometry.candidate_graph_admission,
        `Navier.TractionCap.OpticalGeometry.actual_graph_admission,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission,
        `Navier.TractionCap.OpticalGeometry.checked_complete_branch,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.complete_branch_of_admissions,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.complete_branch_of_boxes,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.SceneBounds,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.sceneEvent,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.frontFacing,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.onEmitter,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.inRectangle,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.reflected_graph_clearance,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.incoming_emitter_excluded,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.reflected_emitter_support,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.carrier_root,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.carrier_unique,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.reflected_carrier_horizon,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.slope_norm_of_gradient,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.reflection_enclosure,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.reflection_component_enclosure,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.primary_first,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.incoming_graph_unique,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.primary_onGraph]),
      (`Navier.TractionCap.OpticalRegressions.actual_zero_source_call, [
        `NavierTractionCapSource.free_surface.traction_cap.check_stationary,
        `Navier.TractionCap.OpticalRegressions.Fixture.zeroInput,
        `Navier.TractionCap.OpticalRegressions.Fixture.zeroOut]),
      (`Navier.TractionCap.OpticalRegressions.actual_nonzero_source_call, [
        `NavierTractionCapSource.free_surface.traction_cap.check_stationary,
        `Navier.TractionCap.OpticalRegressions.Fixture.nonzeroInput,
        `Navier.TractionCap.OpticalRegressions.Fixture.nonzeroOut]),
      (`Navier.TractionCap.OpticalRegressions.inconclusive_nonzero_uniform_height_stays_sound, [
        `NavierTractionCapSource.free_surface.traction_cap.check_stationary,
        `Navier.TractionCap.Witness.check_success,
        `Navier.TractionCap.Witness.checked_radius_bound,
        `Navier.TractionCap.OpticalHeight.terminalGraph,
        `Navier.TractionCap.OpticalHeight.uniformUpper,
        `Navier.TractionCap.OpticalHeight.TerminalSpatialPremises,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_sqrt_energy,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_energy,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_lipschitz,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_envelope,
        `Navier.Semantics.FreeSurfaceOpticalHeight.disk_pairing_le,
        `Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_l2_norm,
        `Navier.Semantics.FreeSurfaceOpticalHeight.normalized_square_bound_of_energy,
        `Navier.Semantics.TractionCapStationaryMoments.area,
        `Navier.TractionCap.OpticalHeight.checked_uniform_height,
        `Navier.TractionCap.OpticalRegressions.actual_nonzero_source_call]),
      (`Navier.TractionCap.OpticalRegressions.actual_checker_nonzero_perspective_branches, [
        `NavierTractionCapSource.free_surface.traction_cap.check_stationary,
        `Navier.TractionCap.Witness.check_success,
        `Navier.TractionCap.Witness.checked_radius_bound,
        `Navier.TractionCap.OpticalHeight.terminalGraph,
        `Navier.TractionCap.OpticalHeight.uniformUpper,
        `Navier.TractionCap.OpticalHeight.TerminalSpatialPremises,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_sqrt_energy,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_energy,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_lipschitz,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_envelope,
        `Navier.Semantics.FreeSurfaceOpticalHeight.disk_pairing_le,
        `Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_l2_norm,
        `Navier.Semantics.FreeSurfaceOpticalHeight.normalized_square_bound_of_energy,
        `Navier.Semantics.TractionCapStationaryMoments.area,
        `Navier.TractionCap.OpticalGeometry.CameraPremises,
        `Navier.TractionCap.OpticalGeometry.candidate_graph_admission,
        `Navier.TractionCap.OpticalGeometry.actual_graph_admission,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission,
        `Navier.TractionCap.OpticalGeometry.checked_complete_branch,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.complete_branch_of_admissions,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.complete_branch_of_boxes,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.SceneBounds,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.sceneEvent,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.frontFacing,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.onEmitter,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.inRectangle,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.reflected_graph_clearance,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.incoming_emitter_excluded,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.reflected_emitter_support,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.carrier_root,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.carrier_unique,
        `Navier.Semantics.FreeSurfaceOpticalConeScene.reflected_carrier_horizon,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.slope_norm_of_gradient,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.reflection_enclosure,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.reflection_component_enclosure,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.primary_first,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.incoming_graph_unique,
        `Navier.TractionCap.OpticalGeometry.checked_complete_branches,
        `Navier.TractionCap.OpticalRegressions.actual_zero_source_call,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.primary_onGraph]),
      (`Navier.TractionCap.OpticalRegressions.same_box_primary_displacement_zero, [
        `NavierTractionCapSource.free_surface.traction_cap.check_stationary,
        `Navier.TractionCap.Witness.check_success,
        `Navier.TractionCap.Witness.checked_radius_bound,
        `Navier.TractionCap.OpticalHeight.terminalGraph,
        `Navier.TractionCap.OpticalHeight.uniformUpper,
        `Navier.TractionCap.OpticalHeight.TerminalSpatialPremises,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_sqrt_energy,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_energy,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_lipschitz,
        `Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_envelope,
        `Navier.Semantics.FreeSurfaceOpticalHeight.disk_pairing_le,
        `Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_l2_norm,
        `Navier.Semantics.FreeSurfaceOpticalHeight.normalized_square_bound_of_energy,
        `Navier.Semantics.TractionCapStationaryMoments.area,
        `Navier.TractionCap.OpticalGeometry.CameraPremises,
        `Navier.TractionCap.OpticalGeometry.candidate_graph_admission,
        `Navier.TractionCap.OpticalGeometry.actual_graph_admission,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.primary_height_displacement,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.primary_horizontal_displacement,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.primary_point_displacement,
        `Navier.TractionCap.OpticalGeometry.checked_primary_displacement,
        `Navier.TractionCap.OpticalRegressions.actual_zero_source_call]),
      (`Navier.Semantics.FreeSurfaceOpticalHeight.diskAverage_eq_physical_average, [
        `Navier.Semantics.FreeSurfaceOpticalHeight.diskAverage,
        `Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel,
        `Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint,
        `Navier.Semantics.TractionCapStationaryMoments.area]),
      (`Navier.Semantics.FreeSurfacePerspectiveCamera.primary_on_incoming, [
        `Navier.Semantics.FreeSurfacePerspectiveCamera.primaryPoint,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.primaryParameter,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.primaryHeight,
        `Navier.Semantics.FreeSurfacePerspectiveCamera.incoming_eq_lift]),
      (`Navier.Semantics.FreeSurfaceOpticalHeight.physical_disk_volume, [
        `EuclideanSpace.volume_ball_fin_two]),
      (`Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk_image_physical, [
        `Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk_physical_mem,
        `Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint,
        `Navier.Semantics.FreeSurfaceOpticalHeight.angularPoint,
        `Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint_angularPoint,
        `Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk])]
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    let owned := (env.constants.toList.filterMap fun (constantName, _) => do
      let index ← env.getModuleIdxFor? constantName
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some constantName else none).mergeSort
        (fun a b => a.toString ≤ b.toString)
    unless !owned.isEmpty do throwError "empty traction-cap audit"
    for moduleName in modules do
      unless owned.any (fun constantName => match env.getModuleIdxFor? constantName with
        | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "owned module absent {moduleName}"
    for root in sourceRoots do
      unless owned.contains root do throwError "source root outside owned inventory {root}"
    let compilerCompanions : List (Name × Name) := []
    let companionNames := compilerCompanions.map Prod.fst
    let logicalRoots := owned.filter (fun constantName => !companionNames.contains constantName)
    let guards := logicalRoots.filter (fun constantName => !constantName.isInternal)
    let allOwned ← match reachable env owned with
      | .ok names => pure names
      | .error error => throwError error
    let logicalAll ← match reachable env logicalRoots with
      | .ok names => pure names
      | .error error => throwError error
    for constantName in logicalAll.toList do
      let some info := env.find? constantName | throwError "missing logical dependency {constantName}"
      unless !info.isUnsafe && !info.isPartial do
        throwError "unsafe or partial logical dependency {constantName}"
    let mut companions : Array Json := #[]
    for (companion, original) in compilerCompanions do
      unless owned.contains companion && owned.contains original do
        throwError "missing exact compiler companion or original {companion}"
      unless !logicalAll.contains companion do
        throwError "compiler companion in logical type/value closure {companion}"
      let some companionInfo := env.find? companion | throwError "missing compiler companion {companion}"
      let some originalInfo := env.find? original | throwError "missing compiler original {original}"
      unless companionInfo.isPartial && !companionInfo.isUnsafe &&
          !originalInfo.isPartial && !originalInfo.isUnsafe do
        throwError "unexpected compiler companion safety {companion}"
      unless companionInfo.type == originalInfo.type &&
          companionInfo.levelParams == originalInfo.levelParams &&
          env.getModuleIdxFor? companion == env.getModuleIdxFor? original do
        throwError "compiler companion signature or owner mismatch {companion}"
      let some value := companionInfo.value? (allowOpaque := true) |
        throwError "compiler companion body unavailable {companion}"
      companions := companions.push (Json.mkObj [
        ("name", toJson companion.toString), ("original", toJson original.toString),
        ("kind", toJson (kind companionInfo)), ("is_unsafe", toJson companionInfo.isUnsafe),
        ("is_partial", toJson companionInfo.isPartial), ("absent_from_logical_closures", toJson true),
        ("type_expression", toJson (reprStr companionInfo.type)),
        ("value_expression", toJson (reprStr value)),
        ("type_fingerprint", toJson (toString companionInfo.type.hash)),
        ("value_fingerprint", toJson (toString value.hash))])
    let mut graph : Std.HashMap Name (List Name) := {}
    for constantName in allOwned.toList do
      let some info := env.find? constantName | throwError "missing graph dependency {constantName}"
      graph := graph.insert constantName (typeValue info).toList
    let mut missingContacts : Array String := #[]
    for (root, contacts) in composed do
      unless !contacts.isEmpty do throwError "empty traction-cap source-contact requirement {root}"
      let all ← match reachableCached graph [root] with
        | .ok names => pure names
        | .error error => throwError error
      for contact in contacts do
        unless all.contains contact do
          missingContacts := missingContacts.push s!"public theorem {root} misses contact {contact}"
    unless missingContacts.isEmpty do
      throwError "{String.intercalate "; " missingContacts.toList}"
    let mut inventory : Array Json := #[]
    for constantName in owned do
      let some info := env.find? constantName | throwError "missing owned declaration {constantName}"
      unless companionNames.contains constantName || (!info.isUnsafe && !info.isPartial) do
        throwError "unsafe or partial owned declaration {constantName}"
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
        ("is_partial", toJson info.isPartial), ("value_available", toJson value.isSome),
        ("is_logical_root", toJson (logicalRoots.contains constantName))])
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
      if sourceRoots.contains root then
        if generatedTypeRoots.contains root then
          match info with
          | .inductInfo _ => pure ()
          | _ => throwError "not an emitted inductive {root}"
        else unless isDefinition do throwError "not an emitted definition {root}"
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
      ("status", toJson "strict-free-surface-traction-cap-optical-type-and-value-dependencies"),
      ("checks_type_and_value_dependencies", toJson true),
      ("guard_roots", toJson (guards.map Name.toString)), ("owned_modules", toJson modules),
      ("source_roots", toJson (sourceRoots.map Name.toString)),
      ("logical_roots", toJson (logicalRoots.map Name.toString)),
      ("compiler_companions", Json.arr companions),
      ("logical_union_transitive_type_and_value_constants", toJson (logicalAll.toList.map Name.toString)),
      ("generated_type_roots", toJson (generatedTypeRoots.map Name.toString)),
      ("owned_declarations", Json.arr inventory), ("opaque_dependencies", Json.arr opaques),
      ("roots", Json.arr rows),
      ("union_transitive_type_and_value_constants", toJson (allOwned.toList.map Name.toString)),
      ("actual_import_modules", toJson (env.header.moduleNames.toList.map Name.toString |>.mergeSort (· ≤ ·))),
      ("composed_root_reachability", toJson (composed.map fun (root, required) => Json.mkObj [
        ("root", toJson root.toString), ("required_contacts", toJson (required.map Name.toString))]))]
    if let some destination ← liftIO (IO.getEnv "NAVIER_FREE_SURFACE_TRACTION_CAP_OPTICAL_DEPENDENCY_REPORT") then
      let file := System.FilePath.mk destination
      unless file.isAbsolute do throwError "dependency report must be absolute"
      if ← liftIO file.pathExists then throwError "dependency report already exists"
      liftIO (IO.FS.writeFile file report.compress)

#audit_traction_cap_optical

end Navier.TractionCapOpticalAudit

-- Exact guards for every public logical declaration in the owned inventory.

/-- info: 'Aeneas.Std.Array.make.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Aeneas.Std.Array.make.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.carrier_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.carrier_positive

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.carrier_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.carrier_unique

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.casesOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.casesOn

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.departure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.departure

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.emitter_orientation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.emitter_orientation

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.finite_horizon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.finite_horizon

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.mk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.mk

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.normal_meaning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.normal_meaning

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.normal_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.normal_unit

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.outgoing_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.outgoing_first

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.physical_emitter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.physical_emitter

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.primary_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.primary_first

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.primary_graph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.primary_graph

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.primary_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.primary_positive

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.rec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.rec

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.recOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.recOn

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.reflection_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.reflection_unit

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.view_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.CompleteBranch.view_unit

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.casesOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.casesOn

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.ctorIdx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.ctorIdx

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.height

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.lower

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.mk

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.mk.inj

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.mk.injEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.mk.injEq

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.mk.noConfusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.mk.noConfusion

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.mk.sizeOf_spec

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.noConfusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.noConfusion

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.noConfusionType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.noConfusionType

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.orientation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.orientation

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.rec

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.recOn

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Emitter.upper

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.casesOn' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.casesOn

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.ctorElim' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.ctorElim

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.ctorElimType' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.ctorElimType

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.ctorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.ctorIdx

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.downward' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.downward

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.downward.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.downward.elim

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.downward.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.downward.sizeOf_spec

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.noConfusion

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.noConfusionType' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.noConfusionType

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.ofNat' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.ofNat

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.ofNat_ctorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.ofNat_ctorIdx

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.rec' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.rec

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.recOn' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.recOn

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.toCtorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.toCtorIdx

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.upward' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.upward

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.upward.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.upward.elim

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.upward.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.Orientation.upward.sizeOf_spec

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.SceneBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.SceneBounds

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.SceneBounds.above_graph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.SceneBounds.above_graph

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.SceneBounds.casesOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.SceneBounds.casesOn

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.SceneBounds.downward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.SceneBounds.downward

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.SceneBounds.incoming_clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.SceneBounds.incoming_clear

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.SceneBounds.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.SceneBounds.mk

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.SceneBounds.rec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.SceneBounds.rec

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.SceneBounds.recOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.SceneBounds.recOn

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.SceneBounds.strict_margin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.SceneBounds.strict_margin

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.SceneBounds.support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.SceneBounds.support

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.carrierParameter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.carrierParameter

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.carrierParameter.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.carrierParameter.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.carrier_conditioning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.carrier_conditioning

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.carrier_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.carrier_root

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.carrier_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.carrier_unique

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.complete_branch_of_admissions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.complete_branch_of_admissions

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.complete_branch_of_boxes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.complete_branch_of_boxes

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.cone_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.cone_positive

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.directionLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.directionLower

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.directionLower.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.directionLower.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.directionUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.directionUpper

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.directionUpper.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.directionUpper.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.frontFacing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.frontFacing

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.frontFacing.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.frontFacing.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.frontFacing.match_1' does not depend on any axioms -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.frontFacing.match_1

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.graph_clearance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.graph_clearance

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.horizon

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.inRectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.inRectangle

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.inRectangle.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.inRectangle.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.incoming_emitter_excluded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.incoming_emitter_excluded

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.instDecidableEqOrientation' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.instDecidableEqOrientation

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.onEmitter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.onEmitter

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.onEmitter.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.onEmitter.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.outgoing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.outgoing

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.outgoing.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.outgoing.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.outgoing_horizontal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.outgoing_horizontal

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.outgoing_vertical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.outgoing_vertical

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.outgoing_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.outgoing_zero

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.reflected_carrier_horizon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.reflected_carrier_horizon

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.reflected_carrier_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.reflected_carrier_positive

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.reflected_emitter_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.reflected_emitter_support

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.reflected_graph_clearance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.reflected_graph_clearance

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.reflected_vertical_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.reflected_vertical_pos

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.reflection_margin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.reflection_margin

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeScene.sceneEvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeScene.sceneEvent

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.bump' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.bump

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.bump.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.bump.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.bump_gradient_at_launch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.bump_gradient_at_launch

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.bump_height_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.bump_height_bounds

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.bump_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.bump_lipschitz

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.camera' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.camera

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.camera.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.camera.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.camera_nonzero_perspective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.camera_nonzero_perspective

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.closed_support_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.closed_support_edge

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.computed_margin_equality_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.computed_margin_equality_refused

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.emitter_strictly_between' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.emitter_strictly_between

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.exact_launch_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.exact_launch_root

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.finite_patch_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.finite_patch_bounds

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.flat

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.flat.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.flat.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.flat_admission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.flat_admission

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.flat_primary_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.flat_primary_height

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.flat_primary_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.flat_primary_point

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.incoming_patch_interception' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.incoming_patch_interception

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.incoming_patch_miss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.incoming_patch_miss

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.interceptingPatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.interceptingPatch

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.interceptingPatch.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.interceptingPatch.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.patch

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.patch.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.patch.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.perspective_complete_branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.perspective_complete_branch

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.remoteCamera' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.remoteCamera

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.remoteCamera.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.remoteCamera.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.remote_margin_missing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.remote_margin_missing

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.remote_primary_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.remote_primary_first

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.remote_rehit_without_margin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.remote_rehit_without_margin

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.strict_margin_equality_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.strict_margin_equality_refused

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.touchingPatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.touchingPatch

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.touchingPatch.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.touchingPatch.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.touching_camera_start_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.touching_camera_start_refused

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.upward_orientation_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.upward_orientation_refused

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.PeriodicAngular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.PeriodicAngular

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.PeriodicPhysical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.PeriodicPhysical

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk_area

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk_image_physical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk_image_physical

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk_measurable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk_measurable

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk_physical_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk_physical_mem

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk_subset_centeredCell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk_subset_centeredCell

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk_volume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.angularDisk_volume

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.angularPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.angularPoint

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.angularPoint.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.angularPoint.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.angularPoint_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.angularPoint_continuous

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.angularPoint_physicalPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.angularPoint_physicalPoint

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.axis

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.axis.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.axis.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.diskAverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.diskAverage

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.diskAverage.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.diskAverage.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.diskAverage_eq_physical_average' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.diskAverage_eq_physical_average

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_l2_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_l2_norm

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_mass

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_memLp

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_square_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.diskKernel_square_integral

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.disk_pairing_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.disk_pairing_le

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.errorRMS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.errorRMS

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.errorRMS.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.errorRMS.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.fundamentalArea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.fundamentalArea

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.fundamentalArea.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.fundamentalArea.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.fundamentalArea_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.fundamentalArea_pos

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.integral_translate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.integral_translate

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.lipschitz_of_gradient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.lipschitz_of_gradient

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.normalized_integral_eq_physicalCell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.normalized_integral_eq_physicalCell

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.normalized_square_bound_of_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.normalized_square_bound_of_energy

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.periodicAngular_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.periodicAngular_square

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.periodicPhysical_angular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.periodicPhysical_angular

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.periodicPhysical_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.periodicPhysical_sub

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.physicalCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.physicalCell

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.physicalCell.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.physicalCell.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.physicalCell_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.physicalCell_coordinates

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.physicalCell_measurable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.physicalCell_measurable

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint_add

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint_angularPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint_angularPoint

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint_apply

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint_continuous

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.physicalPoint_norm

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.physical_disk_volume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.physical_disk_volume

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.scaled_radius_coefficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.scaled_radius_coefficient

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.sqrt_fundamentalArea' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.sqrt_fundamentalArea

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.square_integral_translate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.square_integral_translate

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_envelope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_envelope

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_energy

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_lipschitz

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_sqrt_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.uniform_height_of_sqrt_energy

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeight.zero_error_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeight.zero_error_uniform

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.constant_error_rms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.constant_error_rms

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.constant_global_slope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.constant_global_slope

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.constant_periodic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.constant_periodic

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.constant_uniform_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.constant_uniform_bound

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.gradient_adapter_constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.gradient_adapter_constant

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.maximum_admissible_disk_has_mass_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.maximum_admissible_disk_has_mass_one

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.negative_constant_average_stays_negative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.negative_constant_average_stays_negative

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.physical_diagonal_uses_euclidean_distance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.physical_diagonal_uses_euclidean_distance

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.physical_scale_five_preserves_relative_disk_coefficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.physical_scale_five_preserves_relative_disk_coefficient

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.positive_radius_cannot_be_dropped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.positive_radius_cannot_be_dropped

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.signed_constants_keep_same_rms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.signed_constants_keep_same_rms

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.translated_constant_average_at_seam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.translated_constant_average_at_seam

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.translated_disk_area_at_seam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.translated_disk_area_at_seam

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.translated_disk_crosses_right_seam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.translated_disk_crosses_right_seam

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.two_axis_seam_energy_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.two_axis_seam_energy_invariant

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.zero_energy_with_admitted_slopes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.zero_energy_with_admitted_slopes

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.zero_error_is_pointwise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.zero_error_is_pointwise

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.zero_radius_has_zero_kernel_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.zero_radius_has_zero_kernel_mass

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.Camera' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.Camera

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.aperture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.aperture

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.casesOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.casesOn

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.ctorIdx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.ctorIdx

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.height

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.height_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.height_pos

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.mk

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.mk.congr_simp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.mk.congr_simp

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.mk.inj

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.mk.injEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.mk.injEq

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.mk.noConfusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.mk.noConfusion

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.mk.sizeOf_spec

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.noConfusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.noConfusion

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.noConfusionType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.noConfusionType

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.rec

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.recOn

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.sensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.Camera.sensor

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission.a0_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission.a0_nonneg

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission.below_camera' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission.below_camera

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission.casesOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission.casesOn

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission.contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission.contraction

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission.lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission.lipschitz

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission.lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission.lower_bound

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission.lower_le_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission.lower_le_upper

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission.mk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission.mk

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission.perspective_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission.perspective_bound

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission.rec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission.rec

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission.recOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission.recOn

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission.upper_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.GraphAdmission.upper_bound

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.coefficient_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.coefficient_bounds

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.coneCorrection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.coneCorrection

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.coneCorrection.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.coneCorrection.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.existsUnique_primary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.existsUnique_primary

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.exists_primary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.exists_primary

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.horizontalUpper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.horizontalUpper

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.horizontalUpper.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.horizontalUpper.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.horizontal_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.horizontal_lift

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.incoming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.incoming

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.incoming.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.incoming.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.incoming_eq_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.incoming_eq_lift

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.incoming_graph_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.incoming_graph_unique

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.jacobian_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.jacobian_pos

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.lift

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.lift.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.lift.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.lift_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.lift_norm_sq

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.lift_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.lift_sub

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.lift_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.lift_vertical

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.normal_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.normal_inner

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.normal_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.normal_norm

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.onGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.onGraph

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.onGraph.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.onGraph.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primaryHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primaryHeight

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primaryHeight.congr_simp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primaryHeight.congr_simp

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primaryHeight_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primaryHeight_spec

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primaryParameter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primaryParameter

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primaryParameter_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primaryParameter_pos

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primaryPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primaryPoint

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primaryPoint.congr_simp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primaryPoint.congr_simp

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primaryPoint.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primaryPoint.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primary_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primary_first

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primary_height_displacement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primary_height_displacement

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primary_horizontal_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primary_horizontal_box

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primary_horizontal_displacement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primary_horizontal_displacement

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primary_onGraph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primary_onGraph

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primary_on_incoming' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primary_on_incoming

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.primary_point_displacement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.primary_point_displacement

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.rayHorizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.rayHorizontal

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.rayHorizontal.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.rayHorizontal.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.rayHorizontal_distance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.rayHorizontal_distance

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.rayHorizontal_physical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.rayHorizontal_physical

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.rayHorizontal_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.rayHorizontal_sub

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.raySlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.raySlope

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.raySlope.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.raySlope.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.raySlope_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.raySlope_norm

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.reflected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.reflected

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.reflected.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.reflected.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.reflected_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.reflected_norm

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.reflectionCoefficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.reflectionCoefficient

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.reflectionCoefficient.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.reflectionCoefficient.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.reflection_component_enclosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.reflection_component_enclosure

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.reflection_enclosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.reflection_enclosure

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.reflection_horizontal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.reflection_horizontal

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.reflection_vertical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.reflection_vertical

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.residual

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.residual.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.residual.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.residual_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.residual_continuous

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.residual_growth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.residual_growth

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.residual_strictMono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.residual_strictMono

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.slope_norm_of_gradient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.slope_norm_of_gradient

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.unitNormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.unitNormal

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.unitNormal.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.unitNormal.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.unitNormal_horizontal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.unitNormal_horizontal

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.unitNormal_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.unitNormal_norm

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.unitNormal_vertical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.unitNormal_vertical

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.unitNormal_view_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.unitNormal_view_inner

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.verticalLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.verticalLower

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.verticalLower.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.verticalLower.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.view

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.view.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.view.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.view_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.view_norm

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveCamera.view_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePerspectiveCamera.view_physical

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness.cap_forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness.cap_forcing

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness.cap_forcing_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness.cap_forcing_nonneg

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness.casesOn

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness.defect_cap_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness.defect_cap_nonneg

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness.density_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness.density_pos

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness.gravity_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness.gravity_pos

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness.height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness.height

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness.height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness.height_bound

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness.height_upper_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness.height_upper_nonneg

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness.horizon_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness.horizon_nonneg

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness.initial_power' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness.initial_power

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness.initial_power_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness.initial_power_nonneg

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness.initial_radius_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness.initial_radius_nonneg

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness.korn_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness.korn_nonneg

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness.mk

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness.observation_norm_squared_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness.observation_norm_squared_nonneg

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness.radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness.radius

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness.radius_upper_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness.radius_upper_nonneg

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness.rec

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness.recOn

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness.square_radius_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness.square_radius_bound

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness.square_radius_bound_of_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness.square_radius_bound_of_work

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness.viscosity_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness.viscosity_pos

/-- info: 'Navier.Semantics.TractionCap.capRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.capRate

/-- info: 'Navier.Semantics.TractionCap.capRate_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.capRate_cube

/-- info: 'Navier.Semantics.TractionCap.capRate_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.capRate_le

/-- info: 'Navier.Semantics.TractionCap.capRate_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.capRate_nonneg

/-- info: 'Navier.Semantics.TractionCap.korn_bound_of_polynomial_margin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.korn_bound_of_polynomial_margin

/-- info: 'Navier.Semantics.TractionCap.stationary_power_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.stationary_power_bound

/-- info: 'Navier.Semantics.TractionCap.stationary_square_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.stationary_square_bound

/-- info: 'Navier.Semantics.TractionCapBoundary.Cartesian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.Cartesian

/-- info: 'Navier.Semantics.TractionCapBoundary.Horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.Horizontal

/-- info: 'Navier.Semantics.TractionCapBoundary.boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.boundary

/-- info: 'Navier.Semantics.TractionCapBoundary.boundary.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.boundary.eq_1

/-- info: 'Navier.Semantics.TractionCapBoundary.boundary_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.boundary_horizontal

/-- info: 'Navier.Semantics.TractionCapBoundary.boundary_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.boundary_norm_sq

/-- info: 'Navier.Semantics.TractionCapBoundary.boundary_norm_sq_le_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.boundary_norm_sq_le_cap

/-- info: 'Navier.Semantics.TractionCapBoundary.boundary_norm_sq_le_cap_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.boundary_norm_sq_le_cap_ae

/-- info: 'Navier.Semantics.TractionCapBoundary.boundary_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.boundary_vertical

/-- info: 'Navier.Semantics.TractionCapBoundary.capSquared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.capSquared

/-- info: 'Navier.Semantics.TractionCapBoundary.capSquared.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.capSquared.eq_1

/-- info: 'Navier.Semantics.TractionCapBoundary.capSquared_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.capSquared_expand

/-- info: 'Navier.Semantics.TractionCapBoundary.capSquared_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.capSquared_mono

/-- info: 'Navier.Semantics.TractionCapBoundary.capSquared_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.capSquared_nonneg

/-- info: 'Navier.Semantics.TractionCapBoundary.cartesian_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.cartesian_norm_sq

/-- info: 'Navier.Semantics.TractionCapBoundary.horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.horizontal

/-- info: 'Navier.Semantics.TractionCapBoundary.horizontal.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.horizontal.eq_1

/-- info: 'Navier.Semantics.TractionCapBoundary.integral_boundary_norm_sq_le_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.integral_boundary_norm_sq_le_cap

/-- info: 'Navier.Semantics.TractionCapBoundary.jacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.jacobian

/-- info: 'Navier.Semantics.TractionCapBoundary.jacobian.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.jacobian.eq_1

/-- info: 'Navier.Semantics.TractionCapBoundary.normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.normal

/-- info: 'Navier.Semantics.TractionCapBoundary.normal.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.normal.eq_1

/-- info: 'Navier.Semantics.TractionCapBoundary.one_le_radiusJacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.one_le_radiusJacobian

/-- info: 'Navier.Semantics.TractionCapBoundary.radiusJacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.radiusJacobian

/-- info: 'Navier.Semantics.TractionCapBoundary.radiusJacobian.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.radiusJacobian.eq_1

/-- info: 'Navier.Semantics.TractionCapBoundary.radiusJacobian_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.radiusJacobian_mono

/-- info: 'Navier.Semantics.TractionCapBoundary.radiusJacobian_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.radiusJacobian_nonneg

/-- info: 'Navier.Semantics.TractionCapBoundary.radiusJacobian_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.radiusJacobian_sq

/-- info: 'Navier.Semantics.TractionCapBoundary.stationaryBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.stationaryBoundary

/-- info: 'Navier.Semantics.TractionCapBoundary.stationaryBoundary.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.stationaryBoundary.eq_1

/-- info: 'Navier.Semantics.TractionCapBoundary.stationaryBoundary_height_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.stationaryBoundary_height_independent

/-- info: 'Navier.Semantics.TractionCapBoundary.stationary_all_graphs_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundary.stationary_all_graphs_cap

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.DiskSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.DiskSpace

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.area_eq_normalized_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.area_eq_normalized_restrict

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.centeredCell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.centeredCell

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.centeredCell.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.centeredCell.eq_1

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.centeredCell_measurable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.centeredCell_measurable

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.disk

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.disk.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.disk.eq_1

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.disk_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.disk_area

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.disk_eq_euclidean_preimage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.disk_eq_euclidean_preimage

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.disk_isClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.disk_isClosed

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.disk_measurable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.disk_measurable

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.disk_subset_centeredCell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.disk_subset_centeredCell

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.disk_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.disk_volume

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.four_pi_le_observationNormSquared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.four_pi_le_observationNormSquared

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.kernel

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.kernel.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.kernel.eq_1

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.kernel_l2_norm_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.kernel_l2_norm_sq

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.kernel_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.kernel_mass

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.kernel_memLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.kernel_memLp

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.kernel_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.kernel_nonneg

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.kernel_square_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.kernel_square_integral

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.observation

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.observation.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.observation.eq_1

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.observationNormSquared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.observationNormSquared

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.observation_energy_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.observation_energy_bound

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.observation_eq_physical_average' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.observation_eq_physical_average

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.observation_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.observation_integrable

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.observation_pairing_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.observation_pairing_le

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.observation_square_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.observation_square_le

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.scalar_l2_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.scalar_l2_norm

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.scalar_l2_norm_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.scalar_l2_norm_sq

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.Point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryMoments.Point

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryMoments.area

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.area.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryMoments.area.eq_1

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.area_ae_patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryMoments.area_ae_patch

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.area_probability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryMoments.area_probability

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.axisMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryMoments.axisMeasure

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.axisMeasure.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryMoments.axisMeasure.eq_1

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.axisMeasure_ae_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryMoments.axisMeasure_ae_patch

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.axisMeasure_probability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryMoments.axisMeasure_probability

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.continuous_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryMoments.continuous_integrable

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.continuous_memLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryMoments.continuous_memLp

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.cosine_mean_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryMoments.cosine_mean_zero

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.cosine_square_mean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryMoments.cosine_square_mean

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.cosine_square_sine_fourth_mean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryMoments.cosine_square_sine_fourth_mean

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.cosine_square_sine_square_mean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryMoments.cosine_square_sine_square_mean

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.integral_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryMoments.integral_area

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.integral_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryMoments.integral_axis

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.integral_coordinate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryMoments.integral_coordinate

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryMoments.patch

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryMoments.period

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.period.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryMoments.period.eq_1

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.period_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryMoments.period_pos

/-- info: 'Navier.Semantics.TractionCapWork.boundary_work_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapWork.boundary_work_integrable

/-- info: 'Navier.Semantics.TractionCapWork.boundary_work_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapWork.boundary_work_le

/-- info: 'Navier.Semantics.TractionCapWork.cartesian_l2_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapWork.cartesian_l2_norm

/-- info: 'Navier.Semantics.TractionCapWork.cartesian_l2_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapWork.cartesian_l2_norm_sq

/-- info: 'Navier.Semantics.TractionCapWork.quartic_young' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapWork.quartic_young

/-- info: 'Navier.Semantics.TractionCapWork.stationary_boundary_work_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapWork.stationary_boundary_work_le

/-- info: 'Navier.Semantics.TractionCapWork.stationary_dissipation_bound_of_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapWork.stationary_dissipation_bound_of_work

/-- info: 'Navier.Semantics.TractionCapWork.stationary_forcing_of_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapWork.stationary_forcing_of_work

/-- info: 'Navier.Semantics.TractionCapWork.work_fourth_of_trace_korn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapWork.work_fourth_of_trace_korn

/-- info: 'Navier.TractionCap.Arithmetic.Natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Arithmetic.Natural

/-- info: 'Navier.TractionCap.Arithmetic.Reply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Arithmetic.Reply

/-- info: 'Navier.TractionCap.Arithmetic.Reply.match_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms Navier.TractionCap.Arithmetic.Reply.match_1

/-- info: 'Navier.TractionCap.Arithmetic.add_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Arithmetic.add_exact

/-- info: 'Navier.TractionCap.Arithmetic.add_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Arithmetic.add_spec

/-- info: 'Navier.TractionCap.Arithmetic.capacity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.TractionCap.Arithmetic.capacity

/-- info: 'Navier.TractionCap.Arithmetic.compare_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Arithmetic.compare_loop_spec

/-- info: 'Navier.TractionCap.Arithmetic.compare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Arithmetic.compare_spec

/-- info: 'Navier.TractionCap.Arithmetic.denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Arithmetic.denote

/-- info: 'Navier.TractionCap.Arithmetic.prefix_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Arithmetic.prefix_bound

/-- info: 'Navier.TractionCap.Arithmetic.prefix_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Arithmetic.prefix_succ

/-- info: 'Navier.TractionCap.Arithmetic.productPrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Arithmetic.productPrefix

/-- info: 'Navier.TractionCap.Arithmetic.productPrefix.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Arithmetic.productPrefix.eq_1

/-- info: 'Navier.TractionCap.Arithmetic.product_exact_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Arithmetic.product_exact_spec

/-- info: 'Navier.TractionCap.Arithmetic.product_loop_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Arithmetic.product_loop_exact

/-- info: 'Navier.TractionCap.Arithmetic.product_loop_exact.match_1_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Arithmetic.product_loop_exact.match_1_1

/-- info: 'Navier.TractionCap.Arithmetic.product_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Arithmetic.product_spec

/-- info: 'Navier.TractionCap.Numeric.CapCross' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.CapCross

/-- info: 'Navier.TractionCap.Numeric.CrossWitness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.CrossWitness

/-- info: 'Navier.TractionCap.Numeric.CrossWitness.cap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.CrossWitness.cap

/-- info: 'Navier.TractionCap.Numeric.CrossWitness.casesOn' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.CrossWitness.casesOn

/-- info: 'Navier.TractionCap.Numeric.CrossWitness.height' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.CrossWitness.height

/-- info: 'Navier.TractionCap.Numeric.CrossWitness.initial' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.CrossWitness.initial

/-- info: 'Navier.TractionCap.Numeric.CrossWitness.mk' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.CrossWitness.mk

/-- info: 'Navier.TractionCap.Numeric.CrossWitness.radius' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.CrossWitness.radius

/-- info: 'Navier.TractionCap.Numeric.CrossWitness.rec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.CrossWitness.rec

/-- info: 'Navier.TractionCap.Numeric.CrossWitness.recOn' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.CrossWitness.recOn

/-- info: 'Navier.TractionCap.Numeric.HeightCross' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.HeightCross

/-- info: 'Navier.TractionCap.Numeric.InitialCross' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.InitialCross

/-- info: 'Navier.TractionCap.Numeric.Polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.Polynomial

/-- info: 'Navier.TractionCap.Numeric.PositiveRatio' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.PositiveRatio

/-- info: 'Navier.TractionCap.Numeric.RadiusCross' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.RadiusCross

/-- info: 'Navier.TractionCap.Numeric.RawRatio' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.RawRatio

/-- info: 'Navier.TractionCap.Numeric.StationaryWitness' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.StationaryWitness

/-- info: 'Navier.TractionCap.Numeric.ValidInput' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.ValidInput

/-- info: 'Navier.TractionCap.Numeric.ValidInput.cap_forcing' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.ValidInput.cap_forcing

/-- info: 'Navier.TractionCap.Numeric.ValidInput.casesOn' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.ValidInput.casesOn

/-- info: 'Navier.TractionCap.Numeric.ValidInput.defect_cap' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.ValidInput.defect_cap

/-- info: 'Navier.TractionCap.Numeric.ValidInput.density' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.ValidInput.density

/-- info: 'Navier.TractionCap.Numeric.ValidInput.depth' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.ValidInput.depth

/-- info: 'Navier.TractionCap.Numeric.ValidInput.gravity' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.ValidInput.gravity

/-- info: 'Navier.TractionCap.Numeric.ValidInput.height_upper' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.ValidInput.height_upper

/-- info: 'Navier.TractionCap.Numeric.ValidInput.horizon' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.ValidInput.horizon

/-- info: 'Navier.TractionCap.Numeric.ValidInput.initial_power' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.ValidInput.initial_power

/-- info: 'Navier.TractionCap.Numeric.ValidInput.initial_radius' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.ValidInput.initial_radius

/-- info: 'Navier.TractionCap.Numeric.ValidInput.korn' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.ValidInput.korn

/-- info: 'Navier.TractionCap.Numeric.ValidInput.mk' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.ValidInput.mk

/-- info: 'Navier.TractionCap.Numeric.ValidInput.observation_norm_squared' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.ValidInput.observation_norm_squared

/-- info: 'Navier.TractionCap.Numeric.ValidInput.radius_upper' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.ValidInput.radius_upper

/-- info: 'Navier.TractionCap.Numeric.ValidInput.rec' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.ValidInput.rec

/-- info: 'Navier.TractionCap.Numeric.ValidInput.recOn' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.ValidInput.recOn

/-- info: 'Navier.TractionCap.Numeric.ValidInput.surface_tension' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.ValidInput.surface_tension

/-- info: 'Navier.TractionCap.Numeric.ValidInput.tolerance' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.ValidInput.tolerance

/-- info: 'Navier.TractionCap.Numeric.ValidInput.viscosity' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.ValidInput.viscosity

/-- info: 'Navier.TractionCap.Numeric.ValidRatio' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.ValidRatio

/-- info: 'Navier.TractionCap.Numeric.cap_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.cap_real

/-- info: 'Navier.TractionCap.Numeric.height_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.height_real

/-- info: 'Navier.TractionCap.Numeric.initial_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.initial_real

/-- info: 'Navier.TractionCap.Numeric.polynomial_of_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.polynomial_of_cross

/-- info: 'Navier.TractionCap.Numeric.radius_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.radius_real

/-- info: 'Navier.TractionCap.Numeric.ratioValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.ratioValue

/-- info: 'Navier.TractionCap.Numeric.ratioValue.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.ratioValue.eq_1

/-- info: 'Navier.TractionCap.Numeric.ratio_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.ratio_nonneg

/-- info: 'Navier.TractionCap.Numeric.ratio_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.ratio_pos

/-- info: 'Navier.TractionCap.OpticalGeometry.CameraPremises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalGeometry.CameraPremises

/-- info: 'Navier.TractionCap.OpticalGeometry.CameraPremises.a0_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalGeometry.CameraPremises.a0_nonneg

/-- info: 'Navier.TractionCap.OpticalGeometry.CameraPremises.below_camera' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalGeometry.CameraPremises.below_camera

/-- info: 'Navier.TractionCap.OpticalGeometry.CameraPremises.candidate_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalGeometry.CameraPremises.candidate_lower

/-- info: 'Navier.TractionCap.OpticalGeometry.CameraPremises.candidate_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalGeometry.CameraPremises.candidate_upper

/-- info: 'Navier.TractionCap.OpticalGeometry.CameraPremises.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalGeometry.CameraPremises.casesOn

/-- info: 'Navier.TractionCap.OpticalGeometry.CameraPremises.contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalGeometry.CameraPremises.contraction

/-- info: 'Navier.TractionCap.OpticalGeometry.CameraPremises.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalGeometry.CameraPremises.mk

/-- info: 'Navier.TractionCap.OpticalGeometry.CameraPremises.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalGeometry.CameraPremises.ordered

/-- info: 'Navier.TractionCap.OpticalGeometry.CameraPremises.perspective_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalGeometry.CameraPremises.perspective_bound

/-- info: 'Navier.TractionCap.OpticalGeometry.CameraPremises.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalGeometry.CameraPremises.rec

/-- info: 'Navier.TractionCap.OpticalGeometry.CameraPremises.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalGeometry.CameraPremises.recOn

/-- info: 'Navier.TractionCap.OpticalGeometry.actual_graph_admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalGeometry.actual_graph_admission

/-- info: 'Navier.TractionCap.OpticalGeometry.candidate_graph_admission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalGeometry.candidate_graph_admission

/-- info: 'Navier.TractionCap.OpticalGeometry.checked_complete_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalGeometry.checked_complete_branch

/-- info: 'Navier.TractionCap.OpticalGeometry.checked_complete_branches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalGeometry.checked_complete_branches

/-- info: 'Navier.TractionCap.OpticalGeometry.checked_primary_displacement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalGeometry.checked_primary_displacement

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.actual_periodic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.actual_periodic

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.actual_slope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.actual_slope

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.candidate_periodic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.candidate_periodic

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.candidate_slope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.candidate_slope

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.casesOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.casesOn

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.height_coercivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.height_coercivity

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.mk

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.physical_square_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.physical_square_integral

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.radius_period' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.radius_period

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.radius_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.radius_pos

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.rec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.rec

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.recOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.recOn

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.scale_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.scale_pos

/-- info: 'Navier.TractionCap.OpticalHeight.checked_uniform_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalHeight.checked_uniform_height

/-- info: 'Navier.TractionCap.OpticalHeight.checked_uniform_height_of_trace_korn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalHeight.checked_uniform_height_of_trace_korn

/-- info: 'Navier.TractionCap.OpticalHeight.returned_input_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalHeight.returned_input_identity

/-- info: 'Navier.TractionCap.OpticalHeight.terminalGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalHeight.terminalGraph

/-- info: 'Navier.TractionCap.OpticalHeight.terminalGraph.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalHeight.terminalGraph.eq_1

/-- info: 'Navier.TractionCap.OpticalHeight.uniformUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalHeight.uniformUpper

/-- info: 'Navier.TractionCap.OpticalHeight.uniformUpper.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalHeight.uniformUpper.eq_1

/-- info: 'Navier.TractionCap.OpticalHeight.uniformUpper_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalHeight.uniformUpper_nonnegative

/-- info: 'Navier.TractionCap.OpticalRegressions.Fixture.nonzeroInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalRegressions.Fixture.nonzeroInput

/-- info: 'Navier.TractionCap.OpticalRegressions.Fixture.nonzeroOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalRegressions.Fixture.nonzeroOut

/-- info: 'Navier.TractionCap.OpticalRegressions.Fixture.zeroInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalRegressions.Fixture.zeroInput

/-- info: 'Navier.TractionCap.OpticalRegressions.Fixture.zeroOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalRegressions.Fixture.zeroOut

/-- info: 'Navier.TractionCap.OpticalRegressions.actual_checker_nonzero_perspective_branches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalRegressions.actual_checker_nonzero_perspective_branches

/-- info: 'Navier.TractionCap.OpticalRegressions.actual_nonzero_source_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalRegressions.actual_nonzero_source_call

/-- info: 'Navier.TractionCap.OpticalRegressions.actual_zero_source_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalRegressions.actual_zero_source_call

/-- info: 'Navier.TractionCap.OpticalRegressions.checked_zero_time_radius_parameters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalRegressions.checked_zero_time_radius_parameters

/-- info: 'Navier.TractionCap.OpticalRegressions.inconclusive_nonzero_radius_stays_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalRegressions.inconclusive_nonzero_radius_stays_sound

/-- info: 'Navier.TractionCap.OpticalRegressions.inconclusive_nonzero_uniform_height_stays_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalRegressions.inconclusive_nonzero_uniform_height_stays_sound

/-- info: 'Navier.TractionCap.OpticalRegressions.inconclusive_zero_uniform_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalRegressions.inconclusive_zero_uniform_height

/-- info: 'Navier.TractionCap.OpticalRegressions.nonzero_checked_horizon_and_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalRegressions.nonzero_checked_horizon_and_radius

/-- info: 'Navier.TractionCap.OpticalRegressions.same_box_primary_displacement_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalRegressions.same_box_primary_displacement_zero

/-- info: 'Navier.TractionCap.OpticalRegressions.source_branch_has_nonzero_perspective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalRegressions.source_branch_has_nonzero_perspective

/-- info: 'Navier.TractionCap.OpticalRegressions.work_route_zero_uniform_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalRegressions.work_route_zero_uniform_height

/-- info: 'Navier.TractionCap.OpticalRegressions.zero_normalized_coercivity_same_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.OpticalRegressions.zero_normalized_coercivity_same_input

/-- info: 'Navier.TractionCap.Regressions.source_radius_getter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Regressions.source_radius_getter

/-- info: 'Navier.TractionCap.Regressions.source_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Regressions.source_refusal

/-- info: 'Navier.TractionCap.Regressions.source_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Regressions.source_success

/-- info: 'Navier.TractionCap.Regressions.source_tolerance_equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Regressions.source_tolerance_equality

/-- info: 'Navier.TractionCap.Regressions.unitRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Regressions.unitRatio

/-- info: 'Navier.TractionCap.Regressions.zeroInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Regressions.zeroInput

/-- info: 'Navier.TractionCap.Regressions.zeroInput.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Regressions.zeroInput.eq_1

/-- info: 'Navier.TractionCap.Regressions.zeroRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Regressions.zeroRatio

/-- info: 'Navier.TractionCap.Witness.Check' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.Check

/-- info: 'Navier.TractionCap.Witness.Checked' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.Checked

/-- info: 'Navier.TractionCap.Witness.EvolutionPremises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.EvolutionPremises

/-- info: 'Navier.TractionCap.Witness.EvolutionPremises.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.EvolutionPremises.casesOn

/-- info: 'Navier.TractionCap.Witness.EvolutionPremises.continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.EvolutionPremises.continuous

/-- info: 'Navier.TractionCap.Witness.EvolutionPremises.derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.EvolutionPremises.derivative

/-- info: 'Navier.TractionCap.Witness.EvolutionPremises.forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.EvolutionPremises.forcing

/-- info: 'Navier.TractionCap.Witness.EvolutionPremises.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.EvolutionPremises.initial

/-- info: 'Navier.TractionCap.Witness.EvolutionPremises.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.EvolutionPremises.mk

/-- info: 'Navier.TractionCap.Witness.EvolutionPremises.nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.EvolutionPremises.nonnegative

/-- info: 'Navier.TractionCap.Witness.EvolutionPremises.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.EvolutionPremises.rec

/-- info: 'Navier.TractionCap.Witness.EvolutionPremises.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.EvolutionPremises.recOn

/-- info: 'Navier.TractionCap.Witness.Refusal' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.Refusal

/-- info: 'Navier.TractionCap.Witness.accuracy_accessor' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.accuracy_accessor

/-- info: 'Navier.TractionCap.Witness.add_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.add_success

/-- info: 'Navier.TractionCap.Witness.at_least_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.at_least_success

/-- info: 'Navier.TractionCap.Witness.below_tolerance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.below_tolerance

/-- info: 'Navier.TractionCap.Witness.cap_forcing_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.cap_forcing_success

/-- info: 'Navier.TractionCap.Witness.check_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.check_success

/-- info: 'Navier.TractionCap.Witness.checked_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.checked_height_bound

/-- info: 'Navier.TractionCap.Witness.checked_radius_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.checked_radius_bound

/-- info: 'Navier.TractionCap.Witness.checked_strict_accuracy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.checked_strict_accuracy

/-- info: 'Navier.TractionCap.Witness.decision' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.decision

/-- info: 'Navier.TractionCap.Witness.decision.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.decision.eq_1

/-- info: 'Navier.TractionCap.Witness.height_accessor' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.height_accessor

/-- info: 'Navier.TractionCap.Witness.height_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.height_success

/-- info: 'Navier.TractionCap.Witness.initial_power_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.initial_power_success

/-- info: 'Navier.TractionCap.Witness.product_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.product_success

/-- info: 'Navier.TractionCap.Witness.radius_accessor' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.radius_accessor

/-- info: 'Navier.TractionCap.Witness.radius_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.radius_success

/-- info: 'Navier.TractionCap.Witness.validate_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.validate_success

/-- info: 'Navier.TractionCap.Witness.witness_accessor' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Witness.witness_accessor

/-- info: 'Navier.TractionCap.Work.TraceKornPremises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.TraceKornPremises

/-- info: 'Navier.TractionCap.Work.TraceKornPremises.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.TraceKornPremises.casesOn

/-- info: 'Navier.TractionCap.Work.TraceKornPremises.dissipation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.TraceKornPremises.dissipation

/-- info: 'Navier.TractionCap.Work.TraceKornPremises.kinetic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.TraceKornPremises.kinetic

/-- info: 'Navier.TractionCap.Work.TraceKornPremises.korn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.TraceKornPremises.korn

/-- info: 'Navier.TractionCap.Work.TraceKornPremises.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.TraceKornPremises.mk

/-- info: 'Navier.TractionCap.Work.TraceKornPremises.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.TraceKornPremises.rec

/-- info: 'Navier.TractionCap.Work.TraceKornPremises.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.TraceKornPremises.recOn

/-- info: 'Navier.TractionCap.Work.TraceKornPremises.strain_nonnegative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.TraceKornPremises.strain_nonnegative

/-- info: 'Navier.TractionCap.Work.TraceKornPremises.top_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.TraceKornPremises.top_nonnegative

/-- info: 'Navier.TractionCap.Work.TraceKornPremises.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.TraceKornPremises.trace

/-- info: 'Navier.TractionCap.Work.TraceKornPremises.velocity_nonnegative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.TraceKornPremises.velocity_nonnegative

/-- info: 'Navier.TractionCap.Work.TraceKornPremises.vertical_nonnegative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.TraceKornPremises.vertical_nonnegative

/-- info: 'Navier.TractionCap.Work.WorkPremises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.WorkPremises

/-- info: 'Navier.TractionCap.Work.WorkPremises.balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.WorkPremises.balance

/-- info: 'Navier.TractionCap.Work.WorkPremises.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.WorkPremises.casesOn

/-- info: 'Navier.TractionCap.Work.WorkPremises.continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.WorkPremises.continuous

/-- info: 'Navier.TractionCap.Work.WorkPremises.derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.WorkPremises.derivative

/-- info: 'Navier.TractionCap.Work.WorkPremises.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.WorkPremises.initial

/-- info: 'Navier.TractionCap.Work.WorkPremises.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.WorkPremises.mk

/-- info: 'Navier.TractionCap.Work.WorkPremises.nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.WorkPremises.nonnegative

/-- info: 'Navier.TractionCap.Work.WorkPremises.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.WorkPremises.rec

/-- info: 'Navier.TractionCap.Work.WorkPremises.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.WorkPremises.recOn

/-- info: 'Navier.TractionCap.Work.WorkPremises.toEvolutionPremises_of_trace_korn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.WorkPremises.toEvolutionPremises_of_trace_korn

/-- info: 'Navier.TractionCap.Work.checked_height_bound_of_trace_korn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.checked_height_bound_of_trace_korn

/-- info: 'Navier.TractionCap.Work.checked_radius_bound_of_stationary_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.checked_radius_bound_of_stationary_boundary

/-- info: 'Navier.TractionCap.Work.checked_radius_bound_of_trace_korn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.checked_radius_bound_of_trace_korn

/-- info: 'Navier.TractionCap.Work.checked_strict_accuracy_of_trace_korn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Work.checked_strict_accuracy_of_trace_korn

/-- info: 'Navier.TractionCap.WorkRegressions.emitted_adverse_signed_work_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.WorkRegressions.emitted_adverse_signed_work_radius

/-- info: 'Navier.TractionCap.WorkRegressions.emitted_bound_stops_at_checked_horizon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.WorkRegressions.emitted_bound_stops_at_checked_horizon

/-- info: 'Navier.TractionCap.WorkRegressions.emitted_equality_inconclusive_still_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.WorkRegressions.emitted_equality_inconclusive_still_bounds

/-- info: 'Navier.TractionCap.WorkRegressions.emitted_nonzero_cap_zero_work_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.WorkRegressions.emitted_nonzero_cap_zero_work_radius

/-- info: 'Navier.TractionCap.WorkRegressions.emitted_nonzero_cap_zero_work_signed_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.WorkRegressions.emitted_nonzero_cap_zero_work_signed_height

/-- info: 'Navier.TractionCap.WorkRegressions.emitted_nonzero_cap_zero_work_strict_accuracy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.WorkRegressions.emitted_nonzero_cap_zero_work_strict_accuracy

/-- info: 'Navier.TractionCap.WorkRegressions.emitted_stationary_boundary_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.WorkRegressions.emitted_stationary_boundary_radius

/-- info: 'Navier.TractionCap.WorkRegressions.emitted_zero_cap_zero_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.WorkRegressions.emitted_zero_cap_zero_radius

/-- info: 'Navier.TractionCap.WorkRegressions.emitted_zero_energy_nonzero_cap_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.WorkRegressions.emitted_zero_energy_nonzero_cap_radius

/-- info: 'Navier.TractionCap.WorkRegressions.nonzeroInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.WorkRegressions.nonzeroInput

/-- info: 'Navier.TractionCap.WorkRegressions.nonzeroInput.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.WorkRegressions.nonzeroInput.eq_1

/-- info: 'Navier.TractionCap.WorkRegressions.source_nonzero_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.WorkRegressions.source_nonzero_success

/-- info: 'Navier.TractionCap.WorkRegressions.source_nonzero_tolerance_equality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.WorkRegressions.source_nonzero_tolerance_equality

/-- info: 'NavierArithmeticSource.reference.Register.impl.limbs.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierArithmeticSource.reference.Register.impl.limbs.eq_1

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Accuracy' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Accuracy

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Accuracy.BelowTolerance' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Accuracy.BelowTolerance

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Accuracy.BelowTolerance.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Accuracy.BelowTolerance.elim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Accuracy.BelowTolerance.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Accuracy.BelowTolerance.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Accuracy.Inconclusive' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Accuracy.Inconclusive

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Accuracy.Inconclusive.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Accuracy.Inconclusive.elim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Accuracy.Inconclusive.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Accuracy.Inconclusive.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Accuracy.casesOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Accuracy.casesOn

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Accuracy.ctorElim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Accuracy.ctorElim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Accuracy.ctorElimType' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Accuracy.ctorElimType

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Accuracy.ctorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Accuracy.ctorIdx

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Accuracy.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Accuracy.noConfusion

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Accuracy.noConfusionType' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Accuracy.noConfusionType

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Accuracy.read_discriminant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Accuracy.read_discriminant

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Accuracy.read_discriminant.match_1' does not depend on any axioms -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Accuracy.read_discriminant.match_1

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Accuracy.rec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Accuracy.rec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Accuracy.recOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Accuracy.recOn

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Accuracy.toCtorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Accuracy.toCtorIdx

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Checked' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Checked

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Checked.accuracy' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Checked.accuracy

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Checked.casesOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Checked.casesOn

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Checked.ctorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Checked.ctorIdx

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Checked.height_upper' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Checked.height_upper

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Checked.impl.accuracy' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Checked.impl.accuracy

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Checked.impl.witness' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Checked.impl.witness

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Checked.mk' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Checked.mk

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Checked.mk.inj' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Checked.mk.inj

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Checked.mk.injEq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Checked.mk.injEq

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Checked.mk.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Checked.mk.noConfusion

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Checked.mk.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Checked.mk.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Checked.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Checked.noConfusion

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Checked.noConfusionType' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Checked.noConfusionType

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Checked.radius_upper' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Checked.radius_upper

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Checked.rec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Checked.rec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Checked.recOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Checked.recOn

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Checked.witness' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Checked.witness

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.CapForcing' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.CapForcing

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.CapForcing.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.CapForcing.elim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.CapForcing.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.CapForcing.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.DefectCap' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.DefectCap

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.DefectCap.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.DefectCap.elim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.DefectCap.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.DefectCap.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.Density' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.Density

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.Density.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.Density.elim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.Density.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.Density.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.Depth' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.Depth

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.Depth.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.Depth.elim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.Depth.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.Depth.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.Gravity' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.Gravity

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.Gravity.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.Gravity.elim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.Gravity.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.Gravity.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.HeightUpper' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.HeightUpper

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.HeightUpper.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.HeightUpper.elim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.HeightUpper.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.HeightUpper.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.Horizon' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.Horizon

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.Horizon.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.Horizon.elim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.Horizon.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.Horizon.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.InitialPower' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.InitialPower

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.InitialPower.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.InitialPower.elim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.InitialPower.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.InitialPower.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.InitialRadius' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.InitialRadius

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.InitialRadius.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.InitialRadius.elim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.InitialRadius.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.InitialRadius.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.Korn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.Korn

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.Korn.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.Korn.elim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.Korn.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.Korn.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.ObservationNormSquared' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.ObservationNormSquared

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.ObservationNormSquared.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.ObservationNormSquared.elim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.ObservationNormSquared.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.ObservationNormSquared.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.RadiusUpper' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.RadiusUpper

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.RadiusUpper.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.RadiusUpper.elim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.RadiusUpper.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.RadiusUpper.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.SurfaceTension' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.SurfaceTension

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.SurfaceTension.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.SurfaceTension.elim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.SurfaceTension.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.SurfaceTension.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.Tolerance' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.Tolerance

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.Tolerance.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.Tolerance.elim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.Tolerance.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.Tolerance.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.Viscosity' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.Viscosity

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.Viscosity.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.Viscosity.elim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.Viscosity.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.Viscosity.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.casesOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.casesOn

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.ctorElim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.ctorElim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.ctorElimType' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.ctorElimType

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.ctorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.ctorIdx

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.noConfusion

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.noConfusionType' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.noConfusionType

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.read_discriminant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.read_discriminant

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.read_discriminant.match_1' does not depend on any axioms -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.read_discriminant.match_1

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.rec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.rec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.recOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.recOn

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Field.toCtorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Field.toCtorIdx

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Parameters' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Parameters

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Parameters.casesOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Parameters.casesOn

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Parameters.ctorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Parameters.ctorIdx

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Parameters.density' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Parameters.density

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Parameters.depth' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Parameters.depth

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Parameters.gravity' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Parameters.gravity

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Parameters.mk' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Parameters.mk

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Parameters.mk.inj' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Parameters.mk.inj

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Parameters.mk.injEq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Parameters.mk.injEq

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Parameters.mk.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Parameters.mk.noConfusion

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Parameters.mk.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Parameters.mk.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Parameters.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Parameters.noConfusion

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Parameters.noConfusionType' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Parameters.noConfusionType

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Parameters.rec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Parameters.rec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Parameters.recOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Parameters.recOn

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Parameters.surface_tension' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Parameters.surface_tension

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Parameters.viscosity' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Parameters.viscosity

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.RawRatio' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.RawRatio

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.RawRatio.casesOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.RawRatio.casesOn

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.RawRatio.ctorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.RawRatio.ctorIdx

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.RawRatio.denominator' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.RawRatio.denominator

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.RawRatio.mk' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.RawRatio.mk

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.RawRatio.mk.inj' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.RawRatio.mk.inj

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.RawRatio.mk.injEq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.RawRatio.mk.injEq

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.RawRatio.mk.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.RawRatio.mk.noConfusion

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.RawRatio.mk.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.RawRatio.mk.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.RawRatio.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.RawRatio.noConfusion

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.RawRatio.noConfusionType' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.RawRatio.noConfusionType

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.RawRatio.numerator' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.RawRatio.numerator

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.RawRatio.rec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.RawRatio.rec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.RawRatio.recOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.RawRatio.recOn

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.ArithmeticCapacity' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.ArithmeticCapacity

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.ArithmeticCapacity.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.ArithmeticCapacity.elim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.ArithmeticCapacity.inj' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.ArithmeticCapacity.inj

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.ArithmeticCapacity.injEq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.ArithmeticCapacity.injEq

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.ArithmeticCapacity.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.ArithmeticCapacity.noConfusion

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.ArithmeticCapacity.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.ArithmeticCapacity.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.InvalidWitness' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.InvalidWitness

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.InvalidWitness.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.InvalidWitness.elim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.InvalidWitness.inj' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.InvalidWitness.inj

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.InvalidWitness.injEq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.InvalidWitness.injEq

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.InvalidWitness.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.InvalidWitness.noConfusion

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.InvalidWitness.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.InvalidWitness.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.NonPositiveParameter' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.NonPositiveParameter

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.NonPositiveParameter.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.NonPositiveParameter.elim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.NonPositiveParameter.inj' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.NonPositiveParameter.inj

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.NonPositiveParameter.injEq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.NonPositiveParameter.injEq

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.NonPositiveParameter.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.NonPositiveParameter.noConfusion

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.NonPositiveParameter.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.NonPositiveParameter.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.ZeroDenominator' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.ZeroDenominator

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.ZeroDenominator.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.ZeroDenominator.elim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.ZeroDenominator.inj' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.ZeroDenominator.inj

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.ZeroDenominator.injEq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.ZeroDenominator.injEq

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.ZeroDenominator.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.ZeroDenominator.noConfusion

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.ZeroDenominator.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.ZeroDenominator.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.casesOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.casesOn

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.ctorElim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.ctorElim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.ctorElimType' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.ctorElimType

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.ctorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.ctorIdx

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.noConfusion

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.noConfusionType' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.noConfusionType

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.read_discriminant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.read_discriminant

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.read_discriminant.match_1' does not depend on any axioms -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.read_discriminant.match_1

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.rec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.rec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Refusal.recOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Refusal.recOn

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Stage' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Stage

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Stage.CapForcing' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Stage.CapForcing

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Stage.CapForcing.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Stage.CapForcing.elim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Stage.CapForcing.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Stage.CapForcing.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Stage.Height' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Stage.Height

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Stage.Height.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Stage.Height.elim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Stage.Height.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Stage.Height.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Stage.InitialPower' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Stage.InitialPower

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Stage.InitialPower.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Stage.InitialPower.elim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Stage.InitialPower.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Stage.InitialPower.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Stage.Radius' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Stage.Radius

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Stage.Radius.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Stage.Radius.elim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Stage.Radius.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Stage.Radius.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Stage.casesOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Stage.casesOn

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Stage.ctorElim' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Stage.ctorElim

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Stage.ctorElimType' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Stage.ctorElimType

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Stage.ctorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Stage.ctorIdx

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Stage.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Stage.noConfusion

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Stage.noConfusionType' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Stage.noConfusionType

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Stage.read_discriminant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Stage.read_discriminant

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Stage.read_discriminant.match_1' does not depend on any axioms -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Stage.read_discriminant.match_1

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Stage.rec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Stage.rec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Stage.recOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Stage.recOn

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.Stage.toCtorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.Stage.toCtorIdx

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.StationaryWitness' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.StationaryWitness

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.cap_forcing' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.cap_forcing

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.casesOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.casesOn

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.ctorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.ctorIdx

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.defect_cap' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.defect_cap

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.height_upper' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.height_upper

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.horizon' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.horizon

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.initial_power' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.initial_power

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.initial_radius' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.initial_radius

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.korn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.korn

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.mk' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.mk

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.mk.inj' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.mk.inj

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.mk.injEq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.mk.injEq

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.mk.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.mk.noConfusion

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.mk.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.mk.sizeOf_spec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.noConfusion

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.noConfusionType' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.noConfusionType

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.observation_norm_squared' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.observation_norm_squared

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.parameters' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.parameters

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.radius_upper' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.radius_upper

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.rec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.rec

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.recOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.recOn

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.tolerance' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.StationaryWitness.tolerance

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.arithmetic.LIMBS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.arithmetic.LIMBS

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.arithmetic.LIMBS.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.arithmetic.LIMBS.eq_1

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.arithmetic.add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.arithmetic.add

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.arithmetic.compare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.arithmetic.compare

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.arithmetic.compare_loop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.arithmetic.compare_loop

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.arithmetic.compare_loop.body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.arithmetic.compare_loop.body

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.arithmetic.compare_loop.body.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.arithmetic.compare_loop.body.eq_1

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.arithmetic.compare_loop.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.arithmetic.compare_loop.eq_1

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.arithmetic.product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.arithmetic.product

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.arithmetic.product_loop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.arithmetic.product_loop

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.arithmetic.product_loop.body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.arithmetic.product_loop.body

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.arithmetic.product_loop.body.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.arithmetic.product_loop.body.eq_1

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.arithmetic.product_loop.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.arithmetic.product_loop.eq_1

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.arithmetic.product_loop.match_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms NavierTractionCapSource.free_surface.traction_cap.arithmetic.product_loop.match_1

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.at_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.at_least

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.at_least.match_1' does not depend on any axioms -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms NavierTractionCapSource.free_surface.traction_cap.at_least.match_1

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.cap_forcing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.cap_forcing

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.check_stationary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.check_stationary

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.check_stationary.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.check_stationary.eq_1

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.check_stationary.match_1' does not depend on any axioms -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms NavierTractionCapSource.free_surface.traction_cap.check_stationary.match_1

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.height

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.initial_power' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.initial_power

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.initial_power.match_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms NavierTractionCapSource.free_surface.traction_cap.initial_power.match_1

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.radius

/-- info: 'NavierTractionCapSource.free_surface.traction_cap.validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.free_surface.traction_cap.validate

/-- info: 'NavierTractionCapSource.reference.Register' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.reference.Register

/-- info: 'NavierTractionCapSource.reference.Register.Insts.CoreCloneClone.clone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.reference.Register.Insts.CoreCloneClone.clone

/-- info: 'NavierTractionCapSource.reference.Register.from_limbs' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.reference.Register.from_limbs

/-- info: 'NavierTractionCapSource.reference.Register.from_limbs.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.reference.Register.from_limbs.eq_1

/-- info: 'NavierTractionCapSource.reference.Register.impl.limbs' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierTractionCapSource.reference.Register.impl.limbs

/-- info: 'NavierTractionCapSource.reference.Register.mul_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.reference.Register.mul_word

/-- info: 'NavierTractionCapSource.reference.Register.mul_word_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.reference.Register.mul_word_loop

/-- info: 'NavierTractionCapSource.reference.Register.mul_word_loop.body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.reference.Register.mul_word_loop.body

/-- info: 'NavierTractionCapSource.reference.Register.overflowing_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.reference.Register.overflowing_add

/-- info: 'NavierTractionCapSource.reference.Register.overflowing_add_loop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.reference.Register.overflowing_add_loop

/-- info: 'NavierTractionCapSource.reference.Register.overflowing_add_loop.body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierTractionCapSource.reference.Register.overflowing_add_loop.body

/-- info: 'instDiscriminantAccuracyIsize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms instDiscriminantAccuracyIsize

/-- info: 'instDiscriminantFieldIsize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms instDiscriminantFieldIsize

/-- info: 'instDiscriminantRefusalIsize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms instDiscriminantRefusalIsize

/-- info: 'instDiscriminantStageIsize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms instDiscriminantStageIsize

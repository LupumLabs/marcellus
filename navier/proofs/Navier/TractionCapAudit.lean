import Lean
import Navier.TractionCapSource.Types
import Navier.TractionCapSource.Funs
import Navier.TractionCap.Arithmetic
import Navier.TractionCap.Numeric
import Navier.TractionCap.Witness
import Navier.TractionCap.Regressions
import Navier.Semantics.TractionCapScalar
import Navier.Semantics.TractionCapWitness
import Navier.Semantics.TractionCapRegressions
import Navier.Semantics.TractionCapBoundary
import Navier.Semantics.TractionCapBoundaryRegressions
import Navier.Semantics.TractionCapWork
import Navier.Semantics.TractionCapWorkRegressions
import Navier.TractionCap.Work
import Navier.TractionCap.WorkRegressions
import Navier.Semantics.TractionCapStationaryMoments
import Navier.Semantics.TractionCapStationary
import Navier.Semantics.TractionCapStationaryRegressions
import Navier.Semantics.TractionCapStationaryFootprint
import Navier.Semantics.TractionCapStationaryFootprintRegressions
import Navier.TractionCap.SignedNormalAnchors
import Navier.TractionCap.SignedNormalWork
import Navier.TractionCap.SignedNormalFootprint
import Navier.Semantics.TractionCapStationaryFamilyMoments
import Navier.Semantics.TractionCapStationaryFamilies
import Navier.Semantics.TractionCapStationaryFamiliesRegressions
import Navier.TractionCap.Acceptance
import Navier.TractionCap.AcceptanceRegressions
import Navier.TractionCap.StationaryFamilyAnchors
import Navier.TractionCap.StationaryFamilyInterpretation

/-! Complete type, value and opaque-body audit of the stationary traction-cap source, boundary-work and scalar bridge. -/

namespace Navier.TractionCapAudit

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

syntax "#audit_traction_cap" : command

elab_rules : command
  | `(#audit_traction_cap) => do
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
      "Navier.Semantics.TractionCapRegressions",
      "Navier.Semantics.TractionCapBoundary",
      "Navier.Semantics.TractionCapBoundaryRegressions",
      "Navier.Semantics.TractionCapWork",
      "Navier.Semantics.TractionCapWorkRegressions",
      "Navier.TractionCap.Work",
      "Navier.TractionCap.WorkRegressions",
      "Navier.Semantics.TractionCapStationaryMoments",
      "Navier.Semantics.TractionCapStationary",
      "Navier.Semantics.TractionCapStationaryRegressions",
      "Navier.Semantics.TractionCapStationaryFootprint",
      "Navier.Semantics.TractionCapStationaryFootprintRegressions",
      "Navier.TractionCap.SignedNormalAnchors",
      "Navier.TractionCap.SignedNormalWork",
      "Navier.TractionCap.SignedNormalFootprint",
      "Navier.Semantics.TractionCapStationaryFamilyMoments",
      "Navier.Semantics.TractionCapStationaryFamilies",
      "Navier.Semantics.TractionCapStationaryFamiliesRegressions",
      "Navier.TractionCap.Acceptance",
      "Navier.TractionCap.AcceptanceRegressions",
      "Navier.TractionCap.StationaryFamilyAnchors",
      "Navier.TractionCap.StationaryFamilyInterpretation"]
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
    let sourceContacts : List Name := [
      `NavierTractionCapSource.free_surface.traction_cap.check_stationary,
      `NavierTractionCapSource.free_surface.traction_cap.initial_power,
      `NavierTractionCapSource.free_surface.traction_cap.cap_forcing,
      `NavierTractionCapSource.free_surface.traction_cap.radius,
      `NavierTractionCapSource.free_surface.traction_cap.height,
      `NavierTractionCapSource.free_surface.traction_cap.arithmetic.product,
      `NavierTractionCapSource.free_surface.traction_cap.arithmetic.add,
      `NavierTractionCapSource.free_surface.traction_cap.arithmetic.compare,
      `NavierTractionCapSource.reference.Register.mul_word,
      `NavierTractionCapSource.reference.Register.overflowing_add]
    let publicContacts : List Name := [
      `NavierTractionCapSource.free_surface.traction_cap.Checked.impl.witness,
      `NavierTractionCapSource.free_surface.traction_cap.Checked.impl.accuracy,
      `NavierTractionCapSource.free_surface.traction_cap.Checked.height_upper,
      `NavierTractionCapSource.free_surface.traction_cap.Checked.radius_upper]
    let workContacts : List Name := sourceContacts ++ [
      `Navier.TractionCap.Witness.check_success,
      `Navier.Semantics.TractionCapWork.work_fourth_of_trace_korn,
      `Navier.Semantics.TractionCapWork.quartic_young,
      `Navier.Semantics.TractionCapWork.stationary_dissipation_bound_of_work,
      `Navier.Semantics.TractionCapWork.stationary_forcing_of_work]
    let signedNormalCapContacts : List Name := [
      `Navier.Semantics.TractionCapStationaryMoments.area,
      `Navier.Semantics.TractionCapStationaryMoments.cosine_square_mean,
      `Navier.Semantics.TractionCapStationaryMoments.cosine_square_sine_square_mean,
      `Navier.Semantics.TractionCapStationaryMoments.cosine_square_sine_fourth_mean,
      `Navier.Semantics.TractionCapStationary.signed_normal_complete_cap,
      `Navier.Semantics.TractionCapStationary.signed_normal_cap_rational,
      `Navier.Semantics.TractionCapStationary.rationalCapSquared_le]
    let signedNormalBoundaryContacts : List Name := workContacts ++ signedNormalCapContacts ++ [
      `Navier.TractionCap.SignedNormalWork.complete_cap,
      `Navier.Semantics.TractionCapWork.stationary_boundary_work_le,
      `Navier.Semantics.TractionCapWork.boundary_work_le,
      `Navier.Semantics.TractionCapBoundary.stationary_all_graphs_cap]
    let signedNormalEvolutionContacts : List Name := signedNormalBoundaryContacts ++ [
      `Navier.TractionCap.SignedNormalWork.BoundaryPremises.work_bound,
      `Navier.TractionCap.Work.WorkPremises.toEvolutionPremises_of_trace_korn]
    let signedNormalRadiusContacts : List Name := signedNormalBoundaryContacts ++ [
      `Navier.TractionCap.Work.checked_radius_bound_of_stationary_boundary,
      `Navier.TractionCap.Witness.checked_radius_bound]
    let footprintNormContacts : List Name := [
      `Navier.Semantics.TractionCapStationaryFootprint.kernel_square_integral,
      `Navier.Semantics.TractionCapStationaryFootprint.disk_area,
      `Navier.Semantics.TractionCapStationaryFootprint.disk_volume,
      `Navier.Semantics.TractionCapStationaryFootprint.disk_eq_euclidean_preimage,
      `Navier.Semantics.TractionCapStationaryFootprint.area_eq_normalized_restrict]
    let footprintAverageContacts : List Name := [
      `Navier.Semantics.TractionCapStationaryFootprint.area_eq_normalized_restrict,
      `Navier.Semantics.TractionCapStationaryFootprint.disk_subset_centeredCell]
    let signedNormalHeightContacts : List Name :=
      signedNormalEvolutionContacts ++ footprintNormContacts ++ [
      `Navier.TractionCap.SignedNormalWork.BoundaryPremises.toEvolutionPremises,
      `Navier.TractionCap.SignedNormalFootprint.heightError,
      `Navier.TractionCap.SignedNormalFootprint.observation_energy,
      `Navier.Semantics.TractionCapStationaryFootprint.observation_energy_bound,
      `Navier.Semantics.TractionCapStationaryFootprint.observation_square_le,
      `Navier.Semantics.TractionCapStationaryFootprint.four_pi_le_observationNormSquared,
      `Navier.TractionCap.Witness.checked_height_bound]
    let composed : List (Name × List Name) := [
      (`Navier.TractionCap.Witness.check_success, sourceContacts),
      (`Navier.TractionCap.Witness.checked_radius_bound, sourceContacts ++ [`Navier.TractionCap.Witness.check_success, `Navier.Semantics.TractionCap.PolynomialWitness.square_radius_bound]),
      (`Navier.TractionCap.Witness.checked_height_bound, sourceContacts ++ [`Navier.TractionCap.Witness.check_success, `Navier.Semantics.TractionCap.PolynomialWitness.height_bound]),
      (`Navier.TractionCap.Witness.checked_strict_accuracy, sourceContacts ++ [`Navier.TractionCap.Witness.checked_height_bound]),
      (`Navier.TractionCap.Witness.witness_accessor, [publicContacts[0]!]),
      (`Navier.TractionCap.Witness.accuracy_accessor, [publicContacts[1]!]),
      (`Navier.TractionCap.Witness.height_accessor, [publicContacts[2]!]),
      (`Navier.TractionCap.Witness.radius_accessor, [publicContacts[3]!]),
      (`Navier.TractionCap.Regressions.source_success, [sourceContacts[0]!]),
      (`Navier.TractionCap.Regressions.source_refusal, [sourceContacts[0]!]),
      (`Navier.TractionCap.Regressions.source_tolerance_equality, [sourceContacts[0]!]),
      (`Navier.TractionCap.Regressions.source_radius_getter, [publicContacts[3]!]),
      (`Navier.Semantics.TractionCapBoundary.stationary_all_graphs_cap, [`Navier.Semantics.TractionCapBoundary.integral_boundary_norm_sq_le_cap, `Navier.Semantics.TractionCapBoundary.boundary_norm_sq_le_cap]),
      (`Navier.TractionCap.Work.WorkPremises.toEvolutionPremises_of_trace_korn, workContacts),
      (`Navier.TractionCap.Work.checked_radius_bound_of_trace_korn, workContacts ++ [`Navier.TractionCap.Work.WorkPremises.toEvolutionPremises_of_trace_korn, `Navier.TractionCap.Witness.checked_radius_bound]),
      (`Navier.TractionCap.Work.checked_height_bound_of_trace_korn, workContacts ++ [`Navier.TractionCap.Work.WorkPremises.toEvolutionPremises_of_trace_korn, `Navier.TractionCap.Witness.checked_height_bound]),
      (`Navier.TractionCap.Work.checked_strict_accuracy_of_trace_korn, workContacts ++ [`Navier.TractionCap.Work.WorkPremises.toEvolutionPremises_of_trace_korn, `Navier.TractionCap.Witness.checked_strict_accuracy]),
      (`Navier.TractionCap.Work.checked_radius_bound_of_stationary_boundary, workContacts ++ [
        `Navier.TractionCap.Work.WorkPremises.toEvolutionPremises_of_trace_korn,
        `Navier.TractionCap.Work.checked_radius_bound_of_trace_korn,
        `Navier.TractionCap.Witness.checked_radius_bound,
        `Navier.Semantics.TractionCapWork.stationary_boundary_work_le,
        `Navier.Semantics.TractionCapWork.boundary_work_le,
        `Navier.Semantics.TractionCapBoundary.stationary_all_graphs_cap,
        `Navier.Semantics.TractionCapBoundary.integral_boundary_norm_sq_le_cap,
        `Navier.Semantics.TractionCapBoundary.boundary_norm_sq_le_cap]),
      (`Navier.Semantics.TractionCapStationary.signed_normal_all_graphs_cap,
        signedNormalCapContacts ++ [`Navier.Semantics.TractionCapBoundary.stationary_all_graphs_cap]),
      (`Navier.Semantics.TractionCapStationaryFootprint.kernel_l2_norm_sq,
        footprintNormContacts ++ [`Navier.Semantics.TractionCapStationaryMoments.area]),
      (`Navier.Semantics.TractionCapStationaryFootprint.observation_eq_physical_average, footprintAverageContacts),
      (`Navier.TractionCap.SignedNormalAnchors.zero_source_success, sourceContacts),
      (`Navier.TractionCap.SignedNormalAnchors.positive_source_success, sourceContacts),
      (`Navier.TractionCap.SignedNormalWork.BoundaryPremises.toEvolutionPremises, signedNormalEvolutionContacts),
      (`Navier.TractionCap.SignedNormalWork.zero_radius_bound, signedNormalRadiusContacts ++ [
        `Navier.TractionCap.SignedNormalAnchors.zero_source_success,
        `Navier.TractionCap.SignedNormalAnchors.zero_values]),
      (`Navier.TractionCap.SignedNormalWork.positive_radius_bound, signedNormalRadiusContacts ++ [
        `Navier.TractionCap.SignedNormalAnchors.positive_source_success,
        `Navier.TractionCap.SignedNormalAnchors.positive_values]),
      (`Navier.TractionCap.SignedNormalFootprint.zero_height_bound, signedNormalHeightContacts ++ [
        `Navier.TractionCap.SignedNormalAnchors.zero_source_success,
        `Navier.TractionCap.SignedNormalAnchors.zero_values]),
      (`Navier.TractionCap.SignedNormalFootprint.positive_height_bound, signedNormalHeightContacts ++ [
        `Navier.TractionCap.SignedNormalAnchors.positive_source_success,
        `Navier.TractionCap.SignedNormalAnchors.positive_values]),
      (`Navier.TractionCap.SignedNormalFootprint.zero_strict_accuracy, signedNormalHeightContacts ++ [
        `Navier.TractionCap.SignedNormalAnchors.zero_source_success,
        `Navier.TractionCap.SignedNormalAnchors.zero_values,
        `Navier.TractionCap.Witness.checked_strict_accuracy]),
      (`Navier.TractionCap.SignedNormalFootprint.positive_strict_accuracy, signedNormalHeightContacts ++ [
        `Navier.TractionCap.SignedNormalAnchors.positive_source_success,
        `Navier.TractionCap.SignedNormalAnchors.positive_values,
        `Navier.TractionCap.Witness.checked_strict_accuracy]),
      (`Navier.TractionCap.SignedNormalFootprint.zero_published_height_bound, signedNormalHeightContacts ++ [
        `Navier.TractionCap.SignedNormalAnchors.zero_source_success,
        `Navier.TractionCap.SignedNormalAnchors.zero_values,
        `Navier.TractionCap.SignedNormalFootprint.zero_height_bound,
        `Navier.TractionCap.SignedNormalAnchors.zero_published_height,
        `Navier.Semantics.TractionCapStationaryFootprint.observation_eq_physical_average]),
      (`Navier.TractionCap.SignedNormalFootprint.positive_published_height_bound, signedNormalHeightContacts ++ [
        `Navier.TractionCap.SignedNormalAnchors.positive_source_success,
        `Navier.TractionCap.SignedNormalAnchors.positive_values,
        `Navier.TractionCap.SignedNormalFootprint.positive_height_bound,
        `Navier.TractionCap.SignedNormalAnchors.positive_published_height,
        `Navier.Semantics.TractionCapStationaryFootprint.observation_eq_physical_average]),
      (`Navier.TractionCap.Acceptance.check_stationary_eq, [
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
        `Navier.TractionCap.Witness.decision,
        `Navier.TractionCap.Numeric.ValidInput,
        `Navier.TractionCap.Numeric.CrossWitness]),
      (`Navier.TractionCap.AcceptanceRegressions.strict_decision, [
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
        `Navier.TractionCap.Acceptance.check_stationary_eq,
        `Navier.TractionCap.Witness.decision,
        `Navier.TractionCap.Numeric.ValidInput,
        `Navier.TractionCap.Numeric.CrossWitness,
        `Navier.TractionCap.Regressions.zeroInput]),
      (`Navier.TractionCap.AcceptanceRegressions.equality_inconclusive, [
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
        `Navier.TractionCap.Acceptance.check_stationary_eq,
        `Navier.TractionCap.Witness.decision,
        `Navier.TractionCap.Numeric.ValidInput,
        `Navier.TractionCap.Numeric.CrossWitness,
        `Navier.TractionCap.Regressions.zeroInput]),
      (`Navier.Semantics.TractionCapStationaryFamilies.transverse_shear_cap_bound, [
        `Navier.Semantics.TractionCapStationaryFamilies.Family,
        `Navier.Semantics.TractionCapStationaryFamilies.restoring,
        `Navier.Semantics.TractionCapStationaryFamilies.pressure,
        `Navier.Semantics.TractionCapStationaryFamilies.load,
        `Navier.Semantics.TractionCapStationaryMoments.area,
        `Navier.Semantics.TractionCapStationary.maxSlope,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phase,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine_square_mean]),
      (`Navier.Semantics.TractionCapStationaryFamilies.mixed_signed_cap_bound, [
        `Navier.Semantics.TractionCapStationaryFamilies.Family,
        `Navier.Semantics.TractionCapStationaryFamilies.restoring,
        `Navier.Semantics.TractionCapStationaryFamilies.pressure,
        `Navier.Semantics.TractionCapStationaryFamilies.load,
        `Navier.Semantics.TractionCapStationaryMoments.area,
        `Navier.Semantics.TractionCapStationary.maxSlope,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phase,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine_square_mean,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment_le]),
      (`Navier.Semantics.TractionCapStationaryFamilies.upward_normal_cap_bound, [
        `Navier.Semantics.TractionCapStationaryFamilies.Family,
        `Navier.Semantics.TractionCapStationaryFamilies.restoring,
        `Navier.Semantics.TractionCapStationaryFamilies.pressure,
        `Navier.Semantics.TractionCapStationaryFamilies.load,
        `Navier.Semantics.TractionCapStationaryMoments.area,
        `Navier.Semantics.TractionCapStationary.maxSlope,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phase,
        `Navier.Semantics.TractionCapStationaryFamilies.upward_normal_cap_integral,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_mean_zero]),
      (`Navier.Semantics.TractionCapStationaryFamilies.upward_mixed_cap_bound, [
        `Navier.Semantics.TractionCapStationaryFamilies.Family,
        `Navier.Semantics.TractionCapStationaryFamilies.restoring,
        `Navier.Semantics.TractionCapStationaryFamilies.pressure,
        `Navier.Semantics.TractionCapStationaryFamilies.load,
        `Navier.Semantics.TractionCapStationaryMoments.area,
        `Navier.Semantics.TractionCapStationary.maxSlope,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phase,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine_square_mean,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment_le,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_abs_phase_mean_zero]),
      (`Navier.Semantics.TractionCapStationaryFamilies.complete_cap, [
        `Navier.Semantics.TractionCapStationaryFamilies.Family,
        `Navier.Semantics.TractionCapStationaryFamilies.restoring,
        `Navier.Semantics.TractionCapStationaryFamilies.pressure,
        `Navier.Semantics.TractionCapStationaryFamilies.load,
        `Navier.Semantics.TractionCapStationaryMoments.area,
        `Navier.Semantics.TractionCapStationary.maxSlope,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phase,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine_square_mean,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment_le,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_mean_zero,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_abs_phase_mean_zero,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment_le,
        `Navier.Semantics.TractionCapStationaryFamilies.transverse_shear_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.mixed_signed_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.upward_normal_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.upward_mixed_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.cap_le_envelope,
        `Navier.Semantics.TractionCapStationaryFamilies.envelope_le_defectCap,
        `Navier.Semantics.TractionCapStationaryFamilies.defectCap]),
      (`Navier.Semantics.TractionCapStationaryFamilies.all_graphs_cap, [
        `Navier.Semantics.TractionCapStationaryFamilies.Family,
        `Navier.Semantics.TractionCapStationaryFamilies.restoring,
        `Navier.Semantics.TractionCapStationaryFamilies.pressure,
        `Navier.Semantics.TractionCapStationaryFamilies.load,
        `Navier.Semantics.TractionCapStationaryMoments.area,
        `Navier.Semantics.TractionCapStationary.maxSlope,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phase,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine_square_mean,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment_le,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_mean_zero,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_abs_phase_mean_zero,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment_le,
        `Navier.Semantics.TractionCapStationaryFamilies.transverse_shear_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.mixed_signed_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.upward_normal_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.upward_mixed_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.cap_le_envelope,
        `Navier.Semantics.TractionCapStationaryFamilies.envelope_le_defectCap,
        `Navier.Semantics.TractionCapStationaryFamilies.defectCap,
        `Navier.Semantics.TractionCapStationaryFamilies.complete_cap,
        `Navier.Semantics.TractionCapStationaryFamilies.cap_integrable,
        `Navier.Semantics.TractionCapBoundary.stationary_all_graphs_cap]),
      (`Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_zero_source_success, [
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
        `Navier.TractionCap.Acceptance.check_stationary_eq,
        `Navier.TractionCap.Witness.decision,
        `Navier.TractionCap.Numeric.ValidInput,
        `Navier.TractionCap.Numeric.CrossWitness,
        `Navier.TractionCap.StationaryFamilyAnchors.transverseShearZeroInput]),
      (`Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_positive_source_success, [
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
        `Navier.TractionCap.Acceptance.check_stationary_eq,
        `Navier.TractionCap.Witness.decision,
        `Navier.TractionCap.Numeric.ValidInput,
        `Navier.TractionCap.Numeric.CrossWitness,
        `Navier.TractionCap.StationaryFamilyAnchors.transverseShearPositiveInput]),
      (`Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_zero_source_success, [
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
        `Navier.TractionCap.Acceptance.check_stationary_eq,
        `Navier.TractionCap.Witness.decision,
        `Navier.TractionCap.Numeric.ValidInput,
        `Navier.TractionCap.Numeric.CrossWitness,
        `Navier.TractionCap.StationaryFamilyAnchors.mixedSignedZeroInput]),
      (`Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_positive_source_success, [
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
        `Navier.TractionCap.Acceptance.check_stationary_eq,
        `Navier.TractionCap.Witness.decision,
        `Navier.TractionCap.Numeric.ValidInput,
        `Navier.TractionCap.Numeric.CrossWitness,
        `Navier.TractionCap.StationaryFamilyAnchors.mixedSignedPositiveInput]),
      (`Navier.TractionCap.StationaryFamilyAnchors.upward_normal_zero_source_success, [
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
        `Navier.TractionCap.Acceptance.check_stationary_eq,
        `Navier.TractionCap.Witness.decision,
        `Navier.TractionCap.Numeric.ValidInput,
        `Navier.TractionCap.Numeric.CrossWitness,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardNormalZeroInput]),
      (`Navier.TractionCap.StationaryFamilyAnchors.upward_normal_positive_source_success, [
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
        `Navier.TractionCap.Acceptance.check_stationary_eq,
        `Navier.TractionCap.Witness.decision,
        `Navier.TractionCap.Numeric.ValidInput,
        `Navier.TractionCap.Numeric.CrossWitness,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardNormalPositiveInput]),
      (`Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_zero_source_success, [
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
        `Navier.TractionCap.Acceptance.check_stationary_eq,
        `Navier.TractionCap.Witness.decision,
        `Navier.TractionCap.Numeric.ValidInput,
        `Navier.TractionCap.Numeric.CrossWitness,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardMixedZeroInput]),
      (`Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_positive_source_success, [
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
        `Navier.TractionCap.Acceptance.check_stationary_eq,
        `Navier.TractionCap.Witness.decision,
        `Navier.TractionCap.Numeric.ValidInput,
        `Navier.TractionCap.Numeric.CrossWitness,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardMixedPositiveInput]),
      (`Navier.TractionCap.StationaryFamilyInterpretation.input_words, [
        `Navier.TractionCap.StationaryFamilyInterpretation.input,
        `Navier.TractionCap.StationaryFamilyAnchors.InitialBudget,
        `Navier.TractionCap.StationaryFamilyAnchors.transverseShearZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.transverseShearPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.mixedSignedZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.mixedSignedPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardNormalZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardNormalPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardMixedZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardMixedPositiveInput,
        `Navier.TractionCap.SignedNormalAnchors.zeroInput,
        `Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity]),
      (`Navier.TractionCap.StationaryFamilyInterpretation.source_success, [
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
        `Navier.TractionCap.Acceptance.check_stationary_eq,
        `Navier.TractionCap.Witness.decision,
        `Navier.TractionCap.Numeric.ValidInput,
        `Navier.TractionCap.Numeric.CrossWitness,
        `Navier.TractionCap.StationaryFamilyInterpretation.input,
        `Navier.TractionCap.StationaryFamilyAnchors.InitialBudget,
        `Navier.TractionCap.StationaryFamilyAnchors.transverseShearZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.transverseShearPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.mixedSignedZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.mixedSignedPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardNormalZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardNormalPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardMixedZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardMixedPositiveInput,
        `Navier.TractionCap.SignedNormalAnchors.zeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_zero_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_positive_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_zero_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_positive_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_normal_zero_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_normal_positive_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_zero_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_positive_source_success]),
      (`Navier.TractionCap.StationaryFamilyInterpretation.complete_cap, [
        `Navier.Semantics.TractionCapStationaryFamilies.Family,
        `Navier.Semantics.TractionCapStationaryFamilies.restoring,
        `Navier.Semantics.TractionCapStationaryFamilies.pressure,
        `Navier.Semantics.TractionCapStationaryFamilies.load,
        `Navier.Semantics.TractionCapStationaryMoments.area,
        `Navier.Semantics.TractionCapStationary.maxSlope,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phase,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine_square_mean,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment_le,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_mean_zero,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_abs_phase_mean_zero,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment_le,
        `Navier.Semantics.TractionCapStationaryFamilies.transverse_shear_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.mixed_signed_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.upward_normal_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.upward_mixed_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.cap_le_envelope,
        `Navier.Semantics.TractionCapStationaryFamilies.envelope_le_defectCap,
        `Navier.Semantics.TractionCapStationaryFamilies.defectCap,
        `Navier.Semantics.TractionCapStationaryFamilies.complete_cap,
        `Navier.TractionCap.StationaryFamilyInterpretation.input,
        `Navier.TractionCap.StationaryFamilyAnchors.InitialBudget,
        `Navier.TractionCap.StationaryFamilyAnchors.transverseShearZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.transverseShearPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.mixedSignedZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.mixedSignedPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardNormalZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardNormalPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardMixedZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardMixedPositiveInput,
        `Navier.TractionCap.SignedNormalAnchors.zeroInput,
        `Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity,
        `Navier.TractionCap.StationaryFamilyInterpretation.input_words,
        `Navier.TractionCap.StationaryFamilyInterpretation.defect_cap_value]),
      (`Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.work_bound, [
        `Navier.Semantics.TractionCapStationaryFamilies.Family,
        `Navier.Semantics.TractionCapStationaryFamilies.restoring,
        `Navier.Semantics.TractionCapStationaryFamilies.pressure,
        `Navier.Semantics.TractionCapStationaryFamilies.load,
        `Navier.Semantics.TractionCapStationaryMoments.area,
        `Navier.Semantics.TractionCapStationary.maxSlope,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phase,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine_square_mean,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment_le,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_mean_zero,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_abs_phase_mean_zero,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment_le,
        `Navier.Semantics.TractionCapStationaryFamilies.transverse_shear_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.mixed_signed_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.upward_normal_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.upward_mixed_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.cap_le_envelope,
        `Navier.Semantics.TractionCapStationaryFamilies.envelope_le_defectCap,
        `Navier.Semantics.TractionCapStationaryFamilies.defectCap,
        `Navier.Semantics.TractionCapStationaryFamilies.complete_cap,
        `Navier.TractionCap.StationaryFamilyInterpretation.input,
        `Navier.TractionCap.StationaryFamilyAnchors.InitialBudget,
        `Navier.TractionCap.StationaryFamilyAnchors.transverseShearZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.transverseShearPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.mixedSignedZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.mixedSignedPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardNormalZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardNormalPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardMixedZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardMixedPositiveInput,
        `Navier.TractionCap.SignedNormalAnchors.zeroInput,
        `Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity,
        `Navier.TractionCap.StationaryFamilyInterpretation.input_words,
        `Navier.TractionCap.StationaryFamilyInterpretation.complete_cap,
        `Navier.TractionCap.StationaryFamilyInterpretation.defect_cap_value,
        `Navier.Semantics.TractionCapStationaryFamilies.cap_integrable,
        `Navier.Semantics.TractionCapWork.stationary_boundary_work_le,
        `Navier.Semantics.TractionCapWork.boundary_work_le,
        `Navier.Semantics.TractionCapBoundary.stationary_all_graphs_cap]),
      (`Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.toEvolutionPremises, [
        `Navier.Semantics.TractionCapStationaryFamilies.Family,
        `Navier.Semantics.TractionCapStationaryFamilies.restoring,
        `Navier.Semantics.TractionCapStationaryFamilies.pressure,
        `Navier.Semantics.TractionCapStationaryFamilies.load,
        `Navier.Semantics.TractionCapStationaryMoments.area,
        `Navier.Semantics.TractionCapStationary.maxSlope,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phase,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine_square_mean,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment_le,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_mean_zero,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_abs_phase_mean_zero,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment_le,
        `Navier.Semantics.TractionCapStationaryFamilies.transverse_shear_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.mixed_signed_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.upward_normal_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.upward_mixed_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.cap_le_envelope,
        `Navier.Semantics.TractionCapStationaryFamilies.envelope_le_defectCap,
        `Navier.Semantics.TractionCapStationaryFamilies.defectCap,
        `Navier.Semantics.TractionCapStationaryFamilies.complete_cap,
        `Navier.TractionCap.StationaryFamilyInterpretation.input,
        `Navier.TractionCap.StationaryFamilyAnchors.InitialBudget,
        `Navier.TractionCap.StationaryFamilyAnchors.transverseShearZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.transverseShearPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.mixedSignedZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.mixedSignedPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardNormalZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardNormalPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardMixedZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardMixedPositiveInput,
        `Navier.TractionCap.SignedNormalAnchors.zeroInput,
        `Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity,
        `Navier.TractionCap.StationaryFamilyInterpretation.input_words,
        `Navier.TractionCap.StationaryFamilyInterpretation.complete_cap,
        `Navier.TractionCap.StationaryFamilyInterpretation.defect_cap_value,
        `Navier.Semantics.TractionCapStationaryFamilies.cap_integrable,
        `Navier.Semantics.TractionCapWork.stationary_boundary_work_le,
        `Navier.Semantics.TractionCapWork.boundary_work_le,
        `Navier.Semantics.TractionCapBoundary.stationary_all_graphs_cap,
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
        `Navier.TractionCap.Acceptance.check_stationary_eq,
        `Navier.TractionCap.Witness.decision,
        `Navier.TractionCap.Numeric.ValidInput,
        `Navier.TractionCap.Numeric.CrossWitness,
        `Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_zero_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_positive_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_zero_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_positive_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_normal_zero_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_normal_positive_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_zero_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_positive_source_success,
        `Navier.TractionCap.StationaryFamilyInterpretation.source_success,
        `Navier.TractionCap.Witness.check_success,
        `Navier.Semantics.TractionCapWork.work_fourth_of_trace_korn,
        `Navier.Semantics.TractionCapWork.quartic_young,
        `Navier.Semantics.TractionCapWork.stationary_dissipation_bound_of_work,
        `Navier.Semantics.TractionCapWork.stationary_forcing_of_work,
        `Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.work_bound,
        `Navier.TractionCap.Work.WorkPremises.toEvolutionPremises_of_trace_korn]),
      (`Navier.TractionCap.StationaryFamilyInterpretation.radius_bound, [
        `Navier.Semantics.TractionCapStationaryFamilies.Family,
        `Navier.Semantics.TractionCapStationaryFamilies.restoring,
        `Navier.Semantics.TractionCapStationaryFamilies.pressure,
        `Navier.Semantics.TractionCapStationaryFamilies.load,
        `Navier.Semantics.TractionCapStationaryMoments.area,
        `Navier.Semantics.TractionCapStationary.maxSlope,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phase,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine_square_mean,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment_le,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_mean_zero,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_abs_phase_mean_zero,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment_le,
        `Navier.Semantics.TractionCapStationaryFamilies.transverse_shear_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.mixed_signed_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.upward_normal_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.upward_mixed_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.cap_le_envelope,
        `Navier.Semantics.TractionCapStationaryFamilies.envelope_le_defectCap,
        `Navier.Semantics.TractionCapStationaryFamilies.defectCap,
        `Navier.Semantics.TractionCapStationaryFamilies.complete_cap,
        `Navier.TractionCap.StationaryFamilyInterpretation.input,
        `Navier.TractionCap.StationaryFamilyAnchors.InitialBudget,
        `Navier.TractionCap.StationaryFamilyAnchors.transverseShearZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.transverseShearPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.mixedSignedZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.mixedSignedPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardNormalZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardNormalPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardMixedZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardMixedPositiveInput,
        `Navier.TractionCap.SignedNormalAnchors.zeroInput,
        `Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity,
        `Navier.TractionCap.StationaryFamilyInterpretation.input_words,
        `Navier.TractionCap.StationaryFamilyInterpretation.complete_cap,
        `Navier.TractionCap.StationaryFamilyInterpretation.defect_cap_value,
        `Navier.Semantics.TractionCapStationaryFamilies.cap_integrable,
        `Navier.Semantics.TractionCapWork.stationary_boundary_work_le,
        `Navier.Semantics.TractionCapWork.boundary_work_le,
        `Navier.Semantics.TractionCapBoundary.stationary_all_graphs_cap,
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
        `Navier.TractionCap.Acceptance.check_stationary_eq,
        `Navier.TractionCap.Witness.decision,
        `Navier.TractionCap.Numeric.ValidInput,
        `Navier.TractionCap.Numeric.CrossWitness,
        `Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_zero_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_positive_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_zero_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_positive_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_normal_zero_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_normal_positive_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_zero_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_positive_source_success,
        `Navier.TractionCap.StationaryFamilyInterpretation.source_success,
        `Navier.TractionCap.Witness.check_success,
        `Navier.Semantics.TractionCapWork.work_fourth_of_trace_korn,
        `Navier.Semantics.TractionCapWork.quartic_young,
        `Navier.Semantics.TractionCapWork.stationary_dissipation_bound_of_work,
        `Navier.Semantics.TractionCapWork.stationary_forcing_of_work,
        `Navier.TractionCap.Work.checked_radius_bound_of_stationary_boundary,
        `Navier.TractionCap.Witness.checked_radius_bound]),
      (`Navier.TractionCap.StationaryFamilyInterpretation.observation_energy, [
        `Navier.Semantics.TractionCapStationaryFootprint.kernel_square_integral,
        `Navier.Semantics.TractionCapStationaryFootprint.disk_area,
        `Navier.Semantics.TractionCapStationaryFootprint.disk_volume,
        `Navier.Semantics.TractionCapStationaryFootprint.disk_eq_euclidean_preimage,
        `Navier.Semantics.TractionCapStationaryFootprint.area_eq_normalized_restrict,
        `Navier.TractionCap.StationaryFamilyInterpretation.input,
        `Navier.TractionCap.StationaryFamilyAnchors.InitialBudget,
        `Navier.TractionCap.StationaryFamilyAnchors.transverseShearZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.transverseShearPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.mixedSignedZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.mixedSignedPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardNormalZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardNormalPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardMixedZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardMixedPositiveInput,
        `Navier.TractionCap.SignedNormalAnchors.zeroInput,
        `Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity,
        `Navier.TractionCap.StationaryFamilyInterpretation.input_words,
        `Navier.TractionCap.StationaryFamilyInterpretation.heightError,
        `Navier.Semantics.TractionCapStationaryFamilies.candidate,
        `Navier.TractionCap.StationaryFamilyInterpretation.observation_norm_value,
        `Navier.Semantics.TractionCapStationaryFootprint.observation_energy_bound,
        `Navier.Semantics.TractionCapStationaryFootprint.observation_square_le,
        `Navier.Semantics.TractionCapStationaryFootprint.four_pi_le_observationNormSquared]),
      (`Navier.TractionCap.StationaryFamilyInterpretation.height_bound, [
        `Navier.Semantics.TractionCapStationaryFamilies.Family,
        `Navier.Semantics.TractionCapStationaryFamilies.restoring,
        `Navier.Semantics.TractionCapStationaryFamilies.pressure,
        `Navier.Semantics.TractionCapStationaryFamilies.load,
        `Navier.Semantics.TractionCapStationaryMoments.area,
        `Navier.Semantics.TractionCapStationary.maxSlope,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phase,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine_square_mean,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment_le,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_mean_zero,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_abs_phase_mean_zero,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment_le,
        `Navier.Semantics.TractionCapStationaryFamilies.transverse_shear_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.mixed_signed_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.upward_normal_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.upward_mixed_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.cap_le_envelope,
        `Navier.Semantics.TractionCapStationaryFamilies.envelope_le_defectCap,
        `Navier.Semantics.TractionCapStationaryFamilies.defectCap,
        `Navier.Semantics.TractionCapStationaryFamilies.complete_cap,
        `Navier.TractionCap.StationaryFamilyInterpretation.input,
        `Navier.TractionCap.StationaryFamilyAnchors.InitialBudget,
        `Navier.TractionCap.StationaryFamilyAnchors.transverseShearZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.transverseShearPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.mixedSignedZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.mixedSignedPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardNormalZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardNormalPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardMixedZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardMixedPositiveInput,
        `Navier.TractionCap.SignedNormalAnchors.zeroInput,
        `Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity,
        `Navier.TractionCap.StationaryFamilyInterpretation.input_words,
        `Navier.TractionCap.StationaryFamilyInterpretation.complete_cap,
        `Navier.TractionCap.StationaryFamilyInterpretation.defect_cap_value,
        `Navier.Semantics.TractionCapStationaryFamilies.cap_integrable,
        `Navier.Semantics.TractionCapWork.stationary_boundary_work_le,
        `Navier.Semantics.TractionCapWork.boundary_work_le,
        `Navier.Semantics.TractionCapBoundary.stationary_all_graphs_cap,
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
        `Navier.TractionCap.Acceptance.check_stationary_eq,
        `Navier.TractionCap.Witness.decision,
        `Navier.TractionCap.Numeric.ValidInput,
        `Navier.TractionCap.Numeric.CrossWitness,
        `Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_zero_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_positive_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_zero_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_positive_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_normal_zero_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_normal_positive_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_zero_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_positive_source_success,
        `Navier.TractionCap.StationaryFamilyInterpretation.source_success,
        `Navier.TractionCap.Witness.check_success,
        `Navier.Semantics.TractionCapWork.work_fourth_of_trace_korn,
        `Navier.Semantics.TractionCapWork.quartic_young,
        `Navier.Semantics.TractionCapWork.stationary_dissipation_bound_of_work,
        `Navier.Semantics.TractionCapWork.stationary_forcing_of_work,
        `Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.work_bound,
        `Navier.TractionCap.Work.WorkPremises.toEvolutionPremises_of_trace_korn,
        `Navier.Semantics.TractionCapStationaryFootprint.kernel_square_integral,
        `Navier.Semantics.TractionCapStationaryFootprint.disk_area,
        `Navier.Semantics.TractionCapStationaryFootprint.disk_volume,
        `Navier.Semantics.TractionCapStationaryFootprint.disk_eq_euclidean_preimage,
        `Navier.Semantics.TractionCapStationaryFootprint.area_eq_normalized_restrict,
        `Navier.TractionCap.StationaryFamilyInterpretation.heightError,
        `Navier.Semantics.TractionCapStationaryFamilies.candidate,
        `Navier.TractionCap.StationaryFamilyInterpretation.observation_norm_value,
        `Navier.TractionCap.StationaryFamilyInterpretation.observation_energy,
        `Navier.Semantics.TractionCapStationaryFootprint.observation_energy_bound,
        `Navier.Semantics.TractionCapStationaryFootprint.observation_square_le,
        `Navier.Semantics.TractionCapStationaryFootprint.four_pi_le_observationNormSquared,
        `Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.toEvolutionPremises,
        `Navier.TractionCap.Witness.checked_height_bound]),
      (`Navier.TractionCap.StationaryFamilyInterpretation.strict_accuracy, [
        `Navier.Semantics.TractionCapStationaryFamilies.Family,
        `Navier.Semantics.TractionCapStationaryFamilies.restoring,
        `Navier.Semantics.TractionCapStationaryFamilies.pressure,
        `Navier.Semantics.TractionCapStationaryFamilies.load,
        `Navier.Semantics.TractionCapStationaryMoments.area,
        `Navier.Semantics.TractionCapStationary.maxSlope,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phase,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine_square_mean,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment_le,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_mean_zero,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_abs_phase_mean_zero,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment_le,
        `Navier.Semantics.TractionCapStationaryFamilies.transverse_shear_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.mixed_signed_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.upward_normal_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.upward_mixed_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.cap_le_envelope,
        `Navier.Semantics.TractionCapStationaryFamilies.envelope_le_defectCap,
        `Navier.Semantics.TractionCapStationaryFamilies.defectCap,
        `Navier.Semantics.TractionCapStationaryFamilies.complete_cap,
        `Navier.TractionCap.StationaryFamilyInterpretation.input,
        `Navier.TractionCap.StationaryFamilyAnchors.InitialBudget,
        `Navier.TractionCap.StationaryFamilyAnchors.transverseShearZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.transverseShearPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.mixedSignedZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.mixedSignedPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardNormalZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardNormalPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardMixedZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardMixedPositiveInput,
        `Navier.TractionCap.SignedNormalAnchors.zeroInput,
        `Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity,
        `Navier.TractionCap.StationaryFamilyInterpretation.input_words,
        `Navier.TractionCap.StationaryFamilyInterpretation.complete_cap,
        `Navier.TractionCap.StationaryFamilyInterpretation.defect_cap_value,
        `Navier.Semantics.TractionCapStationaryFamilies.cap_integrable,
        `Navier.Semantics.TractionCapWork.stationary_boundary_work_le,
        `Navier.Semantics.TractionCapWork.boundary_work_le,
        `Navier.Semantics.TractionCapBoundary.stationary_all_graphs_cap,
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
        `Navier.TractionCap.Acceptance.check_stationary_eq,
        `Navier.TractionCap.Witness.decision,
        `Navier.TractionCap.Numeric.ValidInput,
        `Navier.TractionCap.Numeric.CrossWitness,
        `Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_zero_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_positive_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_zero_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_positive_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_normal_zero_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_normal_positive_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_zero_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_positive_source_success,
        `Navier.TractionCap.StationaryFamilyInterpretation.source_success,
        `Navier.TractionCap.Witness.check_success,
        `Navier.Semantics.TractionCapWork.work_fourth_of_trace_korn,
        `Navier.Semantics.TractionCapWork.quartic_young,
        `Navier.Semantics.TractionCapWork.stationary_dissipation_bound_of_work,
        `Navier.Semantics.TractionCapWork.stationary_forcing_of_work,
        `Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.work_bound,
        `Navier.TractionCap.Work.WorkPremises.toEvolutionPremises_of_trace_korn,
        `Navier.Semantics.TractionCapStationaryFootprint.kernel_square_integral,
        `Navier.Semantics.TractionCapStationaryFootprint.disk_area,
        `Navier.Semantics.TractionCapStationaryFootprint.disk_volume,
        `Navier.Semantics.TractionCapStationaryFootprint.disk_eq_euclidean_preimage,
        `Navier.Semantics.TractionCapStationaryFootprint.area_eq_normalized_restrict,
        `Navier.TractionCap.StationaryFamilyInterpretation.heightError,
        `Navier.Semantics.TractionCapStationaryFamilies.candidate,
        `Navier.TractionCap.StationaryFamilyInterpretation.observation_norm_value,
        `Navier.TractionCap.StationaryFamilyInterpretation.observation_energy,
        `Navier.Semantics.TractionCapStationaryFootprint.observation_energy_bound,
        `Navier.Semantics.TractionCapStationaryFootprint.observation_square_le,
        `Navier.Semantics.TractionCapStationaryFootprint.four_pi_le_observationNormSquared,
        `Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.toEvolutionPremises,
        `Navier.TractionCap.Witness.checked_height_bound,
        `Navier.TractionCap.Witness.checked_strict_accuracy]),
      (`Navier.TractionCap.StationaryFamilyInterpretation.published_height_bound, [
        `Navier.Semantics.TractionCapStationaryFamilies.Family,
        `Navier.Semantics.TractionCapStationaryFamilies.restoring,
        `Navier.Semantics.TractionCapStationaryFamilies.pressure,
        `Navier.Semantics.TractionCapStationaryFamilies.load,
        `Navier.Semantics.TractionCapStationaryMoments.area,
        `Navier.Semantics.TractionCapStationary.maxSlope,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phase,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine_square_mean,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment_le,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_mean_zero,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_abs_phase_mean_zero,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment,
        `Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment_le,
        `Navier.Semantics.TractionCapStationaryFamilies.transverse_shear_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.mixed_signed_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.upward_normal_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.upward_mixed_cap_bound,
        `Navier.Semantics.TractionCapStationaryFamilies.cap_le_envelope,
        `Navier.Semantics.TractionCapStationaryFamilies.envelope_le_defectCap,
        `Navier.Semantics.TractionCapStationaryFamilies.defectCap,
        `Navier.Semantics.TractionCapStationaryFamilies.complete_cap,
        `Navier.TractionCap.StationaryFamilyInterpretation.input,
        `Navier.TractionCap.StationaryFamilyAnchors.InitialBudget,
        `Navier.TractionCap.StationaryFamilyAnchors.transverseShearZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.transverseShearPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.mixedSignedZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.mixedSignedPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardNormalZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardNormalPositiveInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardMixedZeroInput,
        `Navier.TractionCap.StationaryFamilyAnchors.upwardMixedPositiveInput,
        `Navier.TractionCap.SignedNormalAnchors.zeroInput,
        `Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity,
        `Navier.TractionCap.StationaryFamilyInterpretation.input_words,
        `Navier.TractionCap.StationaryFamilyInterpretation.complete_cap,
        `Navier.TractionCap.StationaryFamilyInterpretation.defect_cap_value,
        `Navier.Semantics.TractionCapStationaryFamilies.cap_integrable,
        `Navier.Semantics.TractionCapWork.stationary_boundary_work_le,
        `Navier.Semantics.TractionCapWork.boundary_work_le,
        `Navier.Semantics.TractionCapBoundary.stationary_all_graphs_cap,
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
        `Navier.TractionCap.Acceptance.check_stationary_eq,
        `Navier.TractionCap.Witness.decision,
        `Navier.TractionCap.Numeric.ValidInput,
        `Navier.TractionCap.Numeric.CrossWitness,
        `Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_zero_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_positive_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_zero_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_positive_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_normal_zero_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_normal_positive_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_zero_source_success,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_positive_source_success,
        `Navier.TractionCap.StationaryFamilyInterpretation.source_success,
        `Navier.TractionCap.Witness.check_success,
        `Navier.Semantics.TractionCapWork.work_fourth_of_trace_korn,
        `Navier.Semantics.TractionCapWork.quartic_young,
        `Navier.Semantics.TractionCapWork.stationary_dissipation_bound_of_work,
        `Navier.Semantics.TractionCapWork.stationary_forcing_of_work,
        `Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.work_bound,
        `Navier.TractionCap.Work.WorkPremises.toEvolutionPremises_of_trace_korn,
        `Navier.Semantics.TractionCapStationaryFootprint.kernel_square_integral,
        `Navier.Semantics.TractionCapStationaryFootprint.disk_area,
        `Navier.Semantics.TractionCapStationaryFootprint.disk_volume,
        `Navier.Semantics.TractionCapStationaryFootprint.disk_eq_euclidean_preimage,
        `Navier.Semantics.TractionCapStationaryFootprint.area_eq_normalized_restrict,
        `Navier.TractionCap.StationaryFamilyInterpretation.heightError,
        `Navier.Semantics.TractionCapStationaryFamilies.candidate,
        `Navier.TractionCap.StationaryFamilyInterpretation.observation_norm_value,
        `Navier.TractionCap.StationaryFamilyInterpretation.observation_energy,
        `Navier.Semantics.TractionCapStationaryFootprint.observation_energy_bound,
        `Navier.Semantics.TractionCapStationaryFootprint.observation_square_le,
        `Navier.Semantics.TractionCapStationaryFootprint.four_pi_le_observationNormSquared,
        `Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.toEvolutionPremises,
        `Navier.TractionCap.Witness.checked_height_bound,
        `Navier.TractionCap.StationaryFamilyInterpretation.height_bound,
        `Navier.TractionCap.StationaryFamilyInterpretation.published_height,
        `Navier.TractionCap.StationaryFamilyInterpretation.publishedHeight,
        `Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_zero_published_height,
        `Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_positive_published_height,
        `Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_zero_published_height,
        `Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_positive_published_height,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_normal_zero_published_height,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_normal_positive_published_height,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_zero_published_height,
        `Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_positive_published_height,
        `Navier.Semantics.TractionCapStationaryFootprint.observation_eq_physical_average]),
      (`Navier.Semantics.TractionCapStationaryFamilies.hasDerivAt_candidate_coordinate, [
        `Navier.Semantics.TractionCapStationaryFamilies.candidate,
        `Navier.Semantics.TractionCapStationaryFamilies.candidateSlope,
        `Navier.Semantics.TractionCapStationary.hasDerivAt_candidate_coordinate]),
      (`Navier.Semantics.TractionCapStationaryFamilies.restoring_meaning, [
        `Navier.Semantics.TractionCapStationaryFamilies.candidate,
        `Navier.Semantics.TractionCapStationaryFamilies.candidateSlope,
        `Navier.Semantics.TractionCapStationaryFamilies.restoring,
        `Navier.Semantics.TractionCapStationary.curvature,
        `Navier.Semantics.TractionCapStationary.graphFluxVector_normalized_slope]),
      (`Navier.Semantics.TractionCapStationaryFamilies.candidate_admitted, [
        `Navier.Semantics.TractionCapStationaryFamilies.candidate,
        `Navier.Semantics.TractionCapStationaryFamilies.candidateSlope,
        `Navier.Semantics.TractionCapStationary.maxSlope,
        `Navier.Semantics.TractionCapStationary.candidate_height_tube,
        `Navier.Semantics.TractionCapStationary.candidateSlope_admitted])]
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
    for (root, contacts) in composed do
      unless !contacts.isEmpty do throwError "empty traction-cap source-contact requirement {root}"
      let all ← match reachableCached graph [root] with
        | .ok names => pure names
        | .error error => throwError error
      for contact in contacts do
        unless all.contains contact do throwError "public theorem {root} misses contact {contact}"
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
      ("status", toJson "strict-free-surface-traction-cap-type-and-value-dependencies"),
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
    if let some destination ← liftIO (IO.getEnv "NAVIER_FREE_SURFACE_TRACTION_CAP_DEPENDENCY_REPORT") then
      let file := System.FilePath.mk destination
      unless file.isAbsolute do throwError "dependency report must be absolute"
      if ← liftIO file.pathExists then throwError "dependency report already exists"
      liftIO (IO.FS.writeFile file report.compress)

#audit_traction_cap

end Navier.TractionCapAudit

-- Exact guards for every public logical declaration in the owned inventory.

/-- info: 'Aeneas.Std.Array.make.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Aeneas.Std.Array.make.eq_1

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

/-- info: 'Navier.Semantics.TractionCap.capRate.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCap.capRate.eq_1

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

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.candidate_graph_zero_defect_nonzero_admitted_slope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.candidate_graph_zero_defect_nonzero_admitted_slope

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.candidate_graph_zero_defect_positive_tube_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.candidate_graph_zero_defect_positive_tube_cap

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.mixed_cross_term_strictly_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.mixed_cross_term_strictly_positive

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.mixed_longitudinal_cross_term' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.mixed_longitudinal_cross_term

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.mixed_transverse_same_ball_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.mixed_transverse_same_ball_cap

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.reversing_vertical_load' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.reversing_vertical_load

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.separated_cap_changes_with_pressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.separated_cap_changes_with_pressure

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.two_component_slope_and_load' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.two_component_slope_and_load

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.upward_balanced_pressure_keeps_slope_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.upward_balanced_pressure_keeps_slope_work

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.vertical_signed_load' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.vertical_signed_load

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.zero_load_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.zero_load_cap

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.zero_slope_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.zero_slope_boundary

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.zero_slope_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.zero_slope_cap

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.zero_stress_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.zero_stress_cap

/-- info: 'Navier.Semantics.TractionCapRegressions.constantRadiusWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapRegressions.constantRadiusWitness

/-- info: 'Navier.Semantics.TractionCapRegressions.cubic_growth_from_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapRegressions.cubic_growth_from_zero

/-- info: 'Navier.Semantics.TractionCapRegressions.flat_chart_korn_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapRegressions.flat_chart_korn_two

/-- info: 'Navier.Semantics.TractionCapRegressions.nonzero_initial_signed_observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapRegressions.nonzero_initial_signed_observation

/-- info: 'Navier.Semantics.TractionCapRegressions.rejects_zero_radius_for_positive_forcing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapRegressions.rejects_zero_radius_for_positive_forcing

/-- info: 'Navier.Semantics.TractionCapRegressions.zero_forcing_preserves_initial_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapRegressions.zero_forcing_preserves_initial_bound

/-- info: 'Navier.Semantics.TractionCapRegressions.zero_initial_positive_forcing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapRegressions.zero_initial_positive_forcing

/-- info: 'Navier.Semantics.TractionCapStationary.amplitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.amplitude

/-- info: 'Navier.Semantics.TractionCapStationary.amplitude.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.amplitude.eq_1

/-- info: 'Navier.Semantics.TractionCapStationary.amplitude_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.amplitude_balance

/-- info: 'Navier.Semantics.TractionCapStationary.amplitude_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.amplitude_pos

/-- info: 'Navier.Semantics.TractionCapStationary.candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.candidate

/-- info: 'Navier.Semantics.TractionCapStationary.candidate.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.candidate.eq_1

/-- info: 'Navier.Semantics.TractionCapStationary.candidateSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.candidateSlope

/-- info: 'Navier.Semantics.TractionCapStationary.candidateSlope.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.candidateSlope.eq_1

/-- info: 'Navier.Semantics.TractionCapStationary.candidateSlope_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.candidateSlope_admitted

/-- info: 'Navier.Semantics.TractionCapStationary.candidateSlope_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.candidateSlope_le

/-- info: 'Navier.Semantics.TractionCapStationary.candidateSlope_norm_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.candidateSlope_norm_sq

/-- info: 'Navier.Semantics.TractionCapStationary.candidate_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.candidate_abs_le

/-- info: 'Navier.Semantics.TractionCapStationary.candidate_height_tube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.candidate_height_tube

/-- info: 'Navier.Semantics.TractionCapStationary.candidate_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.candidate_jacobian

/-- info: 'Navier.Semantics.TractionCapStationary.cap_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.cap_integrable

/-- info: 'Navier.Semantics.TractionCapStationary.curvature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.curvature

/-- info: 'Navier.Semantics.TractionCapStationary.curvature.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.curvature.eq_1

/-- info: 'Navier.Semantics.TractionCapStationary.curvature_eq_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.curvature_eq_deriv

/-- info: 'Navier.Semantics.TractionCapStationary.curvature_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.curvature_formula

/-- info: 'Navier.Semantics.TractionCapStationary.curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.curve

/-- info: 'Navier.Semantics.TractionCapStationary.curve.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.curve.eq_1

/-- info: 'Navier.Semantics.TractionCapStationary.curveSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.curveSlope

/-- info: 'Navier.Semantics.TractionCapStationary.curveSlope.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.curveSlope.eq_1

/-- info: 'Navier.Semantics.TractionCapStationary.defectCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.defectCap

/-- info: 'Navier.Semantics.TractionCapStationary.defectCap.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.defectCap.eq_1

/-- info: 'Navier.Semantics.TractionCapStationary.density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.density

/-- info: 'Navier.Semantics.TractionCapStationary.density.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.density.eq_1

/-- info: 'Navier.Semantics.TractionCapStationary.depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.depth

/-- info: 'Navier.Semantics.TractionCapStationary.depth.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.depth.eq_1

/-- info: 'Navier.Semantics.TractionCapStationary.graphFlux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.graphFlux

/-- info: 'Navier.Semantics.TractionCapStationary.graphFlux.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.graphFlux.eq_1

/-- info: 'Navier.Semantics.TractionCapStationary.graphFluxVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.graphFluxVector

/-- info: 'Navier.Semantics.TractionCapStationary.graphFluxVector.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.graphFluxVector.eq_1

/-- info: 'Navier.Semantics.TractionCapStationary.graphFluxVector_component_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.graphFluxVector_component_one

/-- info: 'Navier.Semantics.TractionCapStationary.graphFluxVector_component_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.graphFluxVector_component_zero

/-- info: 'Navier.Semantics.TractionCapStationary.graphFluxVector_normalized_slope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.graphFluxVector_normalized_slope

/-- info: 'Navier.Semantics.TractionCapStationary.graphJacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.graphJacobian

/-- info: 'Navier.Semantics.TractionCapStationary.graphJacobian.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.graphJacobian.eq_1

/-- info: 'Navier.Semantics.TractionCapStationary.graphJacobian_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.graphJacobian_pos

/-- info: 'Navier.Semantics.TractionCapStationary.graphJacobian_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.graphJacobian_sq

/-- info: 'Navier.Semantics.TractionCapStationary.gravity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.gravity

/-- info: 'Navier.Semantics.TractionCapStationary.gravity.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.gravity.eq_1

/-- info: 'Navier.Semantics.TractionCapStationary.hasDerivAt_candidate_coordinate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.hasDerivAt_candidate_coordinate

/-- info: 'Navier.Semantics.TractionCapStationary.hasDerivAt_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.hasDerivAt_curve

/-- info: 'Navier.Semantics.TractionCapStationary.hasDerivAt_curveSlope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.hasDerivAt_curveSlope

/-- info: 'Navier.Semantics.TractionCapStationary.hasDerivAt_graphFlux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.hasDerivAt_graphFlux

/-- info: 'Navier.Semantics.TractionCapStationary.jacobianExcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.jacobianExcess

/-- info: 'Navier.Semantics.TractionCapStationary.jacobianExcess.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.jacobianExcess.eq_1

/-- info: 'Navier.Semantics.TractionCapStationary.load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.load

/-- info: 'Navier.Semantics.TractionCapStationary.load.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.load.eq_1

/-- info: 'Navier.Semantics.TractionCapStationary.load_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.load_horizontal

/-- info: 'Navier.Semantics.TractionCapStationary.load_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.load_vertical

/-- info: 'Navier.Semantics.TractionCapStationary.maxSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.maxSlope

/-- info: 'Navier.Semantics.TractionCapStationary.maxSlope.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.maxSlope.eq_1

/-- info: 'Navier.Semantics.TractionCapStationary.maxSlope_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.maxSlope_pos

/-- info: 'Navier.Semantics.TractionCapStationary.pressure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.pressure

/-- info: 'Navier.Semantics.TractionCapStationary.pressure.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.pressure.eq_1

/-- info: 'Navier.Semantics.TractionCapStationary.radiusJacobian_le_quadratic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.radiusJacobian_le_quadratic

/-- info: 'Navier.Semantics.TractionCapStationary.rationalCapSquared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.rationalCapSquared

/-- info: 'Navier.Semantics.TractionCapStationary.rationalCapSquared.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.rationalCapSquared.eq_1

/-- info: 'Navier.Semantics.TractionCapStationary.rationalCapSquared_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.rationalCapSquared_le

/-- info: 'Navier.Semantics.TractionCapStationary.reciprocal_jacobian_remainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.reciprocal_jacobian_remainder

/-- info: 'Navier.Semantics.TractionCapStationary.remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.remainder

/-- info: 'Navier.Semantics.TractionCapStationary.remainder.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.remainder.eq_1

/-- info: 'Navier.Semantics.TractionCapStationary.remainderBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.remainderBudget

/-- info: 'Navier.Semantics.TractionCapStationary.remainderBudget_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.remainderBudget_nonneg

/-- info: 'Navier.Semantics.TractionCapStationary.remainderCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.remainderCoefficient

/-- info: 'Navier.Semantics.TractionCapStationary.remainderCoefficient.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.remainderCoefficient.eq_1

/-- info: 'Navier.Semantics.TractionCapStationary.remainderCoefficient_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.remainderCoefficient_nonneg

/-- info: 'Navier.Semantics.TractionCapStationary.remainder_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.remainder_abs_le

/-- info: 'Navier.Semantics.TractionCapStationary.remainder_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.remainder_continuous

/-- info: 'Navier.Semantics.TractionCapStationary.remainder_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.remainder_formula

/-- info: 'Navier.Semantics.TractionCapStationary.remainder_l2_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.remainder_l2_bound

/-- info: 'Navier.Semantics.TractionCapStationary.remainder_square_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.remainder_square_integral

/-- info: 'Navier.Semantics.TractionCapStationary.restoring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.restoring

/-- info: 'Navier.Semantics.TractionCapStationary.restoring.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.restoring.eq_1

/-- info: 'Navier.Semantics.TractionCapStationary.restoring_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.restoring_abs_le

/-- info: 'Navier.Semantics.TractionCapStationary.restoring_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.restoring_continuous

/-- info: 'Navier.Semantics.TractionCapStationary.restoring_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.restoring_formula

/-- info: 'Navier.Semantics.TractionCapStationary.signed_normal_all_graphs_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.signed_normal_all_graphs_cap

/-- info: 'Navier.Semantics.TractionCapStationary.signed_normal_capSquared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.signed_normal_capSquared

/-- info: 'Navier.Semantics.TractionCapStationary.signed_normal_cap_rational' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.signed_normal_cap_rational

/-- info: 'Navier.Semantics.TractionCapStationary.signed_normal_complete_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.signed_normal_complete_cap

/-- info: 'Navier.Semantics.TractionCapStationary.surfaceTension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.surfaceTension

/-- info: 'Navier.Semantics.TractionCapStationary.surfaceTension.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.surfaceTension.eq_1

/-- info: 'Navier.Semantics.TractionCapStationary.surfaceTension_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.surfaceTension_pos

/-- info: 'Navier.Semantics.TractionCapStationary.viscosity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationary.viscosity

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.casesOn' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.casesOn

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.ctorElim' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.ctorElim

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.ctorElimType' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.ctorElimType

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.ctorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.ctorIdx

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.mixedSigned' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.mixedSigned

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.mixedSigned.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.mixedSigned.elim

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.mixedSigned.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.mixedSigned.sizeOf_spec

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.noConfusion

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.noConfusionType' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.noConfusionType

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.ofNat' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.ofNat

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.ofNat_ctorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.ofNat_ctorIdx

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.rec' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.rec

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.recOn' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.recOn

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.toCtorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.toCtorIdx

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.transverseShear' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.transverseShear

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.transverseShear.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.transverseShear.elim

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.transverseShear.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.transverseShear.sizeOf_spec

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.upwardMixed' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.upwardMixed

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.upwardMixed.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.upwardMixed.elim

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.upwardMixed.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.upwardMixed.sizeOf_spec

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.upwardNormal' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.upwardNormal

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.upwardNormal.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.upwardNormal.elim

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.upwardNormal.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.upwardNormal.sizeOf_spec

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.all_graphs_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.all_graphs_cap

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.candidate

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.candidate.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.candidate.eq_1

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.candidate.eq_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.candidate.eq_2

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.candidate.eq_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.candidate.eq_3

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.candidate.eq_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.candidate.eq_4

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.candidate.match_1' does not depend on any axioms -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.candidate.match_1

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.candidateSlope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.candidateSlope

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.candidateSlope.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.candidateSlope.eq_1

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.candidateSlope.eq_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.candidateSlope.eq_2

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.candidateSlope.eq_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.candidateSlope.eq_3

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.candidateSlope.eq_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.candidateSlope.eq_4

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.candidate_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.candidate_admitted

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.cap_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.cap_integrable

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.cap_le_envelope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.cap_le_envelope

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.complete_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.complete_cap

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.defectCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.defectCap

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.defectCap.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.defectCap.eq_1

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.defectCap.eq_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.defectCap.eq_2

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.defectCap.eq_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.defectCap.eq_3

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.defectCap.eq_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.defectCap.eq_4

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.defectCap_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.defectCap_pos

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.envelope

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.envelope.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.envelope.eq_1

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.envelope.eq_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.envelope.eq_2

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.envelope.eq_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.envelope.eq_3

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.envelope.eq_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.envelope.eq_4

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.envelope_le_defectCap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.envelope_le_defectCap

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.hasDerivAt_candidate_coordinate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.hasDerivAt_candidate_coordinate

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.instDecidableEqFamily' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.instDecidableEqFamily

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.jacobianUpper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.jacobianUpper

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.jacobianUpper.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.jacobianUpper.eq_1

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.load

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.load.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.load.eq_1

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.load.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.load.eq_2

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.load.eq_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.load.eq_3

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.load.eq_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.load.eq_4

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.load_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.load_continuous

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.mixed_signed_cap_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.mixed_signed_cap_bound

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.pressure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.pressure

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.pressure.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.pressure.eq_1

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.pressure.eq_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.pressure.eq_2

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.pressure.eq_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.pressure.eq_3

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.pressure.eq_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.pressure.eq_4

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.pressure_constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.pressure_constant

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.pressure_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.pressure_continuous

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.restoring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.restoring

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.restoring.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.restoring.eq_1

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.restoring.eq_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.restoring.eq_2

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.restoring.eq_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.restoring.eq_3

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.restoring.eq_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.restoring.eq_4

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.restoring_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.restoring_continuous

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.restoring_meaning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.restoring_meaning

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.shearAmplitude' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.shearAmplitude

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.shearAmplitude.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.shearAmplitude.eq_1

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.shearAmplitude_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.shearAmplitude_pos

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.shearEnvelope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.shearEnvelope

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.shearEnvelope.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.shearEnvelope.eq_1

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.transverse_shear_cap_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.transverse_shear_cap_bound

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.upwardEnvelope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.upwardEnvelope

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.upwardEnvelope.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.upwardEnvelope.eq_1

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.upward_mixed_cap_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.upward_mixed_cap_bound

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.upward_normal_cap_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.upward_normal_cap_bound

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.upward_normal_cap_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.upward_normal_cap_integral

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.cosine_families_keep_nonlinear_restoring' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.cosine_families_keep_nonlinear_restoring

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.every_family_covers_both_slope_components' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.every_family_covers_both_slope_components

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.fixed_phase_is_nonzero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.fixed_phase_is_nonzero

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.flat_shear_uses_common_positive_tube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.flat_shear_uses_common_positive_tube

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.flat_shear_zero_slope_defect_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.flat_shear_zero_slope_defect_positive

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.mixed_phase_absolute_cross_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.mixed_phase_absolute_cross_positive

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.mixed_shear_is_longitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.mixed_shear_is_longitudinal

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.mixed_signed_load_trough_negative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.mixed_signed_load_trough_negative

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.original_four_cap_constants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.original_four_cap_constants

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.pure_shear_is_transverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.pure_shear_is_transverse

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.sampled_height_cannot_change_family_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.sampled_height_cannot_change_family_boundary

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.two_component_trial_slope_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.two_component_trial_slope_admitted

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.upward_candidate_cancellation_retains_positive_cross' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.upward_candidate_cancellation_retains_positive_cross

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.upward_complete_cap_strictly_exceeds_signed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.upward_complete_cap_strictly_exceeds_signed

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.upward_load_nonnegative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.upward_load_nonnegative

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.upward_load_peak_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.upward_load_peak_two

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.upward_load_trough_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.upward_load_trough_zero

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.upward_pressure_keeps_effective_stress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.upward_pressure_keeps_effective_stress

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.mixedMomentUpper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.mixedMomentUpper

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.mixedMomentUpper.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.mixedMomentUpper.eq_1

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment_le

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.phase

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.phase.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.phase.eq_1

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine.eq_1

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine_abs_mean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine_abs_mean

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine_continuous

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine_square_mean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine_square_mean

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_abs_phase_mean_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_abs_phase_mean_zero

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_mean_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_mean_zero

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.stressProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.stressProfile

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.stressProfile.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.stressProfile.eq_1

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.stressProfile_add_pi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.stressProfile_add_pi

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.stressProfile_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.stressProfile_continuous

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.stress_coordinate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.stress_coordinate

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.upwardMomentUpper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.upwardMomentUpper

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.upwardMomentUpper.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.upwardMomentUpper.eq_1

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment_le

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

/-- info: 'Navier.Semantics.TractionCapStationaryFootprint.observationNormSquared.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprint.observationNormSquared.eq_1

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

/-- info: 'Navier.Semantics.TractionCapStationaryFootprintRegressions.both_axis_endpoints_in_physical_disk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprintRegressions.both_axis_endpoints_in_physical_disk

/-- info: 'Navier.Semantics.TractionCapStationaryFootprintRegressions.centered_seam_outside_disk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprintRegressions.centered_seam_outside_disk

/-- info: 'Navier.Semantics.TractionCapStationaryFootprintRegressions.disk_is_strict_subarea' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprintRegressions.disk_is_strict_subarea

/-- info: 'Navier.Semantics.TractionCapStationaryFootprintRegressions.instantaneous_zero_height_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprintRegressions.instantaneous_zero_height_energy

/-- info: 'Navier.Semantics.TractionCapStationaryFootprintRegressions.kernel_at_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprintRegressions.kernel_at_origin

/-- info: 'Navier.Semantics.TractionCapStationaryFootprintRegressions.kernel_norm_and_rational_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprintRegressions.kernel_norm_and_rational_bound

/-- info: 'Navier.Semantics.TractionCapStationaryFootprintRegressions.origin_in_physical_disk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprintRegressions.origin_in_physical_disk

/-- info: 'Navier.Semantics.TractionCapStationaryFootprintRegressions.physical_constant_average' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprintRegressions.physical_constant_average

/-- info: 'Navier.Semantics.TractionCapStationaryFootprintRegressions.physical_negative_constant_average' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprintRegressions.physical_negative_constant_average

/-- info: 'Navier.Semantics.TractionCapStationaryFootprintRegressions.unit_square_corner_outside_disk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryFootprintRegressions.unit_square_corner_outside_disk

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

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.candidate_in_common_tube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.candidate_in_common_tube

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.centered_probability_area' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.centered_probability_area

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.nonlinear_flux_derivative_at_flat_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.nonlinear_flux_derivative_at_flat_point

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.nonlinear_remainder_strictly_negative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.nonlinear_remainder_strictly_negative

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.numeric_korn_constant_comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.numeric_korn_constant_comparison

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.numeric_korn_delta_margin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.numeric_korn_delta_margin

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.real_cosine_coefficient_has_half_square_mean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.real_cosine_coefficient_has_half_square_mean

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.reciprocal_remainder_at_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.reciprocal_remainder_at_zero

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.restoring_at_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.restoring_at_origin

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.transverse_unknown_slope_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.transverse_unknown_slope_admitted

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.transverse_unknown_slope_has_nonzero_defect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.transverse_unknown_slope_has_nonzero_defect

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.two_component_unknown_slope_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.two_component_unknown_slope_admitted

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.two_component_unknown_slope_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.two_component_unknown_slope_cap

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.unchanged_report_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.unchanged_report_cap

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

/-- info: 'Navier.Semantics.TractionCapWorkRegressions.adverse_work_equality_case' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapWorkRegressions.adverse_work_equality_case

/-- info: 'Navier.Semantics.TractionCapWorkRegressions.constantWorkWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapWorkRegressions.constantWorkWitness

/-- info: 'Navier.Semantics.TractionCapWorkRegressions.favorable_signed_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapWorkRegressions.favorable_signed_work

/-- info: 'Navier.Semantics.TractionCapWorkRegressions.nonzero_cap_zero_work_time_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapWorkRegressions.nonzero_cap_zero_work_time_composition

/-- info: 'Navier.Semantics.TractionCapWorkRegressions.norm_ledger_equality_case' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapWorkRegressions.norm_ledger_equality_case

/-- info: 'Navier.Semantics.TractionCapWorkRegressions.zero_cap_preserves_nonincrease' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapWorkRegressions.zero_cap_preserves_nonincrease

/-- info: 'Navier.Semantics.TractionCapWorkRegressions.zero_dissipation_forces_zero_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapWorkRegressions.zero_dissipation_forces_zero_work

/-- info: 'Navier.Semantics.TractionCapWorkRegressions.zero_energy_forces_zero_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapWorkRegressions.zero_energy_forces_zero_work

/-- info: 'Navier.Semantics.TractionCapWorkRegressions.zero_top_velocity_with_nonzero_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapWorkRegressions.zero_top_velocity_with_nonzero_cap

/-- info: 'Navier.Semantics.TractionCapWorkRegressions.zero_trace_nonzero_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.TractionCapWorkRegressions.zero_trace_nonzero_cap

/-- info: 'Navier.TractionCap.Acceptance.check_stationary_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Acceptance.check_stationary_eq

/-- info: 'Navier.TractionCap.AcceptanceRegressions.equality_inconclusive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.AcceptanceRegressions.equality_inconclusive

/-- info: 'Navier.TractionCap.AcceptanceRegressions.strict_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.AcceptanceRegressions.strict_decision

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

/-- info: 'Navier.TractionCap.Arithmetic.capacity.eq_1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.TractionCap.Arithmetic.capacity.eq_1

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

/-- info: 'Navier.TractionCap.Numeric.CapCross.eq_1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.CapCross.eq_1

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

/-- info: 'Navier.TractionCap.Numeric.HeightCross.eq_1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.HeightCross.eq_1

/-- info: 'Navier.TractionCap.Numeric.InitialCross' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.InitialCross

/-- info: 'Navier.TractionCap.Numeric.InitialCross.eq_1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.InitialCross.eq_1

/-- info: 'Navier.TractionCap.Numeric.Polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.Polynomial

/-- info: 'Navier.TractionCap.Numeric.PositiveRatio' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.PositiveRatio

/-- info: 'Navier.TractionCap.Numeric.PositiveRatio.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.PositiveRatio.eq_1

/-- info: 'Navier.TractionCap.Numeric.RadiusCross' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.RadiusCross

/-- info: 'Navier.TractionCap.Numeric.RadiusCross.eq_1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.RadiusCross.eq_1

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

/-- info: 'Navier.TractionCap.Numeric.ValidRatio.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.Numeric.ValidRatio.eq_1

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

/-- info: 'Navier.TractionCap.SignedNormalAnchors.Values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.Values

/-- info: 'Navier.TractionCap.SignedNormalAnchors.Values.cap_forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.Values.cap_forcing

/-- info: 'Navier.TractionCap.SignedNormalAnchors.Values.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.Values.casesOn

/-- info: 'Navier.TractionCap.SignedNormalAnchors.Values.defect_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.Values.defect_cap

/-- info: 'Navier.TractionCap.SignedNormalAnchors.Values.density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.Values.density

/-- info: 'Navier.TractionCap.SignedNormalAnchors.Values.depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.Values.depth

/-- info: 'Navier.TractionCap.SignedNormalAnchors.Values.gravity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.Values.gravity

/-- info: 'Navier.TractionCap.SignedNormalAnchors.Values.height_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.Values.height_upper

/-- info: 'Navier.TractionCap.SignedNormalAnchors.Values.horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.Values.horizon

/-- info: 'Navier.TractionCap.SignedNormalAnchors.Values.initial_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.Values.initial_power

/-- info: 'Navier.TractionCap.SignedNormalAnchors.Values.initial_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.Values.initial_radius

/-- info: 'Navier.TractionCap.SignedNormalAnchors.Values.korn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.Values.korn

/-- info: 'Navier.TractionCap.SignedNormalAnchors.Values.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.Values.mk

/-- info: 'Navier.TractionCap.SignedNormalAnchors.Values.observation_norm_squared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.Values.observation_norm_squared

/-- info: 'Navier.TractionCap.SignedNormalAnchors.Values.radius_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.Values.radius_upper

/-- info: 'Navier.TractionCap.SignedNormalAnchors.Values.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.Values.rec

/-- info: 'Navier.TractionCap.SignedNormalAnchors.Values.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.Values.recOn

/-- info: 'Navier.TractionCap.SignedNormalAnchors.Values.surface_tension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.Values.surface_tension

/-- info: 'Navier.TractionCap.SignedNormalAnchors.Values.tolerance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.Values.tolerance

/-- info: 'Navier.TractionCap.SignedNormalAnchors.Values.viscosity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.Values.viscosity

/-- info: 'Navier.TractionCap.SignedNormalAnchors.positiveInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.positiveInput

/-- info: 'Navier.TractionCap.SignedNormalAnchors.positiveInput.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.positiveInput.eq_1

/-- info: 'Navier.TractionCap.SignedNormalAnchors.positive_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.positive_polynomial

/-- info: 'Navier.TractionCap.SignedNormalAnchors.positive_published_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.positive_published_height

/-- info: 'Navier.TractionCap.SignedNormalAnchors.positive_source_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.positive_source_success

/-- info: 'Navier.TractionCap.SignedNormalAnchors.positive_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.positive_values

/-- info: 'Navier.TractionCap.SignedNormalAnchors.zeroInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.zeroInput

/-- info: 'Navier.TractionCap.SignedNormalAnchors.zeroInput.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.zeroInput.eq_1

/-- info: 'Navier.TractionCap.SignedNormalAnchors.zero_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.zero_polynomial

/-- info: 'Navier.TractionCap.SignedNormalAnchors.zero_published_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.zero_published_height

/-- info: 'Navier.TractionCap.SignedNormalAnchors.zero_source_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.zero_source_success

/-- info: 'Navier.TractionCap.SignedNormalAnchors.zero_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalAnchors.zero_values

/-- info: 'Navier.TractionCap.SignedNormalFootprint.heightError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalFootprint.heightError

/-- info: 'Navier.TractionCap.SignedNormalFootprint.observation_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalFootprint.observation_energy

/-- info: 'Navier.TractionCap.SignedNormalFootprint.positive_height_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalFootprint.positive_height_bound

/-- info: 'Navier.TractionCap.SignedNormalFootprint.positive_published_height_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalFootprint.positive_published_height_bound

/-- info: 'Navier.TractionCap.SignedNormalFootprint.positive_strict_accuracy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalFootprint.positive_strict_accuracy

/-- info: 'Navier.TractionCap.SignedNormalFootprint.zero_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalFootprint.zero_height_bound

/-- info: 'Navier.TractionCap.SignedNormalFootprint.zero_published_height_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalFootprint.zero_published_height_bound

/-- info: 'Navier.TractionCap.SignedNormalFootprint.zero_strict_accuracy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalFootprint.zero_strict_accuracy

/-- info: 'Navier.TractionCap.SignedNormalWork.BoundaryPremises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalWork.BoundaryPremises

/-- info: 'Navier.TractionCap.SignedNormalWork.BoundaryPremises.admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalWork.BoundaryPremises.admitted

/-- info: 'Navier.TractionCap.SignedNormalWork.BoundaryPremises.boundary_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalWork.BoundaryPremises.boundary_mem

/-- info: 'Navier.TractionCap.SignedNormalWork.BoundaryPremises.casesOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalWork.BoundaryPremises.casesOn

/-- info: 'Navier.TractionCap.SignedNormalWork.BoundaryPremises.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalWork.BoundaryPremises.mk

/-- info: 'Navier.TractionCap.SignedNormalWork.BoundaryPremises.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalWork.BoundaryPremises.rec

/-- info: 'Navier.TractionCap.SignedNormalWork.BoundaryPremises.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalWork.BoundaryPremises.recOn

/-- info: 'Navier.TractionCap.SignedNormalWork.BoundaryPremises.toEvolutionPremises' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalWork.BoundaryPremises.toEvolutionPremises

/-- info: 'Navier.TractionCap.SignedNormalWork.BoundaryPremises.top_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalWork.BoundaryPremises.top_mem

/-- info: 'Navier.TractionCap.SignedNormalWork.BoundaryPremises.top_norm_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalWork.BoundaryPremises.top_norm_eq

/-- info: 'Navier.TractionCap.SignedNormalWork.BoundaryPremises.work_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalWork.BoundaryPremises.work_bound

/-- info: 'Navier.TractionCap.SignedNormalWork.BoundaryPremises.work_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalWork.BoundaryPremises.work_eq

/-- info: 'Navier.TractionCap.SignedNormalWork.complete_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalWork.complete_cap

/-- info: 'Navier.TractionCap.SignedNormalWork.positive_radius_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalWork.positive_radius_bound

/-- info: 'Navier.TractionCap.SignedNormalWork.zero_radius_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.SignedNormalWork.zero_radius_bound

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.InitialBudget' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.InitialBudget

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.casesOn' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.casesOn

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.ctorElim' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.ctorElim

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.ctorElimType' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.ctorElimType

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.ctorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.ctorIdx

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.noConfusion

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.noConfusionType' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.noConfusionType

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.positive' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.positive

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.positive.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.positive.elim

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.positive.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.positive.sizeOf_spec

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.rec' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.rec

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.recOn' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.recOn

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.toCtorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.toCtorIdx

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.zero' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.zero

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.zero.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.zero.elim

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.zero.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.InitialBudget.zero.sizeOf_spec

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.Values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.Values

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.Values.cap_forcing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.Values.cap_forcing

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.Values.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.Values.casesOn

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.Values.defect_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.Values.defect_cap

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.Values.density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.Values.density

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.Values.depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.Values.depth

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.Values.gravity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.Values.gravity

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.Values.height_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.Values.height_upper

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.Values.horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.Values.horizon

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.Values.initial_power' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.Values.initial_power

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.Values.initial_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.Values.initial_radius

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.Values.korn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.Values.korn

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.Values.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.Values.mk

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.Values.observation_norm_squared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.Values.observation_norm_squared

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.Values.radius_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.Values.radius_upper

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.Values.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.Values.rec

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.Values.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.Values.recOn

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.Values.surface_tension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.Values.surface_tension

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.Values.tolerance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.Values.tolerance

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.Values.viscosity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.Values.viscosity

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.mixedSignedPositiveInput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.mixedSignedPositiveInput

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.mixedSignedPositiveInput.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.mixedSignedPositiveInput.eq_1

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.mixedSignedZeroInput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.mixedSignedZeroInput

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.mixedSignedZeroInput.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.mixedSignedZeroInput.eq_1

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_positive_published_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_positive_published_height

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_positive_source_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_positive_source_success

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_positive_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_positive_values

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_zero_published_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_zero_published_height

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_zero_source_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_zero_source_success

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_zero_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.mixed_signed_zero_values

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.transverseShearPositiveInput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.transverseShearPositiveInput

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.transverseShearPositiveInput.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.transverseShearPositiveInput.eq_1

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.transverseShearZeroInput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.transverseShearZeroInput

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.transverseShearZeroInput.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.transverseShearZeroInput.eq_1

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_positive_published_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_positive_published_height

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_positive_source_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_positive_source_success

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_positive_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_positive_values

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_zero_published_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_zero_published_height

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_zero_source_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_zero_source_success

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_zero_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.transverse_shear_zero_values

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upwardMixedPositiveInput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upwardMixedPositiveInput

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upwardMixedPositiveInput.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upwardMixedPositiveInput.eq_1

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upwardMixedZeroInput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upwardMixedZeroInput

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upwardMixedZeroInput.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upwardMixedZeroInput.eq_1

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upwardNormalPositiveInput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upwardNormalPositiveInput

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upwardNormalPositiveInput.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upwardNormalPositiveInput.eq_1

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upwardNormalZeroInput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upwardNormalZeroInput

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upwardNormalZeroInput.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upwardNormalZeroInput.eq_1

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_positive_published_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_positive_published_height

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_positive_source_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_positive_source_success

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_positive_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_positive_values

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_zero_published_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_zero_published_height

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_zero_source_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_zero_source_success

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_zero_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upward_mixed_zero_values

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upward_normal_positive_published_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upward_normal_positive_published_height

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upward_normal_positive_source_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upward_normal_positive_source_success

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upward_normal_positive_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upward_normal_positive_values

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upward_normal_zero_published_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upward_normal_zero_published_height

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upward_normal_zero_source_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upward_normal_zero_source_success

/-- info: 'Navier.TractionCap.StationaryFamilyAnchors.upward_normal_zero_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyAnchors.upward_normal_zero_values

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.admitted

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.boundary_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.boundary_mem

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.casesOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.casesOn

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.mk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.mk

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.rec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.rec

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.recOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.recOn

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.toEvolutionPremises' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.toEvolutionPremises

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.top_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.top_mem

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.top_norm_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.top_norm_eq

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.work_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.work_bound

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.work_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.BoundaryPremises.work_eq

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.cap_forcing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.cap_forcing

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.casesOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.casesOn

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.defect_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.defect_cap

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.height_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.height_upper

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.horizon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.horizon

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.initial_power' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.initial_power

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.initial_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.initial_radius

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.korn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.korn

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.match_1' does not depend on any axioms -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.match_1

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.match_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.match_3

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.match_5' does not depend on any axioms -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.match_5

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.match_7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.match_7

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.mk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.mk

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.observation_norm_squared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.observation_norm_squared

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.parameters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.parameters

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.radius_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.radius_upper

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.rec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.rec

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.recOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.recOn

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.tolerance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.WordIdentity.tolerance

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.complete_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.complete_cap

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.cosine_error_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.cosine_error_reference

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.defect_cap_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.defect_cap_value

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.flat_shear_error_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.flat_shear_error_reference

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.heightError' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.heightError

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.heightError.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.heightError.eq_1

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.height_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.height_bound

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.input

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.input.match_1' does not depend on any axioms -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.input.match_1

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.input_words' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.input_words

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.observation_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.observation_energy

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.observation_norm_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.observation_norm_value

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.publishedHeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.publishedHeight

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.published_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.published_height

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.published_height_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.published_height_bound

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.radius_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.radius_bound

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.source_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.source_success

/-- info: 'Navier.TractionCap.StationaryFamilyInterpretation.strict_accuracy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.StationaryFamilyInterpretation.strict_accuracy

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

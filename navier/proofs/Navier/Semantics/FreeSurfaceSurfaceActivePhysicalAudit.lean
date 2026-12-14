import Lean.Util.CollectAxioms
import Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra
import Navier.Semantics.FreeSurfaceSurfaceActiveBudget
import Navier.Semantics.FreeSurfaceSurfaceActiveCoefficients
import Navier.Semantics.FreeSurfaceSurfaceActiveConvection
import Navier.Semantics.FreeSurfaceSurfaceActiveDegree
import Navier.Semantics.FreeSurfaceSurfaceActiveFlux
import Navier.Semantics.FreeSurfaceSurfaceActiveFourier
import Navier.Semantics.FreeSurfaceSurfaceActiveHistory
import Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics
import Navier.Semantics.FreeSurfaceSurfaceActiveLinearUpper
import Navier.Semantics.FreeSurfaceSurfaceActiveMoments
import Navier.Semantics.FreeSurfaceSurfaceActiveProfiles
import Navier.Semantics.FreeSurfaceSurfaceActiveProjection
import Navier.Semantics.FreeSurfaceSurfaceActiveRegressions
import Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum
import Navier.Semantics.FreeSurfaceSurfaceActiveStress
import Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout
import Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial
import Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork
import Navier.Semantics.FreeSurfaceSurfaceActiveUpper
import Navier.Semantics.FreeSurfaceSurfaceActiveWeak
import Navier.Semantics.FreeSurfaceSurfaceActiveWork

/-! Complete physical-foundation owner/body/safety/axiom census. The single
History structure uses its actual kernel type/constructor/recursor; these are
reported separately from body-backed mathematical definitions and theorems. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActivePhysicalAudit
open Lean Elab Command
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

run_cmd do
  let env ← getEnv
  let modules := ["Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget",
    "Navier.Semantics.FreeSurfaceSurfaceActiveCoefficients",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection",
    "Navier.Semantics.FreeSurfaceSurfaceActiveDegree",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFourier",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics",
    "Navier.Semantics.FreeSurfaceSurfaceActiveLinearUpper",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection",
    "Navier.Semantics.FreeSurfaceSurfaceActiveRegressions",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork"]
  let entrypoints := ["Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.divergence_zero",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.bottom_zero",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.top_normal",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.physical_mass",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.physical_stiffness",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.massApply_inverse",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.physical_traction_work",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.physical_potential",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.projected_linear_equation",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.exact_reference_kinematics",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.restoring_exchange",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.restrict_heightAt",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.eight_wave_convection_eq",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.meanPotential_derivative",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.physical_projected_convection",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projected_full_equation",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.physical_top_flux",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.physical_bulk_energy_flux",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.mixedFromRest_flux",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.nonlinear_action_difference",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.raw_mean_action_zero",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.acceleration_synthesis",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.stress_top",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.stress_divergence",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.action_representation",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.all_test_work_bound",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.squaredWorkMajorant_physical",
    "Navier.Semantics.FreeSurfaceSurfaceActiveLinearUpper.all_test_reference_work_bound",
    "Navier.Semantics.FreeSurfaceSurfaceActiveDegree.profilePolynomial_meaning",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.coefficients_meaning",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.profile_square_moment",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.actual_majorant_meaning",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.unitBudget_meaning",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork.history_majorant_integral",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork.restriction_budget",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork.integrated_complete_work_bound",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.mixed_origin_seventh_order",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.reference_does_not_give_graph_kinematics"]
  let structural : List Name := [
    ``Navier.Semantics.FreeSurfaceSurfaceActiveHistory.History,
    ``Navier.Semantics.FreeSurfaceSurfaceActiveHistory.History.mk,
    ``Navier.Semantics.FreeSurfaceSurfaceActiveHistory.History.rec]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let owned := env.constants.toList.filterMap fun (declName, constInfo) => do
    let index ← env.getModuleIdxFor? declName
    if modules.contains env.header.moduleNames[index.toNat]!.toString then some (declName, constInfo) else none
  let expectedOwned := ["Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.Coeff",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.Height",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.Tensor",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.Vector",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.bottom_zero",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.convection",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.convection.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.divergence_zero",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.first",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.first._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.first.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.firstGradient",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.firstGradient.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.first_dr",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.first_dx",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.first_dy",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.height",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.height._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.height.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.heightGradient",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.heightGradient.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.height_dx",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.height_dy",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.interior",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.interior._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.interior.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.mixed",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.mixed.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.movingGraphDefect",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.movingGraphDefect._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.movingGraphDefect.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.movingGraphDefect_origin",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.raised",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.raised._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.raised.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.raised_graph_defect",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.raised_height_origin",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.second",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.second.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.secondGradient",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.secondGradient.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.second_dr",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.second_dx",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.second_dy",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.strain",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.strain.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.topNormal",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.topNormal.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.top_normal",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.two_direction_height",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.velocity",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.velocity.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.velocityGradient",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.velocityGradient.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.velocity_dr",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.velocity_dx",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.velocity_dy",
    "Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.vertical_velocity",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.Entry",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.TensorCoefficients",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.actualCoefficients",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.actualCoefficients.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.actual_majorant_continuous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.actual_majorant_meaning",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.coefficientBudget",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.coefficientBudget_meaning",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.coefficientMajorant",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.coefficientMajorant_continuous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.coefficientMajorant_formula",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.density",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.depthMoment",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.depthMoment_continuous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.depthMoment_integral",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.depthMoment_integral._simp_1_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.depthMoment_meaning",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.half_weighted_modes",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.polynomial_depth_continuous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.unitBudget",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.unitBudget_meaning",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.unitIntegral_sum",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.weight",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.weight._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.weight._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.weight.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.weight.eq_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveBudget.weight.match_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveCoefficients.cosine_primary_vertical",
    "Navier.Semantics.FreeSurfaceSurfaceActiveCoefficients.primaryCosine",
    "Navier.Semantics.FreeSurfaceSurfaceActiveCoefficients.primaryCosine._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveCoefficients.primaryCosine.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveCoefficients.primarySine",
    "Navier.Semantics.FreeSurfaceSurfaceActiveCoefficients.primarySine._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveCoefficients.primarySine._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveCoefficients.primarySine._proof_3",
    "Navier.Semantics.FreeSurfaceSurfaceActiveCoefficients.primarySine._proof_4",
    "Navier.Semantics.FreeSurfaceSurfaceActiveCoefficients.primarySine.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveCoefficients.sine_primary",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.closedConvection",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.cosine",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.cosine.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.cosineProduct",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.cosineProduct.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.cosine_horizontal",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.doubled_second_sine",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.doubled_third_cosine_zero",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.doubled_third_sine_zero",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.eight_wave_convection_eq",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.embed",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.embed._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.embed.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.firstVertical",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.firstVertical._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.firstVertical.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.firstVerticalDerivative",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.firstVerticalDerivative._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.firstVerticalDerivative.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.fullConvection",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.full_convection_eq",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.gradientC",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.gradientC._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.gradientC.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.gradientS",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.gradientS.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.gradient_primary",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.mean",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.mean.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.meanPotential",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.meanPotential.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.meanPotential_derivative",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.meanPotential_top",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.meanProduct",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.meanProduct.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.pair_product",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.primarySeries",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.primarySeries.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.raw_mean",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.secondVertical",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.secondVertical.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.secondVerticalDerivative",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.secondVerticalDerivative.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.series_product",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.sine",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.sine.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.sineProduct",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.sineProduct.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.sine_vertical",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.velocityC",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.velocityC.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.velocityS",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.velocityS.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveConvection.velocity_primary",
    "Navier.Semantics.FreeSurfaceSurfaceActiveDegree.constantDepth",
    "Navier.Semantics.FreeSurfaceSurfaceActiveDegree.constantDepth.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveDegree.doublePrimitive_quadratic",
    "Navier.Semantics.FreeSurfaceSurfaceActiveDegree.horizontal_affine_quadratic",
    "Navier.Semantics.FreeSurfaceSurfaceActiveDegree.horizontal_doublePrimitive_quadratic",
    "Navier.Semantics.FreeSurfaceSurfaceActiveDegree.horizontal_primitive_quadratic",
    "Navier.Semantics.FreeSurfaceSurfaceActiveDegree.meanDepth",
    "Navier.Semantics.FreeSurfaceSurfaceActiveDegree.meanDepth._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveDegree.meanDepth._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveDegree.meanDepth.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveDegree.primitive_quadratic",
    "Navier.Semantics.FreeSurfaceSurfaceActiveDegree.profileDepth",
    "Navier.Semantics.FreeSurfaceSurfaceActiveDegree.profileDepth._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveDegree.profileDepth.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveDegree.profileDepth.eq_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveDegree.profileDepth.match_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveDegree.profilePolynomial",
    "Navier.Semantics.FreeSurfaceSurfaceActiveDegree.profilePolynomial.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveDegree.profilePolynomial_meaning",
    "Navier.Semantics.FreeSurfaceSurfaceActiveDegree.profile_depth_polynomial",
    "Navier.Semantics.FreeSurfaceSurfaceActiveDegree.profile_time_quadratic",
    "Navier.Semantics.FreeSurfaceSurfaceActiveDegree.vertical_affine_quadratic",
    "Navier.Semantics.FreeSurfaceSurfaceActiveDegree.vertical_primitive_quadratic",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.kineticCosine",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.kineticCosine.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.kineticMean",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.kineticMean._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.kineticSine",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.kinetic_series",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.mixedFromRest_flux",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.mixedFromRest_flux._simp_1_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.mixedFromRest_flux_positive",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.mixed_flux",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.nonlinear_energy_flux",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.normalCosine",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.normalCosine._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.normalCosine.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.normal_series",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.physical_bulk_energy_flux",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.physical_top_flux",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.series_div",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.sum_series",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.topFlux",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.topFlux._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.topFlux._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.topFlux.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFlux.topFlux_smul",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFourier.catalog",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFourier.catalog._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFourier.catalog._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFourier.catalog._proof_3",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFourier.catalog.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFourier.horizontal_bilinear",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFourier.horizontal_mean",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFourier.horizontal_mean_bilinear",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFourier.quadrature_height",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFourier.quadrature_height._simp_1_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFourier.quadrature_height._simp_1_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFourier.quadrature_height._simp_1_3",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFourier.quadrature_height._simp_1_4",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFourier.quadrature_height._simp_1_5",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFourier.quadrature_height._simp_1_6",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFourier.quadrature_height._simp_1_7",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFourier.series",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFourier.series.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveFourier.series_continuous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.History",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.History._sizeOf_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.History._sizeOf_inst",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.History.anchor",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.History.casesOn",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.History.ctorIdx",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.History.initial",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.History.initialHeight",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.History.mk",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.History.mk._flat_ctor",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.History.mk.inj",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.History.mk.injEq",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.History.mk.noConfusion",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.History.mk.sizeOf_spec",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.History.noConfusion",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.History.noConfusionType",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.History.rate",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.History.rec",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.History.recOn",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.at_anchor",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.at_derivative",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.exact_reference_kinematics",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.heightAt",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.heightAt._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.heightAt.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.heightAt_anchor",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.heightAt_derivative",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.mixedFromRest",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.mixedFromRest.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.mixedFromRest_both_heights_positive",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.mixedFromRest_heights",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.mixedFromRest_heights._simp_1_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.mixedFromRest_rate",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.normalCoefficients",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.normalCoefficients._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.normalCoefficients.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.projected",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.projected.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.projected_initial_equation",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.restoring_exchange",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.restrict",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.restrict.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.restrict_at",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.restrict_heightAt",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.restrict_rate",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.unitNormal",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.unitNormal.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.unitShear",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.unitShear.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.velocityAt",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistory.velocityAt.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.heightSumCoefficient",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.heightSumCoefficient._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.heightSumCoefficient._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.heightSumCoefficient.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.horizontalGraphAdvection",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.mixedRate",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.mixedRate._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.mixedRate._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.mixedRate._proof_3",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.mixedRate._proof_4",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.mixedRate._proof_5",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.mixedRate._proof_6",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.mixedRate.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.mixed_advection_off_axis",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.mixed_graph_defect_off_axis",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.mixed_height_sum",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.mixed_origin_graph_defect",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.mixed_origin_seventh_order",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.mixed_rate_contact",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.mixed_rate_contact._simp_1_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.mixed_small_time_advection",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.mixed_small_time_graph_defect",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.mixed_velocity",
    "Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.reference_does_not_give_graph_kinematics",
    "Navier.Semantics.FreeSurfaceSurfaceActiveLinearUpper.accelerationVector_zero",
    "Navier.Semantics.FreeSurfaceSurfaceActiveLinearUpper.all_test_reference_work_bound",
    "Navier.Semantics.FreeSurfaceSurfaceActiveLinearUpper.convection_zero",
    "Navier.Semantics.FreeSurfaceSurfaceActiveLinearUpper.linearTensor",
    "Navier.Semantics.FreeSurfaceSurfaceActiveLinearUpper.linearTensorL2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveLinearUpper.linearTensorL2_physical",
    "Navier.Semantics.FreeSurfaceSurfaceActiveLinearUpper.linearTensor_continuous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveLinearUpper.linear_action_representation",
    "Navier.Semantics.FreeSurfaceSurfaceActiveLinearUpper.squaredLinearMajorant",
    "Navier.Semantics.FreeSurfaceSurfaceActiveLinearUpper.squaredLinearMajorant.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveLinearUpper.squaredLinearMajorant_physical",
    "Navier.Semantics.FreeSurfaceSurfaceActiveLinearUpper.velocity_zero",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.convection_continuous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.cross",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.cross.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.depthCos",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.depthCos.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.depthSin",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.depthSin.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.gradientCos",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.gradientCos.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.gradientSin",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.gradientSin._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.gradientSin._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.gradientSin.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.gradient_continuous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.gradient_series",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.horizontal_strain_continuous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.mass",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.mass._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.mass._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.mass._proof_3",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.mass._proof_4",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.mass._proof_5",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.mass.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.massApply",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.massApply.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.massApply_injective",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.massApply_inverse",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.massApply_inverse._simp_1_3",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.massApply_represents",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.massInverse",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.massInverse._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.massInverse._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.massInverse._proof_3",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.massInverse._proof_4",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.massInverse.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.massInverse_apply",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.massInverse_apply._simp_1_3",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.massPolynomial",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.massPolynomial._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.massPolynomial._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.massPolynomial._proof_3",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.massPolynomial.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.mass_coercive",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.mass_completion",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.mass_horizontal",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.mass_integral",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.physical_mass",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.physical_stiffness",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.stiffness",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.stiffness._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.stiffness._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.stiffness._proof_3",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.stiffness._proof_4",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.stiffness._proof_5",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.stiffness._proof_6",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.stiffness.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.stiffnessPolynomial",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.stiffnessPolynomial._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.stiffnessPolynomial._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.stiffnessPolynomial._proof_3",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.stiffnessPolynomial._proof_4",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.stiffnessPolynomial._proof_5",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.stiffnessPolynomial._proof_6",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.stiffnessPolynomial._proof_7",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.stiffnessPolynomial._proof_8",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.stiffnessPolynomial.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.stiffness_coercive",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.stiffness_completion",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.stiffness_horizontal",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.stiffness_integral",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.strainCos",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.strainCos.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.strainSin",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.strainSin.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.strain_continuous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.strain_series",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.velocityCos",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.velocityCos.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.velocitySin",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.velocitySin._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.velocitySin._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.velocitySin.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.velocity_continuous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveMoments.velocity_series",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.acceleration_synthesis",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.cosine_closed_vertical",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.cosine_tail_vertical",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.horizontalCoefficients",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.horizontalCoefficients._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.horizontalCoefficients.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.horizontalCoefficients_vertical_zero",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.horizontal_evaluation",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.nonlinearCosine",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.nonlinearCosine.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.nonlinearSine",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.nonlinearSine._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.nonlinearSine._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.nonlinearSine.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.nonlinearSine.match_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.sine_closed",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.sine_tail",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.sine_tail._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.tailCosine",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.tailCosine.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.tailSine",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.tailSine._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.tailSine._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.tailSine._proof_3",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.tailSine._proof_4",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.tailSine.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.velocityCosine",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.velocityCosine.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.velocitySine",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.velocitySine.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.velocity_synthesis",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.verticalCoefficients",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.verticalCoefficients.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.vertical_evaluation",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.convection_series",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.from_rest_rates",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.fullRate",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.fullRhs",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.horizontal_convection_continuous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.horizontal_velocity_continuous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.nonlinearWork",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.nonlinearWork.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.physical_projected_convection",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projectedConvection",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projectedConvection._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projectedConvection._proof_10",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projectedConvection._proof_11",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projectedConvection._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projectedConvection._proof_3",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projectedConvection._proof_4",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projectedConvection._proof_5",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projectedConvection._proof_6",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projectedConvection._proof_7",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projectedConvection._proof_8",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projectedConvection._proof_9",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projectedConvection.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projected_full_equation",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projectionPolynomial",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projectionPolynomial._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projectionPolynomial._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projectionPolynomial._proof_3",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projectionPolynomial._proof_4",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projectionPolynomial._proof_5",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projectionPolynomial._proof_6",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projectionPolynomial._proof_7",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projectionPolynomial.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projectionProfile",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projectionProfile.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projectionProfile_integral",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projection_horizontal",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.selected_product",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.velocityCos",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.velocityCos.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.velocitySin",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.velocitySin.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveProjection.velocity_series",
    "Navier.Semantics.FreeSurfaceSurfaceActiveRegressions.graphHorizontalAdvection",
    "Navier.Semantics.FreeSurfaceSurfaceActiveRegressions.off_origin_height",
    "Navier.Semantics.FreeSurfaceSurfaceActiveRegressions.off_origin_horizontal_advection",
    "Navier.Semantics.FreeSurfaceSurfaceActiveRegressions.off_origin_horizontal_advection_nonzero",
    "Navier.Semantics.FreeSurfaceSurfaceActiveRegressions.off_origin_moving_graph_defect",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.cos_cos",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.cos_minus",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.cosineCosine",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.cosineCosine.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.cosineCosine_delta",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.cosineCosine_delta._simp_1_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.minus",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.minus.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.minusSign",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.minusSign.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.phase",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.phase._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.phase.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.phase_minus",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.phase_plus",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.plus",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.plus._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.plus.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.primary",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.primary._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.primary.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.productMean",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.productMean.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.sin_cos",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.sin_minus",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.sin_sin",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.sineCosine",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.sineCosine.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.sineCosine_delta",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.sineCosine_delta._simp_1_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.sineSine",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.sineSine.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.sineSine_delta",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.sineSine_delta._simp_1_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.Mode",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.boundaryCosine",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.boundaryCosine._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.boundaryCosine._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.boundaryCosine.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.boundarySine",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.boundarySine._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.boundarySine._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.boundarySine.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.boundarySine_vertical_zero",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.boundary_synthesis",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.boundary_transverse",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.cosine_period_x",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.cosine_period_y",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.horizontal",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.horizontal.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.horizontal.eq_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.horizontalDerivative",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.horizontalDerivative.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.horizontalDerivative.eq_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.horizontalWave",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.horizontalWave.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.horizontal_dx",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.horizontal_dy",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.horizontal_test",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.mode_divergence",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.phase_dx",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.phase_dy",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.profile",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.profile.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.profile.eq_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.profile.match_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.profileDerivative",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.profileDerivative.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.profileDerivative.eq_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.profileDerivative_continuous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.profile_derivative",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.profile_smooth",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.sine_period_x",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.sine_period_y",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.stress",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.stress.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.stressDerivative",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.stressDerivative.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.stress_divergence",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.stress_dr",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.stress_dx",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.stress_dy",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.stress_symmetric",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.stress_top",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.verticalProfile",
    "Navier.Semantics.FreeSurfaceSurfaceActiveStress.verticalProfile.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.completeTensor_synthesis",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.cosineEntry",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.cosineEntry._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.cosineEntry.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.extend",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.extend.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.extend_castSucc",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.extend_last",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.horizontal_mean_square",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.horizontal_mean_square._simp_1_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.instDecidableCosineEntry",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.primaryViscous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.primaryViscous._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.primaryViscous._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.primaryViscous._proof_3",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.primaryViscous.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.retainedSeries",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.retainedSeries.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.retained_mean_square",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.retained_mean_square._simp_1_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.series_extend",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.stress_horizontal_relayout",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.tensorHorizontal",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.tensorHorizontal.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.tensorHorizontal.eq_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.tensorHorizontal.match_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.tensorProfile",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.tensorProfile.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.tensorProfile.eq_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.tensor_horizontal_square",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.tensor_mean_series",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.viscousProfile",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.viscousProfile.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.viscous_synthesis",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.coefficient_count",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.coefficients",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.coefficients.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.coefficients.eq_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.coefficients.match_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.coefficients_meaning",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.evaluate_linear_depth",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.ordered_square_product_count",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.profile_square_moment",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.profile_square_moment._simp_1_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.square_degrees",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.square_degrees._proof_1_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.viscousDepth",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.viscousDepth._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.viscousDepth._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.viscousDepth._proof_3",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.viscousDepth.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.viscousPolynomial",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.viscousPolynomial.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.viscousPolynomial_meaning",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.viscous_affine",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.viscous_depth_polynomial",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork.height_normalized",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork.historyAction",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork.historyAction.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork.historyBudget",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork.historyBudget._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork.historyBudget.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork.historyBudget_nonnegative",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork.historyMajorant",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork.history_majorant_continuous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork.history_majorant_integral",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork.history_majorant_nonnegative",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork.integrated_complete_work_bound",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork.restriction_action",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork.restriction_budget",
    "Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork.velocity_normalized",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.acceleration_green",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.acceleration_green_component",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.acceleration_green_component._simp_1_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.action_representation",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.all_test_work_bound",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.auxiliaryTensorL2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.auxiliaryTensorL2.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.auxiliary_symmetric",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.boundary_weak_pairing",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.completeTensor",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.completeTensorL2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.completeTensorL2_physical",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.completeTensor_continuous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.continuous_top_mul_integrable",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.green_component",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.horizontalDerivative_continuous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.horizontal_partial",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.mode_top_pairing",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.separated",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.separated.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.separatedDerivative",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.separatedDerivative._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.separatedDerivative.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.separatedDerivative_continuous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.separatedTop_continuous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.separated_continuous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.squaredWorkMajorant",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.squaredWorkMajorant.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.squaredWorkMajorant_physical",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.stressDivergenceEntry_continuous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.stress_continuous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveUpper.top_coefficient_inner",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.acceleration",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.acceleration.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.accelerationVector",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.accelerationVector.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.accelerationVector_split",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.acceleration_continuous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.acceleration_pairing",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.boundaryValue",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.boundaryValue.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.boundaryVector",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.boundaryVector._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.boundary_continuous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.boundary_pairing",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.c1FullAction",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.c1LinearAction",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.candidate",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.candidate._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.candidate._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.candidate._proof_3",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.candidateScalar",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.candidateScalar._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.candidateScalar._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.candidateScalar._proof_3",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.candidateScalar._proof_4",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.candidate_compatible",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.candidate_derivative",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.candidate_top_normal",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.convectionVector",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.fullAction",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.fullAction_embed",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.linearAction",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.linearAction_embed",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.nonlinear_action_difference",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.raw_mean_action_zero",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.topL2_inner",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.velocityVector",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.velocity_pairing",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.viscous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.viscousTensor",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWeak.viscous_continuous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.Shear",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.from_rest_rates",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.from_rest_rates._simp_1_6",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.heightCos",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.heightCos.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.heightGradientSin",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.heightGradientSin.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.heightGradient_dx",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.heightGradient_dy",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.heightGradient_series",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.heightLaplacian",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.height_series",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.linearRate",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.linearRate.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.linearRhs",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.linearRhs.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.loadApply",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.loadApply.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.loadApply_represents",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.physical_potential",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.physical_restoring_work",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.physical_traction_work",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.potential",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.potential._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.potential.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.projected_linear_equation",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.restoring",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.restoring.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.restoringApply",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.restoringApply.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.restoringApply_represents",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.restoringWork",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.restoringWork.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.restoring_eq",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.stiffnessApply",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.stiffnessApply._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.stiffnessApply._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.stiffnessApply._proof_3",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.stiffnessApply._proof_4",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.stiffnessApply._proof_5",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.stiffnessApply._proof_6",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.stiffnessApply._proof_7",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.stiffnessApply._proof_8",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.stiffnessApply._proof_9",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.stiffnessApply.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.stiffnessApply_represents",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.traction",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.traction._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.traction._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.traction._proof_3",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.traction.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.tractionCos",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.tractionCos.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.tractionSin",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.tractionSin.eq_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.traction_continuous",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.traction_series",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.work",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.work._proof_1",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.work._proof_2",
    "Navier.Semantics.FreeSurfaceSurfaceActiveWork.work.eq_1",
    "Navier.Semantics.FreeSurfaceTriadTestClosure.tensorL2.eq_1",
    "Navier.Semantics.FreeSurfaceTriadTestClosure.vectorL2.eq_1",
    "Navier.Semantics.FreeSurfaceWeakPeriodic.horizontalL2.eq_1",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveBudget.0.Navier.Semantics.FreeSurfaceSurfaceActiveBudget.weight.match_1.eq_1",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveBudget.0.Navier.Semantics.FreeSurfaceSurfaceActiveBudget.weight.match_1.eq_2",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveBudget.0.Navier.Semantics.FreeSurfaceSurfaceActiveBudget.weight.match_1.splitter",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveDegree.0.Navier.Semantics.FreeSurfaceSurfaceActiveDegree.profileDepth.match_1.eq_1",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveDegree.0.Navier.Semantics.FreeSurfaceSurfaceActiveDegree.profileDepth.match_1.eq_2",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveDegree.0.Navier.Semantics.FreeSurfaceSurfaceActiveDegree.profileDepth.match_1.splitter",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveFlux.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_1",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveFlux.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_2",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveFlux.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_3",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveFlux.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_4",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveFlux.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_5",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveFlux.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_6",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveFlux.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_7",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveFlux.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_8",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveFlux.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_9",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveFlux.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.splitter",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.0.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.nonlinearSine.match_1.eq_1",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.0.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.nonlinearSine.match_1.eq_2",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.0.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.nonlinearSine.match_1.eq_3",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.0.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.nonlinearSine.match_1.eq_4",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.0.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.nonlinearSine.match_1.eq_5",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.0.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.nonlinearSine.match_1.eq_6",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.0.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.nonlinearSine.match_1.eq_7",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.0.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.nonlinearSine.match_1.eq_8",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.0.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.nonlinearSine.match_1.splitter",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_1",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_2",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_3",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_4",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_5",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_6",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_7",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_8",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_9",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.splitter",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProjection.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_1",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProjection.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_2",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProjection.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_3",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProjection.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_4",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProjection.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_5",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProjection.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_6",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProjection.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_7",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProjection.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_8",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProjection.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_9",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveProjection.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.splitter",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_1",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_2",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_3",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_4",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_5",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_6",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_7",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_8",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_9",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.splitter",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveStress.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_1",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveStress.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_2",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveStress.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_3",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveStress.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_4",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveStress.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_5",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveStress.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_6",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveStress.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_7",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveStress.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_8",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveStress.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_9",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveStress.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.splitter",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveStress.0.Navier.Semantics.FreeSurfaceSurfaceActiveStress.profile.match_1.eq_1",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveStress.0.Navier.Semantics.FreeSurfaceSurfaceActiveStress.profile.match_1.eq_2",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveStress.0.Navier.Semantics.FreeSurfaceSurfaceActiveStress.profile.match_1.splitter",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_1",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_2",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_3",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_4",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_5",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_6",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_7",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_8",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.eq_9",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.0.Navier.Semantics.FreeSurfaceSurfaceActiveSpectrum.wave.match_1.splitter",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.0.Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.tensorHorizontal.match_1.eq_1",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.0.Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.tensorHorizontal.match_1.eq_2",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.0.Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout.tensorHorizontal.match_1.splitter",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.0.Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.coefficients.match_1.eq_1",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.0.Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.coefficients.match_1.eq_2",
    "_private.Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.0.Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.coefficients.match_1.splitter"]
  let ownedNames := owned.map (fun (n, _) => n.toString)
  unless owned.length == 849 && expectedOwned.all ownedNames.contains do
    throwError "physical foundation declaration inventory changed"
  for moduleName in modules do
    unless owned.any (fun (declName, _) => match env.getModuleIdxFor? declName with
      | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
      | none => false) do throwError "physical foundation module absent: {moduleName}"
  for declName in structural do
    unless owned.any (fun (n, _) => n == declName) do throwError "History kernel declaration absent: {declName}"
  for name in entrypoints do
    unless owned.any (fun (declName, _) => declName.toString == name) do
      throwError "physical foundation entrypoint absent or wrong owner: {name}"
  let publicNames := owned.filterMap fun (declName, _) => if !declName.isInternal then some declName.toString else none
  let mut rows : Array Json := #[]
  let mut frontierRows : Array Json := #[]
  let mut bodyCount := 0
  let mut kernelCount := 0
  for (declName, constInfo) in owned do
    if constInfo.isUnsafe || constInfo.isPartial then throwError "unsafe or partial owned declaration: {declName}"
    let kind := match constInfo with
      | .axiomInfo _ => "axiom"
      | .defnInfo _ => "definition"
      | .thmInfo _ => "theorem"
      | .opaqueInfo _ => "opaque"
      | .quotInfo _ => "quotient"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
    if kind == "axiom" || kind == "quotient" then throwError "new primitive or axiom: {declName}"
    let bodyAvailable := (constInfo.value? (allowOpaque := true)).isSome
    if bodyAvailable then
      bodyCount := bodyCount + 1
    else
      unless structural.contains declName do throwError "unexpected bodyless owned declaration: {declName} ({kind})"
      unless kind == "inductive" || kind == "constructor" || kind == "recursor" do
        throwError "unapproved bodyless kernel kind: {declName} ({kind})"
      kernelCount := kernelCount + 1
    let axioms ← Lean.collectAxioms declName
    for axiomName in axioms do
      unless allowed.contains axiomName do throwError "unapproved axiom {axiomName} reachable from {declName}"
    let statement ← liftTermElabM <| withOptions (fun options =>
      ((options.setBool `pp.fullNames true).setBool `pp.universes true).setBool `pp.proofs false)
      (Meta.ppExpr constInfo.type)
    let row := Json.mkObj [
      ("name", toJson declName.toString), ("kind", toJson kind), ("statement", toJson statement.pretty),
      ("is_unsafe", toJson constInfo.isUnsafe), ("is_partial", toJson constInfo.isPartial),
      ("body_available", toJson bodyAvailable), ("axioms", toJson (axioms.toList.map Name.toString))]
    rows := rows.push row
    if entrypoints.contains declName.toString then frontierRows := frontierRows.push row
  unless bodyCount == 846 && publicNames.length == 609 do
    throwError "physical foundation body/public census changed"
  unless kernelCount == 3 do throwError "History structural census changed: {kernelCount}"
  let mut imports : Array Json := #[]
  for moduleName in env.header.moduleNames do
    let file ← liftIO (Lean.findOLean moduleName)
    imports := imports.push (Json.mkObj [("module", toJson moduleName.toString), ("lookup", toJson file.toString)])
  let report := Json.mkObj [
    ("status", toJson "pass"), ("scope", toJson "22 physical fixed-reference foundation modules only"),
    ("modules", toJson modules), ("owned_count", toJson owned.length),
    ("body_count", toJson bodyCount), ("kernel_declaration_count", toJson kernelCount),
    ("public_names", toJson publicNames), ("owned", Json.arr rows), ("frontiers", Json.arr frontierRows),
    ("allowed_axioms", toJson (allowed.map Name.toString)), ("imports", Json.arr imports)]
  if let some destination ← liftIO (IO.getEnv "NAVIER_SURFACE_ACTIVE_PHYSICAL_AUDIT") then
    let file := System.FilePath.mk destination
    unless file.isAbsolute do throwError "physical audit output must be absolute"
    if ← liftIO file.pathExists then throwError "physical audit output already exists"
    liftIO (IO.FS.writeFile file (report.pretty ++ "\n"))

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.bottom_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.bottom_zero

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.divergence_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.divergence_zero

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.top_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveAlgebra.top_normal

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveBudget.actual_majorant_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveBudget.actual_majorant_meaning

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveBudget.unitBudget_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveBudget.unitBudget_meaning

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveConvection.eight_wave_convection_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveConvection.eight_wave_convection_eq

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveConvection.meanPotential_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveConvection.meanPotential_derivative

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveDegree.profilePolynomial_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveDegree.profilePolynomial_meaning

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveFlux.mixedFromRest_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveFlux.mixedFromRest_flux

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveFlux.physical_bulk_energy_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveFlux.physical_bulk_energy_flux

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveFlux.physical_top_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveFlux.physical_top_flux

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveHistory.exact_reference_kinematics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveHistory.exact_reference_kinematics

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveHistory.restoring_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveHistory.restoring_exchange

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveHistory.restrict_heightAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveHistory.restrict_heightAt

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.mixed_origin_seventh_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.mixed_origin_seventh_order

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.reference_does_not_give_graph_kinematics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveHistoryDiagnostics.reference_does_not_give_graph_kinematics

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveLinearUpper.all_test_reference_work_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveLinearUpper.all_test_reference_work_bound

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveMoments.massApply_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveMoments.massApply_inverse

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveMoments.physical_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveMoments.physical_mass

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveMoments.physical_stiffness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveMoments.physical_stiffness

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.acceleration_synthesis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveProfiles.acceleration_synthesis

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveProjection.physical_projected_convection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveProjection.physical_projected_convection

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projected_full_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveProjection.projected_full_equation

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveStress.stress_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveStress.stress_divergence

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveStress.stress_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveStress.stress_top

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.coefficients_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.coefficients_meaning

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.profile_square_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial.profile_square_moment

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork.history_majorant_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork.history_majorant_integral

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork.integrated_complete_work_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork.integrated_complete_work_bound

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork.restriction_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork.restriction_budget

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveUpper.action_representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveUpper.action_representation

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveUpper.all_test_work_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveUpper.all_test_work_bound

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveUpper.squaredWorkMajorant_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveUpper.squaredWorkMajorant_physical

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveWeak.nonlinear_action_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveWeak.nonlinear_action_difference

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveWeak.raw_mean_action_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveWeak.raw_mean_action_zero

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveWork.physical_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveWork.physical_potential

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveWork.physical_traction_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveWork.physical_traction_work

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveWork.projected_linear_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveWork.projected_linear_equation

end Navier.Semantics.FreeSurfaceSurfaceActivePhysicalAudit

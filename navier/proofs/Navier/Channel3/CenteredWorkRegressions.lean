import Navier.Channel3.CenteredSourceRegressions
import Navier.Channel3.GatherRegressions

/-! Independent work channels for nonzero-divergence, deliberately unsolved
stages. Original old/forces and two physical pressures remain those of the
source-backed anisotropic fixture; convection is included in each residual. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.CenteredWorkRegressions

open FaceTable CenteredSelectors CenteredCoordinates CenteredFlux CenteredTransport CenteredStokes

noncomputable section

abbrev grid := noncubicLayout
abbrev admitted := noncubic_layout_admitted

def cutFlag : Datum → Nat | .normalCut _ _ => 1 | _ => 0

theorem constant_cut_value (values : Axis3 → ℝ) (face : Faces grid) (forward : Bool) :
    cutValue grid (cutFlux grid (Regressions.field values)) (selected grid admitted face .Y forward) =
      (cutFlag (datum grid (selected grid admitted face .Y forward)) : ℝ) * values .Y ^ 2 / 4 := by
  cases chosen : selected grid admitted face .Y forward with
  | interior minus plus first second => simp only [cutValue, cutFlag, datum, Nat.cast_zero, zero_mul, zero_div]
  | normalCut tag stored =>
    have meaning := selected_cut_meaning grid admitted face stored .Y forward tag chosen
    have component : axis grid admitted stored = .Y := by rw [meaning.2.1, meaning.2.2.2.1]
    simp only [cutValue, cutFlux, Regressions.field, Viscosity.constant, component, cutFlag, datum, Nat.cast_one, one_mul]
  | closedWall tag => simp only [cutValue, cutFlag, datum, Nat.cast_zero, zero_mul, zero_div]

theorem constant_cut_sum (values : Axis3 → ℝ) (forward : Bool) :
    (∑ face, cutValue grid (cutFlux grid (Regressions.field values)) (selected grid admitted face .Y forward)) =
      15 * values .Y ^ 2 / 4 := by
  simp only [constant_cut_value, selected_description]
  have count : (∑ face : Faces grid, cutFlag (description grid face.val .Y forward)) = 15 := by
    cases forward <;> decide +kernel
  have count_real : (∑ face : Faces grid, (cutFlag (description grid face.val .Y forward) : ℝ)) = 15 := by
    exact_mod_cast count
  simp only [mul_div_assoc, ← sum_mul, count_real]

theorem constant_convection_pair (values : Axis3 → ℝ) :
    (∑ face, Regressions.field values face * convection grid admitted Regressions.inverseSpacing (Regressions.field values) face) = 0 := by
  have interior (face : Faces grid) (direction : Axis3) :
      interiorPairing grid (Regressions.field values) (flux grid (Regressions.field values)) (selected grid admitted face direction true) = 0 := by
    cases chosen : selected grid admitted face direction true with
    | interior minus plus first second =>
      have components := selected_components grid admitted face minus plus first second direction true chosen
      simp only [interiorPairing, Regressions.field, Viscosity.constant, components.1, components.2.1, sub_self, zero_mul]
    | normalCut tag stored => rfl
    | closedWall tag => rfl
  have cut (face : Faces grid) (forward : Bool) :
      cutPairing grid (Regressions.field values) (cutFlux grid (Regressions.field values)) (selected grid admitted face .Y forward) =
        values .Y * cutValue grid (cutFlux grid (Regressions.field values)) (selected grid admitted face .Y forward) := by
    cases chosen : selected grid admitted face .Y forward with
    | interior minus plus first second => simp only [cutPairing, cutValue, mul_zero]
    | normalCut tag stored =>
      have meaning := selected_cut_meaning grid admitted face stored .Y forward tag chosen
      have component : axis grid admitted stored = .Y := by rw [meaning.2.1, meaning.2.2.2.1]
      simp only [cutPairing, cutValue, Regressions.field, Viscosity.constant, component]
    | closedWall tag => simp only [cutPairing, cutValue, mul_zero]
  simp only [convection, CenteredFlux.gather_eq_scatter]
  rw [scatter_pairing]
  simp only [interior, cut, mul_zero, sum_const_zero, zero_add, ← mul_sum, constant_cut_sum]
  ring

theorem convection_nonzero : convection grid admitted Regressions.inverseSpacing (Regressions.stages 0) ⟨0, by decide⟩ = 4 := by
  have lifted : Regressions.stages 0 = CenteredRegressionEvaluation.lift grid
      (fun slot => match componentAt grid slot with | .X => (2 : ℚ) | .Y => 1 | .Z => -1) := by
    funext face
    rw [show Regressions.stages 0 face = Regressions.field Regressions.firstValues face from rfl,
      Regressions.field, Viscosity.constant, (block_description grid admitted face).1]
    simp only [CenteredRegressionEvaluation.lift]
    cases componentAt grid face.val <;> norm_num [Regressions.firstValues]
  let rationalCoefficients : Axis3 → ℚ := fun direction => match direction with | .X => 1 | .Y => 2 | .Z => 3
  have coefficients : ∀ direction, (Regressions.inverseSpacing direction : ℝ) =
      (rationalCoefficients direction : ℝ) := by
    intro direction
    cases direction <;> norm_num [Regressions.inverseSpacing, rationalCoefficients]
  rw [lifted, CenteredRegressionEvaluation.convection_cast grid admitted _ rationalCoefficients coefficients]
  norm_num [CenteredRegressionEvaluation.qConvection, Fin.sum_univ_three, SourceBridge.axisOf_number,
    CenteredRegressionEvaluation.fluxValue, description, terminal, pack, CenteredIncidence.encodePoint,
    CenteredIncidence.pointAt, CenteredIncidence.advance, retreat, periodicDigit,
    grid, noncubicLayout, componentAt, tailAt, rowCount, isNormal, nx, ny, nz, component, Std.Array.make, rationalCoefficients]

theorem divergence_work_values :
    divergenceWork grid admitted Regressions.inverseSpacing (1 / 6) (1 / 8) (Regressions.stages 0) = 0 ∧
    divergenceWork grid admitted Regressions.inverseSpacing (1 / 6) (1 / 8) (Regressions.stages 1) = 0 := by
  constructor <;> rw [divergence_work_eq] <;> norm_num [Regressions.stages, constant_convection_pair]

theorem nonlinear_residual_pair (stage : Fin 2) :
    (∑ face, Regressions.stages stage face * radauResidual grid admitted Regressions.inverseSpacing Regressions.rates
      (1 / 8) Regressions.old Regressions.stages Regressions.forces Regressions.pressures stage face) =
        if stage = 0 then 4635 else 29940 := by
  have shape : (∑ face, Regressions.stages stage face * radauResidual grid admitted Regressions.inverseSpacing Regressions.rates
      (1 / 8) Regressions.old Regressions.stages Regressions.forces Regressions.pressures stage face) =
      (∑ face, Regressions.stages stage face * RadauStokes.residual grid admitted Regressions.inverseSpacing Regressions.rates
        (1 / 8) Regressions.old Regressions.stages Regressions.forces Regressions.pressures stage face) +
      ∑ face, Regressions.stages stage face * convection grid admitted Regressions.inverseSpacing (Regressions.stages stage) face := by
    simp only [radauResidual, RadauStokes.residual, RadauWork.residual, Gather.gather_eq_scatter, ← sum_add_distrib]
    apply sum_congr rfl
    intro face _
    ring
  rw [shape, Regressions.residual_pair_values]
  have zero : (∑ face, Regressions.stages stage face * convection grid admitted Regressions.inverseSpacing (Regressions.stages stage) face) = 0 := by
    fin_cases stage
    · exact constant_convection_pair Regressions.firstValues
    · exact constant_convection_pair Regressions.lastValues
  rw [zero, add_zero]

theorem nonlinear_residual_work : radauResidualWork grid admitted Regressions.inverseSpacing Regressions.rates
    (1 / 6) (1 / 8) Regressions.old Regressions.stages Regressions.forces Regressions.pressures = 14615 / 64 := by
  rw [radau_unscaled_work _ _ _ _ _ _ (by norm_num)]
  norm_num [RadauWork.weighted, nonlinear_residual_pair]

theorem nonlinear_radau_channels :
    radauDivergenceWork grid admitted Regressions.inverseSpacing (1 / 6) (1 / 8) Regressions.stages = 0 ∧
    (RadauWork.energy (1 / 6) (Regressions.stages 1) - RadauWork.energy (1 / 6) Regressions.old +
      RadauWork.temporalLoss (1 / 6) Regressions.old Regressions.stages +
      RadauStokes.interiorLoss grid admitted Regressions.rates (1 / 6) (1 / 8) Regressions.stages +
      RadauStokes.wallLoss grid admitted Regressions.rates (1 / 6) (1 / 8) Regressions.stages true +
      RadauStokes.wallLoss grid admitted Regressions.rates (1 / 6) (1 / 8) Regressions.stages false +
      radauDivergenceWork grid admitted Regressions.inverseSpacing (1 / 6) (1 / 8) Regressions.stages -
      RadauStokes.externalWork grid (1 / 6) (1 / 8) Regressions.stages Regressions.forces -
      radauResidualWork grid admitted Regressions.inverseSpacing Regressions.rates (1 / 6) (1 / 8)
        Regressions.old Regressions.stages Regressions.forces Regressions.pressures -
      RadauStokes.pressureWork grid admitted Regressions.inverseSpacing (1 / 6) (1 / 8) Regressions.stages Regressions.pressures) = 0 := by
  have q : radauDivergenceWork grid admitted Regressions.inverseSpacing (1 / 6) (1 / 8) Regressions.stages = 0 := by
    norm_num [radauDivergenceWork, RadauWork.weighted, divergence_work_values.1, divergence_work_values.2]
  exact ⟨q, by rw [q, Regressions.energy_values.1, Regressions.energy_values.2.2, Regressions.temporal_loss_value,
    Regressions.viscous_loss_values.1, Regressions.viscous_loss_values.2.1, Regressions.viscous_loss_values.2.2,
    Regressions.external_work_value, nonlinear_residual_work, Regressions.pressure_work_value]; norm_num⟩

theorem nonlinear_backward_residual_work : residualWork grid admitted Regressions.inverseSpacing Regressions.rates
    (1 / 6) (1 / 8) Regressions.old (Regressions.field Regressions.lastValues)
      (Regressions.field Regressions.lastForce) (Regressions.rowPressure 2) = 245 / 4 := by
  have pairing : (∑ face, Regressions.field Regressions.lastValues face *
      residual grid admitted Regressions.inverseSpacing Regressions.rates (1 / 8) Regressions.old
        (Regressions.field Regressions.lastValues) (Regressions.field Regressions.lastForce) (Regressions.rowPressure 2) face) =
      (∑ face, Regressions.field Regressions.lastValues face * Stokes.residual grid admitted Regressions.inverseSpacing Regressions.rates
        (1 / 8) Regressions.old (Regressions.field Regressions.lastValues) (Regressions.field Regressions.lastForce) (Regressions.rowPressure 2) face) +
      ∑ face, Regressions.field Regressions.lastValues face *
        convection grid admitted Regressions.inverseSpacing (Regressions.field Regressions.lastValues) face := by
    simp only [CenteredStokes.residual, Stokes.original_residual, Gather.gather_eq_scatter, ← sum_add_distrib]
    apply sum_congr rfl
    intro face _
    ring
  norm_num [residualWork, pairing, Regressions.backward_residual_pair, constant_convection_pair]

theorem nonlinear_backward_channels :
    Stokes.energy grid (1 / 6) (Regressions.field Regressions.lastValues) - Stokes.energy grid (1 / 6) Regressions.old +
      Stokes.temporalLoss grid (1 / 6) Regressions.old (Regressions.field Regressions.lastValues) +
      Stokes.interiorLoss grid admitted Regressions.rates (1 / 6) (1 / 8) (Regressions.field Regressions.lastValues) +
      Stokes.wallLoss grid admitted Regressions.rates (1 / 6) (1 / 8) (Regressions.field Regressions.lastValues) true +
      Stokes.wallLoss grid admitted Regressions.rates (1 / 6) (1 / 8) (Regressions.field Regressions.lastValues) false +
      divergenceWork grid admitted Regressions.inverseSpacing (1 / 6) (1 / 8) (Regressions.field Regressions.lastValues) -
      Stokes.externalWork grid (1 / 6) (1 / 8) (Regressions.field Regressions.lastValues) (Regressions.field Regressions.lastForce) -
      residualWork grid admitted Regressions.inverseSpacing Regressions.rates (1 / 6) (1 / 8) Regressions.old
        (Regressions.field Regressions.lastValues) (Regressions.field Regressions.lastForce) (Regressions.rowPressure 2) -
      Stokes.pressureWork grid admitted Regressions.inverseSpacing (1 / 6) (1 / 8)
        (Regressions.field Regressions.lastValues) (Regressions.rowPressure 2) = 0 := by
  have q : divergenceWork grid admitted Regressions.inverseSpacing (1 / 6) (1 / 8) (Regressions.field Regressions.lastValues) = 0 := by
    rw [divergence_work_eq, constant_convection_pair, mul_zero]
  have energy_same (u : Stokes.Velocity grid) : Stokes.energy grid (1 / 6) u = RadauWork.energy (1 / 6) u := by
    simp only [Stokes.energy, Semantics.TransientStokes.energy, Semantics.TransientStokes.dot, RadauWork.energy, pow_two]
    ring
  have current_energy : Stokes.energy grid (1 / 6) (Regressions.field Regressions.lastValues) = 65 := by
    rw [energy_same]
    exact Regressions.energy_values.2.2
  have old_energy : Stokes.energy grid (1 / 6) Regressions.old = 115 / 4 := by
    rw [energy_same]
    exact Regressions.energy_values.1
  rw [current_energy, old_energy, Regressions.backward_temporal_value,
    Regressions.backward_physical_values.1, Regressions.backward_physical_values.2.1, Regressions.backward_physical_values.2.2,
    q, Regressions.backward_force_value, nonlinear_backward_residual_work, Regressions.backward_pressure_value]
  norm_num

theorem zero_convection (sourceGrid : ChannelLayout3) (sourceAdmitted : AdmittedIntegerLayout sourceGrid)
    (c : Axis3 → ℝ≥0) : convection sourceGrid sourceAdmitted c 0 = 0 := by
  have value (boundary : Boundary sourceGrid) :
      boundaryValue sourceGrid (flux sourceGrid 0) (cutFlux sourceGrid 0) boundary = 0 := by
    cases boundary <;> norm_num [boundaryValue, interiorValue, cutValue, flux, cutFlux]
  funext face
  simp only [convection, CenteredFlux.gather, value, sub_self, mul_zero, sum_const_zero, Pi.zero_apply]

theorem zero_original_radau : ∀ stage face, radauScaledResidual grid admitted Regressions.inverseSpacing Regressions.rates
    (1 / 8) 0 0 0 0 stage face = 0 := by
  intro stage face
  have jump_zero (query : Option (Faces grid)) : Gather.jump grid 0 face query = 0 := by
    cases query <;> simp [Gather.jump]
  have viscous_zero : Gather.gather grid admitted Regressions.rates 0 face = 0 := by
    simp only [Gather.gather, jump_zero, add_zero, mul_zero, sum_const_zero, Pi.zero_apply, sub_zero]
  have gradient_zero : (FaceTable.model grid admitted Regressions.inverseSpacing).gradient (0 : Stokes.Pressure grid) face = 0 := by
    simp [FaceTable.model, Semantics.CartesianProjection.Model.gradient]
  simp [radauScaledResidual, RadauWork.numerator, zero_convection, viscous_zero, gradient_zero]

theorem nonzero_divergence_and_distinct_pressures :
    (¬∀ stage, (FaceTable.model grid admitted Regressions.inverseSpacing).divergence (Regressions.stages stage) = 0) ∧
    Regressions.pressures 1 ≠ Regressions.pressures 0 ∧
    Regressions.pressures 1 ≠ (fun cell => 3 / 4 * Regressions.pressures 0 cell + 1 / 4 * Regressions.pressures 1 cell) :=
  ⟨Regressions.actual_divergence_nonzero, Regressions.endpoint_pressure_distinct⟩

end
end Navier.Channel3.CenteredWorkRegressions

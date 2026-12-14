import Navier.Grid3.RadauMomentumTransport
import Navier.Grid3.CenteredMomentumTransportRegressions

/-! Actual admitted 3×4×5 controls for the inverse-stage Radau account.
The unsolved two-stage candidate computes all work channels independently of
radau_account; separate constant/mean-force controls solve the actual equations. -/

namespace Navier.Grid3.RadauMomentumTransportRegressions

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open FaceTable MomentumTransport RadauMomentumTransport
open CenteredMomentumTransportRegressions (profile field inverseSpacing rates old force pressure)
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

noncomputable section

theorem noncubic_constructor : Layout3.new noncubicLayout.shape = ok (some noncubicLayout) :=
  noncubic_layout_constructed

theorem all_axis_source_seams (direction : Fin 3) :
    Layout3.neighbor noncubicLayout 59#usize (axisOf direction) true =
      ok (some (match direction.val with | 0 => 57#usize | 1 => 50#usize | _ => 11#usize)) :=
  CenteredMomentumTransportRegressions.all_axis_source_seams direction

theorem all_axis_face_indices (component : Fin 3) (cell : Cells noncubicLayout) :
    Layout3.face_index noncubicLayout (wordOfFin noncubicLayout.cells cell) (axisOf component) =
      ok (some (wordOfFin noncubicLayout.faces
        (FaceTable.encode noncubicLayout noncubic_layout_admitted (component, cell)))) :=
  faceValue_source noncubicLayout noncubic_layout_admitted component cell

theorem all_axis_transport (variant component : Fin 3) :
    (∑ cell, CenteredMomentumTransport.convection noncubicLayout noncubic_layout_admitted inverseSpacing
      (field variant) component cell) = 0 ∧
      ∃ face, CenteredMomentumTransport.transport noncubicLayout noncubic_layout_admitted inverseSpacing
        (field variant) face ≠ 0 :=
  ⟨CenteredMomentumTransport.momentum_cancellation _ _ _ _ _,
    CenteredMomentumTransportRegressions.transport_nonzero variant⟩

private theorem sum_four (f : Fin 4 → ℝ) : (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_three]
  change f 0 + (f 1 + f 2 + f 3) = _
  ring

private theorem sum_five (f : Fin 5 → ℝ) : (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Fin.sum_univ_succ, sum_four]
  change f 0 + (f 1 + f 2 + f 3 + f 4) = _
  ring

private theorem axis_x : axisOf (0 : Fin 3) = Axis3.X := rfl
private theorem axis_y : axisOf (1 : Fin 3) = Axis3.Y := rfl
private theorem axis_z : axisOf (2 : Fin 3) = Axis3.Z := rfl
private theorem two_ne_zero : (2 : Fin 3) ≠ 0 := by decide
private theorem two_ne_one : (2 : Fin 3) ≠ 1 := by decide
private theorem zero_ne_two : (0 : Fin 3) ≠ 2 := by decide
private theorem one_ne_two : (1 : Fin 3) ≠ 2 := by decide
private theorem stage_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> decide
private theorem component_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private theorem next_z (axis : Axis3) (x : Fin 3) (y : Fin 4) (z : Fin 5) :
    (Coordinates.next noncubicLayout axis (x, y, z)).2.2.val =
      (match axis with | .Z => (z.val + 1) % 5 | _ => z.val) := by
  cases axis
  · rfl
  · rfl
  · change (finRotate 5 z).val = (z.val + 1) % 5
    fin_cases z <;> decide

def stages : Stages noncubicLayout := ![field 0, field 1]
def forces : Stages noncubicLayout :=
  ![force, constant noncubicLayout noncubic_layout_admitted ![-1, 2, 3]]
def endpointPressure (cell : Cells noncubicLayout) : ℝ :=
  if (Coordinates.decode noncubicLayout noncubic_layout_admitted cell).2.2.val = 1 then 1 else 0
def pressures : Pressures noncubicLayout := ![pressure, endpointPressure]

theorem endpointPressure_at (coords : Coordinates.Product noncubicLayout) :
    endpointPressure (Coordinates.flatten noncubicLayout noncubic_layout_admitted coords) =
      if coords.2.2.val = 1 then 1 else 0 := by
  simp only [endpointPressure, Coordinates.decode_flatten]

/-- The tableau's weighted stage pressure is a different field from p2. -/
def endpointProjectionPotential (cell : Cells noncubicLayout) : ℝ :=
  3 / 4 * pressures 0 cell + 1 / 4 * pressures 1 cell

private def pressureWitness : Coordinates.Product noncubicLayout :=
  (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩)

theorem endpoint_pressure_distinct : pressures 1 ≠ pressures 0 ∧
    pressures 1 ≠ endpointProjectionPotential := by
  have first : pressures 0 (Coordinates.flatten noncubicLayout noncubic_layout_admitted pressureWitness) = 1 := by
    norm_num [pressures, CenteredMomentumTransportRegressions.pressure_at, pressureWitness]
  have last : pressures 1 (Coordinates.flatten noncubicLayout noncubic_layout_admitted pressureWitness) = 0 := by
    norm_num [pressures, endpointPressure_at, pressureWitness]
  constructor
  · intro same
    have atCell := congrFun same (Coordinates.flatten noncubicLayout noncubic_layout_admitted pressureWitness)
    rw [first, last] at atCell
    norm_num at atCell
  · intro same
    have atCell := congrFun same (Coordinates.flatten noncubicLayout noncubic_layout_admitted pressureWitness)
    simp only [endpointProjectionPotential, first, last] at atCell
    norm_num at atCell

theorem stage_reconstruction_control (face : Faces noncubicLayout) :
    old face + (1 / 8 : ℝ) * (5 / 12 * derivative noncubicLayout (1 / 8) old stages 0 face -
        1 / 12 * derivative noncubicLayout (1 / 8) old stages 1 face) = stages 0 face ∧
      old face + (1 / 8 : ℝ) * (3 / 4 * derivative noncubicLayout (1 / 8) old stages 0 face +
        1 / 4 * derivative noncubicLayout (1 / 8) old stages 1 face) = stages 1 face :=
  stage_reconstruction noncubicLayout (1 / 8) (by norm_num) old stages face

theorem energy_values : energy noncubicLayout (1 / 6) (stages 0) = 10 ∧
    energy noncubicLayout (1 / 6) (stages 1) = 9 ∧ energy noncubicLayout (1 / 6) old = 105 / 4 := by
  refine ⟨CenteredMomentumTransportRegressions.energy_values.1, ?_,
    CenteredMomentumTransportRegressions.energy_values.2.1⟩
  simp only [energy, Stencils.face_sum noncubicLayout noncubic_layout_admitted]
  simp_rw [Coordinates.cell_sum noncubicLayout noncubic_layout_admitted]
  simp only [stages, field, decode_encode, Coordinates.decode_flatten, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (1 / 6 / 2 : ℝ) * (∑ component : Fin 3, ∑ x : Fin 3, ∑ y : Fin 4, ∑ z : Fin 5,
    profile 1 component (x, y, z) ^ 2) = 9
  simp only [Fin.sum_univ_three, sum_four, sum_five]
  norm_num [profile, two_ne_zero, two_ne_one, zero_ne_two, one_ne_two, Fin.sum_univ_three, sum_four, sum_five]

theorem temporal_loss_value : temporalLoss noncubicLayout (1 / 6) old stages = 26 := by
  simp only [temporalLoss, Stencils.face_sum noncubicLayout noncubic_layout_admitted]
  simp_rw [Coordinates.cell_sum noncubicLayout noncubic_layout_admitted]
  simp only [stages, field, CenteredMomentumTransportRegressions.old, constant,
    decode_encode, Coordinates.decode_flatten, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (1 / 6 / 8 : ℝ) * (∑ component : Fin 3, ∑ x : Fin 3, ∑ y : Fin 4, ∑ z : Fin 5,
    (3 * profile 0 component (x, y, z) - profile 1 component (x, y, z) -
      2 * ![1, -2, 1 / 2] component) ^ 2) = 26
  simp only [Fin.sum_univ_three, sum_four, sum_five]
  norm_num [profile, two_ne_zero, two_ne_one, zero_ne_two, one_ne_two, Fin.sum_univ_three, sum_four, sum_five,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem numerator_pairings (stage : Fin 2) :
    (∑ face, stages stage face * numerator noncubicLayout old stages stage face) = ![198, -174] stage := by
  rcases stage_cases stage with rfl | rfl
  all_goals
    simp only [numerator, stages, Fin.isValue, reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Stencils.face_sum noncubicLayout noncubic_layout_admitted]
    simp_rw [Coordinates.cell_sum noncubicLayout noncubic_layout_admitted]
    simp only [field, CenteredMomentumTransportRegressions.old, constant, decode_encode, Coordinates.decode_flatten]
    change (∑ component : Fin 3, ∑ x : Fin 3, ∑ y : Fin 4, ∑ z : Fin 5, _) = _
    simp only [Fin.sum_univ_three, sum_four, sum_five]
    norm_num [profile, two_ne_zero, two_ne_one, zero_ne_two, one_ne_two, Fin.sum_univ_three, sum_four, sum_five,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem dissipation_values (stage : Fin 2) :
    (Viscosity.model noncubicLayout noncubic_layout_admitted rates).dissipation (stages stage) = ![20, 12] stage := by
  rcases stage_cases stage with rfl | rfl
  · exact CenteredMomentumTransportRegressions.dissipation_value
  · rw [Viscosity.dissipation_components]
    simp_rw [Stencils.face_sum noncubicLayout noncubic_layout_admitted]
    simp only [FaceTable.axis, FaceTable.head, FaceTable.tail, decode_encode]
    simp_rw [Coordinates.cell_sum noncubicLayout noncubic_layout_admitted]
    simp only [stages, field, decode_encode, Coordinates.neighbor_flatten,
      Coordinates.decode_flatten, Matrix.cons_val_zero, Matrix.cons_val_one]
    change (∑ component : Fin 3, ∑ direction : Fin 3, ∑ x : Fin 3, ∑ y : Fin 4, ∑ z : Fin 5,
      (rates (axisOf direction) : ℝ) *
        (profile 1 component (Coordinates.next noncubicLayout (axisOf direction) (x, y, z)) -
          profile 1 component (x, y, z)) ^ 2) = 12
    simp only [Fin.sum_univ_three, sum_four, sum_five]
    norm_num [profile, rates, axis_x, axis_y, axis_z, next_z, two_ne_zero, two_ne_one, zero_ne_two, one_ne_two,
      Fin.sum_univ_three, sum_four, sum_five]

theorem force_pairings (stage : Fin 2) :
    (∑ face, stages stage face * forces stage face) = ![165, 180] stage := by
  rcases stage_cases stage with rfl | rfl
  · exact CenteredMomentumTransportRegressions.force_pairing
  · rw [Stencils.face_sum noncubicLayout noncubic_layout_admitted]
    simp_rw [Coordinates.cell_sum noncubicLayout noncubic_layout_admitted]
    simp only [stages, forces, field, constant, decode_encode, Coordinates.decode_flatten,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change (∑ component : Fin 3, ∑ x : Fin 3, ∑ y : Fin 4, ∑ z : Fin 5,
      profile 1 component (x, y, z) * ![-1, 2, 3] component) = 180
    simp only [Fin.sum_univ_three, sum_four, sum_five]
    norm_num [profile, two_ne_zero, two_ne_one, zero_ne_two, one_ne_two, Fin.sum_univ_three, sum_four, sum_five,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem gradient_pairings (stage : Fin 2) :
    (∑ face, stages stage face * (FaceTable.model noncubicLayout noncubic_layout_admitted inverseSpacing).gradient
      (pressures stage) face) = ![-30, -36] stage := by
  rcases stage_cases stage with rfl | rfl
  · simpa only [stages, pressures, Matrix.cons_val_zero, mul_comm] using CenteredMomentumTransportRegressions.gradient_pairing
  · rw [Stencils.face_sum noncubicLayout noncubic_layout_admitted]
    simp only [Stencils.gradient_encode]
    simp_rw [Coordinates.cell_sum noncubicLayout noncubic_layout_admitted]
    simp only [stages, pressures, Matrix.cons_val_zero, Matrix.cons_val_one, Coordinates.neighbor_flatten, endpointPressure_at,
      field, decode_encode, Coordinates.decode_flatten]
    change (∑ component : Fin 3, ∑ x : Fin 3, ∑ y : Fin 4, ∑ z : Fin 5,
      profile 1 component (x, y, z) * ((inverseSpacing (axisOf component) : ℝ) *
        ((if (Coordinates.next noncubicLayout (axisOf component) (x, y, z)).2.2.val = 1 then 1 else 0) -
          (if z.val = 1 then 1 else 0)))) = -36
    simp only [Fin.sum_univ_three, sum_four, sum_five]
    norm_num [profile, inverseSpacing, axis_x, axis_y, axis_z, next_z, two_ne_zero, two_ne_one, zero_ne_two, one_ne_two,
      Fin.sum_univ_three, sum_four, sum_five]

theorem convection_pairings (stage : Fin 2) :
    (∑ face, stages stage face * CenteredMomentumTransport.transport noncubicLayout noncubic_layout_admitted
      inverseSpacing (stages stage) face) = ![-45, -54] stage := by
  rcases stage_cases stage with rfl | rfl
  · exact CenteredMomentumTransportRegressions.total_work 0
  · exact CenteredMomentumTransportRegressions.total_work 1

/-- Direct residual expansion, independent of time_pairing and radau_account. -/
theorem scaled_residual_pairings (stage : Fin 2) :
    (∑ face, stages stage face * scaledResidual noncubicLayout noncubic_layout_admitted inverseSpacing rates
      (1 / 8) old stages forces pressures stage face) = ![143, -477 / 2] stage := by
  have viscous := Viscosity.work noncubicLayout noncubic_layout_admitted rates (stages stage)
  rw [dissipation_values] at viscous
  have expanded : (∑ face, stages stage face * scaledResidual noncubicLayout noncubic_layout_admitted
      inverseSpacing rates (1 / 8) old stages forces pressures stage face) =
      (∑ face, stages stage face * numerator noncubicLayout old stages stage face) + (1 / 4 : ℝ) *
        ((∑ face, stages stage face * CenteredMomentumTransport.transport noncubicLayout noncubic_layout_admitted
          inverseSpacing (stages stage) face) -
          (∑ face, stages stage face * (Viscosity.model noncubicLayout noncubic_layout_admitted rates).rhs
            (stages stage) face) +
          (∑ face, stages stage face * (FaceTable.model noncubicLayout noncubic_layout_admitted inverseSpacing).gradient
            (pressures stage) face) - (∑ face, stages stage face * forces stage face)) := by
    simp only [mul_sub, mul_add, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro face _
    simp only [scaledResidual]
    ring
  rw [expanded, numerator_pairings, convection_pairings, viscous, gradient_pairings, force_pairings]
  rcases stage_cases stage with rfl | rfl <;> norm_num

theorem independent_channel_values :
    viscousLoss noncubicLayout noncubic_layout_admitted rates (1 / 6) (1 / 8) stages = 3 / 8 ∧
    divergenceWork noncubicLayout noncubic_layout_admitted inverseSpacing (1 / 6) (1 / 8) stages = -63 / 64 ∧
    externalWork noncubicLayout (1 / 6) (1 / 8) stages forces = 225 / 64 ∧
    residualWork noncubicLayout noncubic_layout_admitted inverseSpacing rates (1 / 6) (1 / 8)
      old stages forces pressures = 127 / 32 ∧
    pressureWork noncubicLayout noncubic_layout_admitted inverseSpacing (1 / 6) (1 / 8) stages pressures = 21 / 32 := by
  have conv (stage : Fin 2) := CenteredMomentumTransport.energy_work noncubicLayout noncubic_layout_admitted
    inverseSpacing (stages stage)
  have pressurePair (stage : Fin 2) := (FaceTable.model noncubicLayout noncubic_layout_admitted inverseSpacing).pairing
    (pressures stage) (stages stage)
  have dual (stage : Fin 2) : (∑ component : Fin 3, MomentumTransport.divergenceWork noncubicLayout
      noncubic_layout_admitted inverseSpacing (stages stage) component) = 2 * ![-45, -54] stage := by
    rw [← conv, convection_pairings]
  have press (stage : Fin 2) : (∑ cell, pressures stage cell *
      divergence noncubicLayout noncubic_layout_admitted inverseSpacing (stages stage) cell) = -(![-30, -36] stage) := by
    have grad := gradient_pairings stage
    simpa only [MomentumTransport.divergence, mul_comm, grad] using pressurePair stage
  norm_num [viscousLoss, RadauMomentumTransport.divergenceWork, externalWork, residualWork, pressureWork, weighted,
    CenteredMomentumTransport.viscousLoss, CenteredMomentumTransport.divergenceWork,
    CenteredMomentumTransport.externalWork, CenteredMomentumTransport.pressureWork,
    dissipation_values, dual, force_pairings, scaled_residual_pairings, press]

/-- Numeric closure uses independently computed channels, not radau_account. -/
theorem complete_residual_account :
    energy noncubicLayout (1 / 6) (stages 1) - energy noncubicLayout (1 / 6) old +
        temporalLoss noncubicLayout (1 / 6) old stages +
        viscousLoss noncubicLayout noncubic_layout_admitted rates (1 / 6) (1 / 8) stages +
        divergenceWork noncubicLayout noncubic_layout_admitted inverseSpacing (1 / 6) (1 / 8) stages -
        externalWork noncubicLayout (1 / 6) (1 / 8) stages forces -
        residualWork noncubicLayout noncubic_layout_admitted inverseSpacing rates (1 / 6) (1 / 8)
          old stages forces pressures -
        pressureWork noncubicLayout noncubic_layout_admitted inverseSpacing (1 / 6) (1 / 8) stages pressures = 0 := by
  rw [energy_values.2.1, energy_values.2.2, temporal_loss_value,
    independent_channel_values.1, independent_channel_values.2.1, independent_channel_values.2.2.1,
    independent_channel_values.2.2.2.1, independent_channel_values.2.2.2.2]
  norm_num

theorem residual_and_divergence_are_necessary :
    residualWork noncubicLayout noncubic_layout_admitted inverseSpacing rates (1 / 6) (1 / 8)
      old stages forces pressures ≠ 0 ∧
    divergenceWork noncubicLayout noncubic_layout_admitted inverseSpacing (1 / 6) (1 / 8) stages ≠ 0 ∧
    ∀ stage, scaledResidual noncubicLayout noncubic_layout_admitted inverseSpacing rates
      (1 / 8) old stages forces pressures stage ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [independent_channel_values.2.2.2.1]
    norm_num
  · rw [independent_channel_values.2.1]
    norm_num
  · intro stage zero
    have pairing := scaled_residual_pairings stage
    simp only [zero, Pi.zero_apply, mul_zero, sum_const_zero] at pairing
    rcases stage_cases stage with rfl | rfl <;> norm_num at pairing

def constantStages (values : Fin 3 → ℝ) : Stages noncubicLayout :=
  fun _ => constant noncubicLayout noncubic_layout_admitted values

theorem constant_zero_control (values : Fin 3 → ℝ) (stage : Fin 2) :
    scaledResidual noncubicLayout noncubic_layout_admitted inverseSpacing rates (1 / 8)
      (constant noncubicLayout noncubic_layout_admitted values) (constantStages values) 0 0 stage = 0 ∧
    temporalLoss noncubicLayout (1 / 6) (constant noncubicLayout noncubic_layout_admitted values)
      (constantStages values) = 0 := by
  constructor
  · funext face
    simp only [scaledResidual, numerator, constantStages, CenteredMomentumTransport.transport,
      CenteredMomentumTransport.constant_convection, CenteredMomentumTransportRegressions.constant_viscous_zero,
      Pi.zero_apply, Semantics.CartesianProjection.Model.gradient, sub_self, mul_zero, add_zero]
    split_ifs <;> ring
  · unfold temporalLoss constantStages
    have zero (face : Faces noncubicLayout) :
        3 * constant noncubicLayout noncubic_layout_admitted values face -
          constant noncubicLayout noncubic_layout_admitted values face -
          2 * constant noncubicLayout noncubic_layout_admitted values face = 0 := by ring
    simp only [zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, mul_zero]

def meanStages : Stages noncubicLayout :=
  ![constant noncubicLayout noncubic_layout_admitted ![107 / 96, -63 / 32, 5 / 12],
    constant noncubicLayout noncubic_layout_admitted ![37 / 32, -59 / 32, 1 / 2]]

/-- Distinct original stage forces produce distinct constant stages and solve
both full equations. Neither force is an internal effective right-hand side. -/
theorem mean_forcing_residual_zero (stage : Fin 2) :
    scaledResidual noncubicLayout noncubic_layout_admitted inverseSpacing rates (1 / 8)
      old meanStages forces 0 stage = 0 := by
  funext face
  rcases stage_cases stage with rfl | rfl
  all_goals
    simp only [scaledResidual, numerator, meanStages, forces, CenteredMomentumTransportRegressions.old,
      CenteredMomentumTransportRegressions.force, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      reduceIte, one_ne_zero, CenteredMomentumTransport.transport, CenteredMomentumTransport.constant_convection,
      CenteredMomentumTransportRegressions.constant_viscous_zero, Semantics.CartesianProjection.Model.gradient,
      Pi.zero_apply, sub_self, mul_zero, add_zero, constant]
    generalize (FaceTable.decode noncubicLayout noncubic_layout_admitted face).1 = component
    rcases component_cases component with rfl | rfl | rfl <;> norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

end
end Navier.Grid3.RadauMomentumTransportRegressions

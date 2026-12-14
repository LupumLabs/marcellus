import Navier.Channel3.RadauStokes
import Navier.Channel3.SourceRegressions

/-! Independent finite work channels on the actual anisotropic 3×4×5 source
carrier. The nonzero normal field has nonzero divergence and pressure work;
the deliberately unsolved stages retain the full residual. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

namespace Navier.Channel3.Regressions

open FaceTable Semantics
noncomputable section

abbrev grid := noncubicLayout
abbrev admitted := noncubic_layout_admitted

def inverseSpacing : Axis3 → ℝ≥0 | .X => 1 | .Y => 2 | .Z => 3
def rates : Axis3 → ℝ≥0 | .X => 1 / 2 | .Y => 3 / 2 | .Z => 5 / 2

def field (values : Axis3 → ℝ) : Faces grid → ℝ := Viscosity.constant grid admitted values

def oldValues : Axis3 → ℝ | .X => 1 | .Y => -1 | .Z => 2
def firstValues : Axis3 → ℝ | .X => 2 | .Y => 1 | .Z => -1
def lastValues : Axis3 → ℝ | .X => 1 | .Y => -2 | .Z => 3
def firstForce : Axis3 → ℝ | .X => 3 | .Y => -2 | .Z => 1
def lastForce : Axis3 → ℝ | .X => -1 | .Y => 4 | .Z => 2

def old := field oldValues
def stages : RadauStokes.Stages grid := ![field firstValues, field lastValues]
def forces : RadauStokes.Stages grid := ![field firstForce, field lastForce]
def rowPressure (slope : ℝ) : Cells grid → ℝ := fun cell => slope * ((cell.val / nx grid % ny grid : Nat) : ℝ)
def pressures : RadauStokes.Pressures grid := ![rowPressure 1, rowPressure 2]

private theorem field_number (values : Axis3 → ℝ) (face : Faces grid) :
    field values face = values (componentAt grid face.val) := by
  rw [field, Viscosity.constant, (block_description grid admitted face).1]

private def wallNumber (lower : Bool) (slot : Nat) : ℝ :=
  if (if lower then tailAt grid slot / nx grid % ny grid = 0
      else tailAt grid slot / nx grid % ny grid + 1 = rowCount grid (componentAt grid slot)) then
    if isNormal (componentAt grid slot) then 3 / 2 else 3
  else 0

private theorem wall_rate_number (face : Faces grid) (lower : Bool) :
    (Viscosity.wallRate grid admitted rates face lower : ℝ) = wallNumber lower face.val := by
  simp only [Viscosity.wallRate, Viscosity.wallOption_description, NNReal.coe_mul]
  unfold wallNumber
  split_ifs <;> norm_num [Viscosity.wallMultiplier, rates]

/-- Evaluated finite component counts, without the step work theorem. -/
theorem field_dot (first second : Axis3 → ℝ) :
    (∑ face : Faces grid, field first face * field second face) =
      60 * first .X * second .X + 45 * first .Y * second .Y + 60 * first .Z * second .Z := by
  simp only [field_number]
  rw [Fin.sum_univ_eq_sum_range (fun slot => first (componentAt grid slot) * second (componentAt grid slot))]
  norm_num [grid, noncubicLayout, componentAt, sum_range_succ]
  ring

/-- Each wall is evaluated separately, with the exact One/Two source multiplicity. -/
theorem wall_dissipation (values : Axis3 → ℝ) (lower : Bool) :
    Viscosity.wallDissipation grid admitted rates (field values) lower =
      3 / 2 * (30 * values .X ^ 2 + 15 * values .Y ^ 2 + 30 * values .Z ^ 2) := by
  simp only [Viscosity.wallDissipation, wall_rate_number, field_number]
  rw [Fin.sum_univ_eq_sum_range (fun slot => wallNumber lower slot * values (componentAt grid slot) ^ 2)]
  cases lower <;> norm_num [wallNumber, grid, noncubicLayout, componentAt, tailAt, rowCount,
    isNormal, nx, ny, nz, component, Std.Array.make, sum_range_succ]
  all_goals ring

private theorem pressure_gradient (slope : ℝ) (face : Faces grid) :
    (FaceTable.model grid admitted inverseSpacing).gradient (rowPressure slope) face =
      match axis grid admitted face with | .Y => 2 * slope | _ => 0 := by
  have row := head_row grid admitted face
  change (inverseSpacing (axis grid admitted face) : ℝ) *
      (slope * (((head grid admitted face).val / nx grid % ny grid : Nat) : ℝ) -
        slope * (((tail grid admitted face).val / nx grid % ny grid : Nat) : ℝ)) = _
  rw [row, Nat.cast_add]
  cases same : axis grid admitted face <;> norm_num [same, inverseSpacing]
  ring

private theorem gradient_pair (values : Axis3 → ℝ) (slope : ℝ) :
    (∑ face, field values face * (FaceTable.model grid admitted inverseSpacing).gradient (rowPressure slope) face) =
      90 * values .Y * slope := by
  simp only [pressure_gradient, field_number, (block_description grid admitted _).1]
  rw [Fin.sum_univ_eq_sum_range (fun slot => values (componentAt grid slot) * (match componentAt grid slot with | .Y => 2 * slope | _ => 0))]
  norm_num [grid, noncubicLayout, componentAt, sum_range_succ]
  ring

private theorem rhs_pair (values : Axis3 → ℝ) :
    (∑ face, field values face * (Viscosity.model grid admitted rates).rhs (field values) face) =
      -3 * (30 * values .X ^ 2 + 15 * values .Y ^ 2 + 30 * values .Z ^ 2) := by
  have expanded : (∑ face, field values face * (Viscosity.model grid admitted rates).rhs (field values) face) =
      -(Viscosity.wallDissipation grid admitted rates (field values) true +
        Viscosity.wallDissipation grid admitted rates (field values) false) := by
    simp only [field, Viscosity.component_constant_rhs, Viscosity.wallDissipation,
      ← sum_add_distrib, ← sum_neg_distrib]
    apply sum_congr rfl
    intro face _
    ring
  rw [expanded, wall_dissipation, wall_dissipation]
  ring

theorem energy_values : RadauWork.energy (1 / 6) old = 115 / 4 ∧
    RadauWork.energy (1 / 6) (stages 0) = 115 / 4 ∧ RadauWork.energy (1 / 6) (stages 1) = 65 := by
  have squared (values : Axis3 → ℝ) : (∑ face, field values face ^ 2) =
      60 * values .X ^ 2 + 45 * values .Y ^ 2 + 60 * values .Z ^ 2 := by
    simpa only [pow_two, mul_assoc] using field_dot values values
  norm_num [RadauWork.energy, old, stages, squared, oldValues, firstValues, lastValues]

theorem temporal_loss_value : RadauWork.temporalLoss (1 / 6) old stages = 2915 / 16 := by
  have shape : (fun face => 3 * stages 0 face - stages 1 face - 2 * old face) =
      field (fun axis => 3 * firstValues axis - lastValues axis - 2 * oldValues axis) := by
    funext face
    rfl
  change (1 / 6 / 8 : ℝ) * (∑ face, ((fun face => 3 * stages 0 face - stages 1 face - 2 * old face) face) ^ 2) = _
  rw [shape]
  norm_num [pow_two, field_dot, firstValues, lastValues, oldValues]

theorem viscous_loss_values : RadauStokes.interiorLoss grid admitted rates (1 / 6) (1 / 8) stages = 0 ∧
    RadauStokes.wallLoss grid admitted rates (1 / 6) (1 / 8) stages true = 855 / 128 ∧
    RadauStokes.wallLoss grid admitted rates (1 / 6) (1 / 8) stages false = 855 / 128 := by
  constructor
  · norm_num [RadauStokes.interiorLoss, RadauWork.interiorLoss, RadauWork.weighted,
      stages, field, Viscosity.component_constant_interior_zero]
  · constructor <;> norm_num [RadauStokes.wallLoss, RadauWork.weighted,
      stages, wall_dissipation, firstValues, lastValues]

theorem external_work_value : RadauStokes.externalWork grid (1 / 6) (1 / 8) stages forces = 95 / 32 := by
  norm_num [RadauStokes.externalWork, RadauWork.externalWork, RadauWork.weighted, stages, forces,
    field_dot, firstValues, lastValues, firstForce, lastForce]

theorem pressure_work_value : RadauStokes.pressureWork grid admitted inverseSpacing (1 / 6) (1 / 8) stages pressures = 15 / 32 := by
  have pairing (values : Axis3 → ℝ) (slope : ℝ) :
      (∑ cell, rowPressure slope cell * (FaceTable.model grid admitted inverseSpacing).divergence (field values) cell) =
        -90 * values .Y * slope := by
    rw [(FaceTable.model grid admitted inverseSpacing).pairing]
    have commute : (∑ face, (FaceTable.model grid admitted inverseSpacing).gradient (rowPressure slope) face * field values face) =
        (∑ face, field values face * (FaceTable.model grid admitted inverseSpacing).gradient (rowPressure slope) face) := by
      apply sum_congr rfl
      intro face _
      ring
    rw [commute, gradient_pair]
    ring
  norm_num [RadauStokes.pressureWork, RadauWork.pressureWork, RadauWork.weighted,
    stages, pressures, pairing, firstValues, lastValues]

private theorem stage_cases (stage : Fin 2) : stage = 0 ∨ stage = 1 := by
  fin_cases stage <;> decide

private theorem derivative_pair (stage : Fin 2) :
    (∑ face, stages stage face * RadauWork.derivative (1 / 8) old stages stage face) =
      if stage = 0 then 4260 else 29160 := by
  have first : RadauWork.derivative (1 / 8) old stages 0 =
      field (fun axis => 4 * (3 * firstValues axis + lastValues axis - 4 * oldValues axis)) := by
    funext face
    simp only [RadauWork.derivative, RadauWork.numerator, stages, old, field, Viscosity.constant,
      Fin.isValue, reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have last : RadauWork.derivative (1 / 8) old stages 1 =
      field (fun axis => 4 * (-9 * firstValues axis + 5 * lastValues axis + 4 * oldValues axis)) := by
    funext face
    simp only [RadauWork.derivative, RadauWork.numerator, stages, old, field, Viscosity.constant,
      Fin.isValue, reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rcases stage_cases stage with rfl | rfl
  · rw [first]
    norm_num [stages, field_dot, firstValues, lastValues, oldValues]
  · rw [last]
    norm_num [stages, field_dot, firstValues, lastValues, oldValues]

/-- Direct expansion of the two complete original-source residual pairings;
no Radau account theorem is used to obtain these numbers. -/
theorem residual_pair_values (stage : Fin 2) :
    (∑ face, stages stage face * RadauStokes.residual grid admitted inverseSpacing rates (1 / 8) old stages forces pressures stage face) =
      if stage = 0 then 4635 else 29940 := by
  have expanded : (∑ face, stages stage face * RadauStokes.residual grid admitted inverseSpacing rates (1 / 8) old stages forces pressures stage face) =
      (∑ face, stages stage face * RadauWork.derivative (1 / 8) old stages stage face) -
      (∑ face, stages stage face * (Viscosity.model grid admitted rates).rhs (stages stage) face) +
      (∑ face, stages stage face * (FaceTable.model grid admitted inverseSpacing).gradient (pressures stage) face) -
      (∑ face, stages stage face * forces stage face) := by
    simp only [RadauStokes.residual, RadauWork.residual, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro face _
    ring
  rw [expanded, derivative_pair]
  fin_cases stage <;> norm_num [stages, forces, pressures, rhs_pair, gradient_pair, field_dot,
    firstValues, lastValues, firstForce, lastForce]

theorem residual_work_value : RadauStokes.residualWork grid admitted inverseSpacing rates (1 / 6) (1 / 8) old stages forces pressures = 14615 / 64 := by
  rw [RadauStokes.residual_work_eq _ _ _ _ _ _ (by norm_num)]
  norm_num [RadauWork.weighted, residual_pair_values]

/-- Numeric closure of independently computed channels, including a nonzero
residual and signed divergence work. -/
theorem finite_account_zero :
    (65 - 115 / 4 + 2915 / 16 + 0 + 855 / 128 + 855 / 128 - 95 / 32 - 14615 / 64 - 15 / 32 : ℝ) = 0 := by norm_num

theorem pressure_term_necessary : RadauStokes.pressureWork grid admitted inverseSpacing (1 / 6) (1 / 8) stages pressures ≠ 0 := by
  rw [pressure_work_value]
  norm_num

theorem actual_divergence_nonzero : ¬∀ stage, (FaceTable.model grid admitted inverseSpacing).divergence (stages stage) = 0 := by
  intro closed
  have value := pressure_work_value
  simp only [RadauStokes.pressureWork, RadauWork.pressureWork, closed, Pi.zero_apply,
    mul_zero, sum_const_zero, RadauWork.weighted, add_zero, mul_zero] at value
  norm_num at value

private def pressureWitness : Cells grid := ⟨3, by decide⟩

theorem endpoint_pressure_distinct : pressures 1 ≠ pressures 0 ∧
    pressures 1 ≠ (fun cell => 3 / 4 * pressures 0 cell + 1 / 4 * pressures 1 cell) := by
  have first : pressures 0 pressureWitness = 1 := by norm_num [pressures, rowPressure, pressureWitness, grid, noncubicLayout, nx, ny, component, Std.Array.make]
  have last : pressures 1 pressureWitness = 2 := by norm_num [pressures, rowPressure, pressureWitness, grid, noncubicLayout, nx, ny, component, Std.Array.make]
  constructor
  · intro same
    have atCell := congrFun same pressureWitness
    rw [first, last] at atCell
    norm_num at atCell
  · intro same
    have atCell := congrFun same pressureWitness
    simp only [first, last] at atCell
    norm_num at atCell

theorem backward_temporal_value : Stokes.temporalLoss grid (1 / 6) old (field lastValues) = 35 / 4 := by
  have shape : field lastValues - old = field (fun axis => lastValues axis - oldValues axis) := by
    funext face
    rfl
  simp only [Stokes.temporalLoss, Stokes.energy, TransientStokes.energy, TransientStokes.dot, shape]
  norm_num [field_dot, lastValues, oldValues]

theorem backward_physical_values : Stokes.interiorLoss grid admitted rates (1 / 6) (1 / 8) (field lastValues) = 0 ∧
    Stokes.wallLoss grid admitted rates (1 / 6) (1 / 8) (field lastValues) true = 45 / 4 ∧
    Stokes.wallLoss grid admitted rates (1 / 6) (1 / 8) (field lastValues) false = 45 / 4 := by
  constructor
  · norm_num [Stokes.interiorLoss, field, Viscosity.component_constant_interior_zero]
  · constructor <;> norm_num [Stokes.wallLoss, wall_dissipation, lastValues]

theorem backward_force_value : Stokes.externalWork grid (1 / 6) (1 / 8) (field lastValues) (field lastForce) = -5 / 4 := by
  norm_num [Stokes.externalWork, TransientStokes.dot, field_dot, lastValues, lastForce]

theorem backward_pressure_value : Stokes.pressureWork grid admitted inverseSpacing (1 / 6) (1 / 8) (field lastValues) (rowPressure 2) = 15 / 2 := by
  unfold Stokes.pressureWork TransientStokes.dot
  rw [(FaceTable.model grid admitted inverseSpacing).pairing]
  have commute : (∑ face, (FaceTable.model grid admitted inverseSpacing).gradient (rowPressure 2) face * field lastValues face) =
      (∑ face, field lastValues face * (FaceTable.model grid admitted inverseSpacing).gradient (rowPressure 2) face) := by
    apply sum_congr rfl
    intro face _
    ring
  rw [commute, gradient_pair]
  norm_num [lastValues]

theorem backward_residual_pair : (∑ face, field lastValues face *
    Stokes.residual grid admitted inverseSpacing rates (1 / 8) old (field lastValues) (field lastForce) (rowPressure 2) face) = 2940 := by
  have time : (fun face => (field lastValues face - old face) / (1 / 8 : ℝ)) =
      field (fun axis => 8 * (lastValues axis - oldValues axis)) := by
    funext face
    simp only [field, Viscosity.constant, old]
    ring
  have expanded : (∑ face, field lastValues face *
      Stokes.residual grid admitted inverseSpacing rates (1 / 8) old (field lastValues) (field lastForce) (rowPressure 2) face) =
      (∑ face, field lastValues face * ((field lastValues face - old face) / (1 / 8 : ℝ))) -
      (∑ face, field lastValues face * (Viscosity.model grid admitted rates).rhs (field lastValues) face) +
      (∑ face, field lastValues face * (FaceTable.model grid admitted inverseSpacing).gradient (rowPressure 2) face) -
      (∑ face, field lastValues face * field lastForce face) := by
    simp only [Stokes.original_residual, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro face _
    ring
  rw [expanded]
  change (∑ face, field lastValues face * (fun face => (field lastValues face - old face) / (1 / 8 : ℝ)) face) - _ + _ - _ = _
  rw [time, field_dot, rhs_pair, gradient_pair, field_dot]
  norm_num [lastValues, oldValues, lastForce]

theorem backward_residual_work_value : Stokes.residualWork grid admitted inverseSpacing rates (1 / 6) (1 / 8)
    old (field lastValues) (field lastForce) (rowPressure 2) = 245 / 4 := by
  norm_num [Stokes.residualWork, TransientStokes.dot, backward_residual_pair]

theorem backward_finite_account_zero :
    (65 - 115 / 4 + 35 / 4 + 0 + 45 / 4 + 45 / 4 - (-5 / 4) - 245 / 4 - 15 / 2 : ℝ) = 0 := by norm_num

end
end Navier.Channel3.Regressions

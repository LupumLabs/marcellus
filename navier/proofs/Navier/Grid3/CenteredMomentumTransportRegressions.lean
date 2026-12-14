import Navier.Grid3.CenteredMomentumTransport
import Navier.Grid3.Coordinates

/-! Source-backed 3×4×5 centered endpoint controls. Cyclic compressive
profiles exercise every axis and retain nonzero divergence work. The complete
candidate account computes its residual work independently of that account. -/

namespace Navier.Grid3.CenteredMomentumTransportRegressions

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open FaceTable MomentumTransport CenteredMomentumTransport
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

noncomputable section

theorem noncubic_constructor : Layout3.new noncubicLayout.shape = ok (some noncubicLayout) :=
  noncubic_layout_constructed

theorem all_axis_source_seams (direction : Fin 3) :
    Layout3.neighbor noncubicLayout 59#usize (axisOf direction) true =
      ok (some (match direction.val with | 0 => 57#usize | 1 => 50#usize | _ => 11#usize)) := by
  fin_cases direction
  · exact noncubic_x_seam.2.2.2.2
  · exact noncubic_y_seam.2.2.2.2
  · exact noncubic_seam.2.2.2.2.2

theorem all_axis_face_indices (component : Fin 3) (cell : Cells noncubicLayout) :
    Layout3.face_index noncubicLayout (wordOfFin noncubicLayout.cells cell) (axisOf component) =
      ok (some (wordOfFin noncubicLayout.faces
        (FaceTable.encode noncubicLayout noncubic_layout_admitted (component, cell)))) :=
  faceValue_source noncubicLayout noncubic_layout_admitted component cell

theorem all_axis_translations (first second : Fin 3) (positive otherPositive : Bool)
    (cell : Cells noncubicLayout) :
    shift noncubicLayout noncubic_layout_admitted first positive
        (shift noncubicLayout noncubic_layout_admitted second otherPositive cell) =
      shift noncubicLayout noncubic_layout_admitted second otherPositive
        (shift noncubicLayout noncubic_layout_admitted first positive cell) :=
  shift_commute noncubicLayout noncubic_layout_admitted first positive second otherPositive cell

def inverseSpacing : Axis3 → ℝ≥0 | .X => 1 | .Y => 2 | .Z => 3
def rates : Axis3 → ℝ≥0 | .X => 1 / 2 | .Y => 1 / 3 | .Z => 1 / 4

theorem signed_centered_fluxes : centered 2 3 5 = 8 ∧ centered (-2) 3 5 = -8 ∧ centered 0 3 5 = 0 := by
  norm_num [centered]

theorem constant_preserved (component : Fin 3) :
    CenteredMomentumTransport.convection noncubicLayout noncubic_layout_admitted inverseSpacing
        (constant noncubicLayout noncubic_layout_admitted ![2, -3, 1 / 2]) component = 0 ∧
      divergence noncubicLayout noncubic_layout_admitted inverseSpacing
        (constant noncubicLayout noncubic_layout_admitted ![2, -3, 1 / 2]) = 0 :=
  ⟨CenteredMomentumTransport.constant_convection _ _ _ _ _, constant_divergence _ _ _ _⟩

def profile (variant component : Fin 3) (coords : Coordinates.Product noncubicLayout) : ℝ :=
  if variant = 0 then
    (if component = 0 then (if coords.2.1.val = 2 then 2 else 1)
     else if component = 1 then (if coords.2.1.val = 1 then 1 else 0) else 0)
  else if variant = 1 then
    (if component = 1 then (if coords.2.2.val = 2 then 2 else 1)
     else if component = 2 then (if coords.2.2.val = 1 then 1 else 0) else 0)
  else
    (if component = 2 then (if coords.1.val = 2 then 2 else 1)
     else if component = 0 then (if coords.1.val = 1 then 1 else 0) else 0)

def field (variant : Fin 3) : Faces noncubicLayout → ℝ :=
  fun face => profile variant (FaceTable.decode noncubicLayout noncubic_layout_admitted face).1
    (Coordinates.decode noncubicLayout noncubic_layout_admitted
      (FaceTable.decode noncubicLayout noncubic_layout_admitted face).2)

theorem field_at (variant component : Fin 3) (coords : Coordinates.Product noncubicLayout) :
    faceValue noncubicLayout noncubic_layout_admitted (field variant) component
      (Coordinates.flatten noncubicLayout noncubic_layout_admitted coords) = profile variant component coords := by
  simp only [faceValue, field, decode_encode, Coordinates.decode_flatten]

theorem field_forward (variant component direction : Fin 3) (coords : Coordinates.Product noncubicLayout) :
    faceValue noncubicLayout noncubic_layout_admitted (field variant) component
        (shift noncubicLayout noncubic_layout_admitted direction true
          (Coordinates.flatten noncubicLayout noncubic_layout_admitted coords)) =
      profile variant component (Coordinates.next noncubicLayout (axisOf direction) coords) := by
  rw [shift, Coordinates.neighbor_flatten, field_at]

private theorem axis_x : axisOf (0 : Fin 3) = Axis3.X := rfl
private theorem axis_y : axisOf (1 : Fin 3) = Axis3.Y := rfl
private theorem axis_z : axisOf (2 : Fin 3) = Axis3.Z := rfl
private theorem two_ne_zero : (2 : Fin 3) ≠ 0 := by decide
private theorem two_ne_one : (2 : Fin 3) ≠ 1 := by decide
private theorem zero_ne_two : (0 : Fin 3) ≠ 2 := by decide
private theorem one_ne_two : (1 : Fin 3) ≠ 2 := by decide
private theorem choices (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private theorem next_x (axis : Axis3) (x : Fin 3) (y : Fin 4) (z : Fin 5) :
    (Coordinates.next noncubicLayout axis (x, y, z)).1.val =
      (match axis with | .X => (x.val + 1) % 3 | _ => x.val) := by
  cases axis
  · change (finRotate 3 x).val = (x.val + 1) % 3
    fin_cases x <;> decide
  · rfl
  · rfl

private theorem next_y (axis : Axis3) (x : Fin 3) (y : Fin 4) (z : Fin 5) :
    (Coordinates.next noncubicLayout axis (x, y, z)).2.1.val =
      (match axis with | .Y => (y.val + 1) % 4 | _ => y.val) := by
  cases axis
  · rfl
  · change (finRotate 4 y).val = (y.val + 1) % 4
    fin_cases y <;> decide
  · rfl

private theorem next_z (axis : Axis3) (x : Fin 3) (y : Fin 4) (z : Fin 5) :
    (Coordinates.next noncubicLayout axis (x, y, z)).2.2.val =
      (match axis with | .Z => (z.val + 1) % 5 | _ => z.val) := by
  cases axis
  · rfl
  · rfl
  · change (finRotate 5 z).val = (z.val + 1) % 5
    fin_cases z <;> decide

private theorem sum_four (f : Fin 4 → ℝ) : (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_three]
  change f 0 + (f 1 + f 2 + f 3) = _
  ring

private theorem sum_five (f : Fin 5 → ℝ) : (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Fin.sum_univ_succ, sum_four]
  change f 0 + (f 1 + f 2 + f 3 + f 4) = _
  ring

private def pointFlux (variant component direction : Fin 3) (coords : Coordinates.Product noncubicLayout) : ℝ :=
  centered ((profile variant direction coords +
    profile variant direction (Coordinates.next noncubicLayout (axisOf component) coords)) / 2)
    (profile variant component coords)
    (profile variant component (Coordinates.next noncubicLayout (axisOf direction) coords))

theorem component_work (variant component : Fin 3) :
    (∑ cell, faceValue noncubicLayout noncubic_layout_admitted (field variant) component cell *
      CenteredMomentumTransport.convection noncubicLayout noncubic_layout_admitted inverseSpacing
        (field variant) component cell) =
      ![![-45, 0, 0], ![0, -54, 0], ![0, 0, -30]] variant component := by
  rw [CenteredMomentumTransport.convection, flux_pairing]
  simp_rw [Coordinates.cell_sum noncubicLayout noncubic_layout_admitted]
  simp only [CenteredMomentumTransport.flux, speed, field_at, field_forward]
  change (∑ direction : Fin 3, (inverseSpacing (axisOf direction) : ℝ) *
    ∑ x : Fin 3, ∑ y : Fin 4, ∑ z : Fin 5,
      (profile variant component (x, y, z) -
        profile variant component (Coordinates.next noncubicLayout (axisOf direction) (x, y, z))) *
      pointFlux variant component direction (x, y, z)) = _
  rcases choices variant with rfl | rfl | rfl <;>
    rcases choices component with rfl | rfl | rfl
  all_goals rw [Fin.sum_univ_three]
  all_goals norm_num [pointFlux, centered, profile, inverseSpacing, axis_x, axis_y, axis_z,
    two_ne_zero, two_ne_one, zero_ne_two, one_ne_two, next_x, next_y, next_z,
    Fin.sum_univ_three, sum_four, sum_five, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem total_work (variant : Fin 3) :
    (∑ face, field variant face *
      CenteredMomentumTransport.transport noncubicLayout noncubic_layout_admitted inverseSpacing (field variant) face) =
      -(![45, 54, 30] variant) := by
  rw [Stencils.face_sum noncubicLayout noncubic_layout_admitted]
  simp only [CenteredMomentumTransport.transport_encode]
  change (∑ component : Fin 3, ∑ cell,
    faceValue noncubicLayout noncubic_layout_admitted (field variant) component cell *
      CenteredMomentumTransport.convection noncubicLayout noncubic_layout_admitted inverseSpacing
        (field variant) component cell) = _
  simp_rw [component_work]
  fin_cases variant <;> norm_num [Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem component_conservation (variant component : Fin 3) :
    ∑ cell, CenteredMomentumTransport.convection noncubicLayout noncubic_layout_admitted inverseSpacing
      (field variant) component cell = 0 := CenteredMomentumTransport.momentum_cancellation _ _ _ _ _

theorem transport_nonzero (variant : Fin 3) :
    ∃ face, CenteredMomentumTransport.transport noncubicLayout noncubic_layout_admitted inverseSpacing
      (field variant) face ≠ 0 := by
  by_contra absent
  have zero : ∀ face, CenteredMomentumTransport.transport noncubicLayout noncubic_layout_admitted
      inverseSpacing (field variant) face = 0 := by simpa only [not_exists, not_not] using absent
  have work := total_work variant
  simp only [zero, mul_zero, sum_const_zero] at work
  fin_cases variant <;> norm_num at work

theorem signed_divergence_work (variant : Fin 3) :
    CenteredMomentumTransport.divergenceWork noncubicLayout noncubic_layout_admitted inverseSpacing 1 1
      (field variant) = -(![45, 54, 30] variant) := by
  unfold CenteredMomentumTransport.divergenceWork
  rw [← CenteredMomentumTransport.energy_work, total_work]
  ring

theorem nonzero_divergence_necessary (variant : Fin 3) :
    ∃ cell, divergence noncubicLayout noncubic_layout_admitted inverseSpacing (field variant) cell ≠ 0 := by
  by_contra absent
  have closed : ∀ cell, divergence noncubicLayout noncubic_layout_admitted inverseSpacing
      (field variant) cell = 0 := by simpa only [not_exists, not_not] using absent
  have zero := CenteredMomentumTransport.divergenceWork_zero noncubicLayout noncubic_layout_admitted
    inverseSpacing 1 1 (field variant) closed
  rw [signed_divergence_work] at zero
  fin_cases variant <;> norm_num at zero

def old : Faces noncubicLayout → ℝ := constant noncubicLayout noncubic_layout_admitted ![1, -2, 1 / 2]
def force : Faces noncubicLayout → ℝ := constant noncubicLayout noncubic_layout_admitted ![2, 1, -1]
def pressure (cell : Cells noncubicLayout) : ℝ :=
  if (Coordinates.decode noncubicLayout noncubic_layout_admitted cell).2.1.val = 1 then 1 else 0

theorem pressure_at (coords : Coordinates.Product noncubicLayout) :
    pressure (Coordinates.flatten noncubicLayout noncubic_layout_admitted coords) =
      if coords.2.1.val = 1 then 1 else 0 := by
  simp only [pressure, Coordinates.decode_flatten]

theorem energy_values : energy noncubicLayout (1 / 6) (field 0) = 10 ∧
    energy noncubicLayout (1 / 6) old = 105 / 4 ∧
    temporalLoss noncubicLayout (1 / 6) old (field 0) = 115 / 4 := by
  simp only [energy, temporalLoss, Stencils.face_sum noncubicLayout noncubic_layout_admitted, Pi.sub_apply]
  simp_rw [Coordinates.cell_sum noncubicLayout noncubic_layout_admitted]
  simp only [field, old, constant, decode_encode, Coordinates.decode_flatten]
  change (1 / 6 / 2 : ℝ) * (∑ component : Fin 3, ∑ x : Fin 3, ∑ y : Fin 4, ∑ z : Fin 5,
    profile 0 component (x, y, z) ^ 2) = 10 ∧
    (1 / 6 / 2 : ℝ) * (∑ component : Fin 3, ∑ x : Fin 3, ∑ y : Fin 4, ∑ z : Fin 5,
      ![1, -2, 1 / 2] component ^ 2) = 105 / 4 ∧
    (1 / 6 / 2 : ℝ) * (∑ component : Fin 3, ∑ x : Fin 3, ∑ y : Fin 4, ∑ z : Fin 5,
      (profile 0 component (x, y, z) - ![1, -2, 1 / 2] component) ^ 2) = 115 / 4
  norm_num [profile, two_ne_zero, two_ne_one, Fin.sum_univ_three, sum_four, sum_five,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem dissipation_value : (Viscosity.model noncubicLayout noncubic_layout_admitted rates).dissipation (field 0) = 20 := by
  rw [Viscosity.dissipation_components]
  simp_rw [Stencils.face_sum noncubicLayout noncubic_layout_admitted]
  simp only [FaceTable.axis, FaceTable.head, FaceTable.tail, decode_encode]
  simp_rw [Coordinates.cell_sum noncubicLayout noncubic_layout_admitted]
  simp only [field, decode_encode, Coordinates.neighbor_flatten, Coordinates.decode_flatten]
  change (∑ component : Fin 3, ∑ direction : Fin 3, ∑ x : Fin 3, ∑ y : Fin 4, ∑ z : Fin 5,
    (rates (axisOf direction) : ℝ) *
      (profile 0 component (Coordinates.next noncubicLayout (axisOf direction) (x, y, z)) -
        profile 0 component (x, y, z)) ^ 2) = 20
  norm_num [profile, rates, axis_x, axis_y, axis_z, next_y, two_ne_zero, two_ne_one,
    Fin.sum_univ_three, sum_four, sum_five]

theorem force_pairing : (∑ face, field 0 face * force face) = 165 := by
  rw [Stencils.face_sum noncubicLayout noncubic_layout_admitted]
  simp_rw [Coordinates.cell_sum noncubicLayout noncubic_layout_admitted]
  simp only [field, force, constant, decode_encode, Coordinates.decode_flatten]
  change (∑ component : Fin 3, ∑ x : Fin 3, ∑ y : Fin 4, ∑ z : Fin 5,
    profile 0 component (x, y, z) * ![2, 1, -1] component) = 165
  norm_num [profile, two_ne_zero, two_ne_one, Fin.sum_univ_three, sum_four, sum_five,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem gradient_pairing :
    (∑ face, (FaceTable.model noncubicLayout noncubic_layout_admitted inverseSpacing).gradient pressure face *
      field 0 face) = -30 := by
  rw [Stencils.face_sum noncubicLayout noncubic_layout_admitted]
  simp only [Stencils.gradient_encode]
  simp_rw [Coordinates.cell_sum noncubicLayout noncubic_layout_admitted]
  simp only [Coordinates.neighbor_flatten, pressure_at, field, decode_encode, Coordinates.decode_flatten]
  change (∑ component : Fin 3, ∑ x : Fin 3, ∑ y : Fin 4, ∑ z : Fin 5,
    (inverseSpacing (axisOf component) : ℝ) *
      ((if (Coordinates.next noncubicLayout (axisOf component) (x, y, z)).2.1.val = 1 then 1 else 0) -
        (if y.val = 1 then 1 else 0)) * profile 0 component (x, y, z)) = -30
  norm_num [profile, inverseSpacing, axis_x, axis_y, axis_z, next_y, two_ne_zero, two_ne_one,
    Fin.sum_univ_three, sum_four, sum_five]

theorem time_pairing : (∑ face, field 0 face * (field 0 face - old face)) = 75 := by
  rw [Stencils.face_sum noncubicLayout noncubic_layout_admitted]
  simp_rw [Coordinates.cell_sum noncubicLayout noncubic_layout_admitted]
  simp only [field, old, constant, decode_encode, Coordinates.decode_flatten]
  change (∑ component : Fin 3, ∑ x : Fin 3, ∑ y : Fin 4, ∑ z : Fin 5,
    profile 0 component (x, y, z) * (profile 0 component (x, y, z) - ![1, -2, 1 / 2] component)) = 75
  norm_num [profile, two_ne_zero, two_ne_one, Fin.sum_univ_three, sum_four, sum_five,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

/-- This computes the actual residual pairing without using backwardEuler_account. -/
theorem residual_work_value :
    residualWork noncubicLayout noncubic_layout_admitted inverseSpacing rates (1 / 6) (1 / 8)
      old (field 0) force pressure = 95 / 12 := by
  have viscosity := Viscosity.work noncubicLayout noncubic_layout_admitted rates (field 0)
  rw [dissipation_value] at viscosity
  unfold residualWork CenteredMomentumTransport.residual
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  have grad : (∑ face, field 0 face *
      (FaceTable.model noncubicLayout noncubic_layout_admitted inverseSpacing).gradient pressure face) = -30 := by
    simpa only [mul_comm] using gradient_pairing
  have time : (∑ face, field 0 face * ((field 0 face - old face) / (1 / 8 : ℝ))) = 600 := by
    simp only [← mul_div_assoc, ← sum_div, time_pairing]
    norm_num
  rw [time, total_work, viscosity, grad, force_pairing]
  norm_num

theorem candidate_residual_nonzero :
    CenteredMomentumTransport.residual noncubicLayout noncubic_layout_admitted inverseSpacing rates (1 / 8)
      old (field 0) force pressure ≠ 0 := by
  intro zero
  have work := residual_work_value
  simp only [residualWork, zero, Pi.zero_apply, mul_zero, sum_const_zero] at work
  norm_num at work

theorem complete_residual_account :
    energy noncubicLayout (1 / 6) (field 0) - energy noncubicLayout (1 / 6) old +
        temporalLoss noncubicLayout (1 / 6) old (field 0) +
        viscousLoss noncubicLayout noncubic_layout_admitted rates (1 / 6) (1 / 8) (field 0) +
        CenteredMomentumTransport.divergenceWork noncubicLayout noncubic_layout_admitted inverseSpacing
          (1 / 6) (1 / 8) (field 0) - externalWork noncubicLayout (1 / 6) (1 / 8) (field 0) force -
        residualWork noncubicLayout noncubic_layout_admitted inverseSpacing rates (1 / 6) (1 / 8)
          old (field 0) force pressure -
        pressureWork noncubicLayout noncubic_layout_admitted inverseSpacing (1 / 6) (1 / 8) (field 0) pressure = 0 := by
  have pressureValue := (FaceTable.model noncubicLayout noncubic_layout_admitted inverseSpacing).pairing pressure (field 0)
  rw [gradient_pairing] at pressureValue
  change (∑ cell, pressure cell * divergence noncubicLayout noncubic_layout_admitted inverseSpacing (field 0) cell) = _
    at pressureValue
  have conv := CenteredMomentumTransport.energy_work noncubicLayout noncubic_layout_admitted inverseSpacing (field 0)
  rw [total_work] at conv
  simp only [energy_values.1, energy_values.2.1, energy_values.2.2, viscousLoss, dissipation_value,
    CenteredMomentumTransport.divergenceWork, externalWork, force_pairing, residual_work_value, pressureWork]
  norm_num at conv pressureValue ⊢
  linear_combination -conv / 96 - pressureValue / 48

theorem constant_viscous_zero (rate : Axis3 → ℝ≥0) (values : Fin 3 → ℝ) :
    (Viscosity.model noncubicLayout noncubic_layout_admitted rate).rhs
      (constant noncubicLayout noncubic_layout_admitted values) = 0 := by
  funext face
  simp [Semantics.ChannelViscosity.Model.rhs, Viscosity.model, Viscosity.head, Viscosity.tail,
    constant, decode_encode]

def forcedMean : Faces noncubicLayout → ℝ :=
  constant noncubicLayout noncubic_layout_admitted ![5 / 4, -15 / 8, 3 / 8]

theorem mean_forcing_increment (component : Fin 3) (cell : Cells noncubicLayout) :
    faceValue noncubicLayout noncubic_layout_admitted forcedMean component cell -
        faceValue noncubicLayout noncubic_layout_admitted old component cell =
      (1 / 8 : ℝ) * faceValue noncubicLayout noncubic_layout_admitted force component cell := by
  simp only [forcedMean, old, force, faceValue_constant]
  rcases choices component with rfl | rfl | rfl <;>
    norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem mean_forcing_residual_zero :
    CenteredMomentumTransport.residual noncubicLayout noncubic_layout_admitted inverseSpacing rates (1 / 8)
      old forcedMean force 0 = 0 := by
  funext face
  simp only [forcedMean, CenteredMomentumTransport.residual, CenteredMomentumTransport.transport,
    CenteredMomentumTransport.constant_convection, Pi.zero_apply, constant_viscous_zero,
    Semantics.CartesianProjection.Model.gradient, sub_self, mul_zero, add_zero, sub_zero,
    old, force, constant]
  generalize (FaceTable.decode noncubicLayout noncubic_layout_admitted face).1 = component
  rcases choices component with rfl | rfl | rfl <;>
    norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

end
end Navier.Grid3.CenteredMomentumTransportRegressions

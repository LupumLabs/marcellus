import Navier.Grid3.MomentumTransport
import Navier.Grid3.Coordinates

/-! Source-backed 3×4×5 topology, both donor signs, shear and compression.
The compressive case rules out unconditional energy dissipation. -/

namespace Navier.Grid3.MomentumTransportRegressions

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open FaceTable MomentumTransport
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

theorem all_axis_translations (first second : Fin 3) (forward otherForward : Bool)
    (cell : Cells noncubicLayout) :
    shift noncubicLayout noncubic_layout_admitted first forward
        (shift noncubicLayout noncubic_layout_admitted second otherForward cell) =
      shift noncubicLayout noncubic_layout_admitted second otherForward
        (shift noncubicLayout noncubic_layout_admitted first forward cell) :=
  shift_commute noncubicLayout noncubic_layout_admitted first forward second otherForward cell

theorem positive_donor : donor 2 3 5 = 6 := by norm_num [donor]
theorem negative_donor : donor (-2) 3 5 = -10 := by norm_num [donor]
theorem zero_donor : donor 0 3 5 = 0 := by norm_num [donor]

def inverseSpacing : Axis3 → ℝ≥0
  | .X => 1
  | .Y => 2
  | .Z => 3

theorem constant_preserved (component : Fin 3) :
    convection noncubicLayout noncubic_layout_admitted inverseSpacing
        (constant noncubicLayout noncubic_layout_admitted ![2, -3, 1 / 2]) component = 0 ∧
      divergence noncubicLayout noncubic_layout_admitted inverseSpacing
        (constant noncubicLayout noncubic_layout_admitted ![2, -3, 1 / 2]) = 0 :=
  ⟨constant_convection _ _ _ _ _, constant_divergence _ _ _ _⟩

/-- A nonconstant X velocity depends on Y. The compressible profile also has
a single positive Y face; the shear profile has constant Y velocity instead. -/
def profile (compressible : Bool) (component : Fin 3) (coords : Coordinates.Product noncubicLayout) : ℝ :=
  if component = 0 then (if coords.2.1.val = 2 then 2 else 1)
  else if component = 1 then
    (if compressible then (if coords.2.1.val = 1 then 1 else 0) else 1)
  else 0

def profileField (compressible : Bool) : Faces noncubicLayout → ℝ :=
  fun face => profile compressible (FaceTable.decode noncubicLayout noncubic_layout_admitted face).1
    (Coordinates.decode noncubicLayout noncubic_layout_admitted
      (FaceTable.decode noncubicLayout noncubic_layout_admitted face).2)

theorem profile_at (compressible : Bool) (component : Fin 3) (coords : Coordinates.Product noncubicLayout) :
    faceValue noncubicLayout noncubic_layout_admitted (profileField compressible) component
      (Coordinates.flatten noncubicLayout noncubic_layout_admitted coords) = profile compressible component coords := by
  simp only [faceValue, profileField, decode_encode, Coordinates.decode_flatten]

theorem profile_forward (compressible : Bool) (component direction : Fin 3)
    (coords : Coordinates.Product noncubicLayout) :
    faceValue noncubicLayout noncubic_layout_admitted (profileField compressible) component
        (shift noncubicLayout noncubic_layout_admitted direction true
          (Coordinates.flatten noncubicLayout noncubic_layout_admitted coords)) =
      profile compressible component (Coordinates.next noncubicLayout (axisOf direction) coords) := by
  rw [shift, Coordinates.neighbor_flatten, profile_at]

private def pointFlux (compressible : Bool) (component direction : Fin 3)
    (coords : Coordinates.Product noncubicLayout) : ℝ :=
  donor ((profile compressible direction coords +
    profile compressible direction (Coordinates.next noncubicLayout (axisOf component) coords)) / 2)
    (profile compressible component coords)
    (profile compressible component (Coordinates.next noncubicLayout (axisOf direction) coords))

private def pointWork (compressible : Bool) (component direction : Fin 3)
    (coords : Coordinates.Product noncubicLayout) : ℝ :=
  (profile compressible component coords -
    profile compressible component (Coordinates.next noncubicLayout (axisOf direction) coords)) *
    pointFlux compressible component direction coords

private def pointJump (component direction : Fin 3) (coords : Coordinates.Product noncubicLayout) : ℝ :=
  |(profile true direction coords +
    profile true direction (Coordinates.next noncubicLayout (axisOf component) coords)) / 2| *
    (profile true component (Coordinates.next noncubicLayout (axisOf direction) coords) -
      profile true component coords) ^ 2

private theorem axis_x : axisOf (0 : Fin 3) = Axis3.X := rfl
private theorem axis_y : axisOf (1 : Fin 3) = Axis3.Y := rfl
private theorem axis_z : axisOf (2 : Fin 3) = Axis3.Z := rfl

private theorem next_y (axis : Axis3) (x : Fin 3) (y : Fin 4) (z : Fin 5) :
    (Coordinates.next noncubicLayout axis (x, y, z)).2.1.val =
      (match axis with | .Y => (y.val + 1) % 4 | _ => y.val) := by
  cases axis
  · rfl
  · change (finRotate 4 y).val = (y.val + 1) % 4
    fin_cases y <;> decide
  · rfl

private theorem sum_four (f : Fin 4 → ℝ) : (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_three]
  change f 0 + (f 1 + f 2 + f 3) = _
  ring

private theorem sum_five (f : Fin 5 → ℝ) : (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Fin.sum_univ_succ, sum_four]
  change f 0 + (f 1 + f 2 + f 3 + f 4) = _
  ring

/-- These numbers are finite sums over all 60 actual cells, using the source
coordinate/translation equivalence rather than a substituted toy cycle. -/
theorem profile_component_work (compressible : Bool) (component : Fin 3) :
    (∑ cell, faceValue noncubicLayout noncubic_layout_admitted (profileField compressible) component cell *
      convection noncubicLayout noncubic_layout_admitted inverseSpacing (profileField compressible) component cell) =
      if compressible then (if component = 0 then -30 else if component = 1 then 15 else 0)
      else (if component = 0 then 30 else 0) := by
  rw [convection, flux_pairing]
  simp_rw [Coordinates.cell_sum noncubicLayout noncubic_layout_admitted]
  simp only [flux, speed, profile_at, profile_forward]
  change (∑ direction : Fin 3, (inverseSpacing (axisOf direction) : ℝ) *
    ∑ x : Fin 3, ∑ y : Fin 4, ∑ z : Fin 5, pointWork compressible component direction (x, y, z)) = _
  cases compressible <;> fin_cases component
  all_goals norm_num [pointWork, pointFlux, profile, inverseSpacing, axis_x, axis_y, axis_z,
    next_y, Fin.sum_univ_three, sum_four, sum_five, donor]

theorem compression_jump_loss :
    jumpLoss noncubicLayout noncubic_layout_admitted inverseSpacing (profileField true) 0 = 30 := by
  unfold jumpLoss
  simp_rw [Coordinates.cell_sum noncubicLayout noncubic_layout_admitted]
  simp only [speed, profile_at, profile_forward]
  change (∑ direction : Fin 3, (inverseSpacing (axisOf direction) : ℝ) *
    ∑ x : Fin 3, ∑ y : Fin 4, ∑ z : Fin 5, pointJump 0 direction (x, y, z)) = 30
  norm_num [pointJump, profile, inverseSpacing, axis_x, axis_y, axis_z,
    next_y, Fin.sum_univ_three, sum_four, sum_five]

theorem compression_divergence_work :
    divergenceWork noncubicLayout noncubic_layout_admitted inverseSpacing (profileField true) 0 = -90 := by
  have identity := component_energy_work noncubicLayout noncubic_layout_admitted inverseSpacing (profileField true) 0
  rw [profile_component_work, compression_jump_loss] at identity
  norm_num at identity
  linarith

theorem compression_has_dual_divergence :
    ∃ cell, dualDivergence noncubicLayout noncubic_layout_admitted inverseSpacing (profileField true) 0 cell ≠ 0 := by
  by_contra absent
  have zero : ∀ cell, dualDivergence noncubicLayout noncubic_layout_admitted inverseSpacing
      (profileField true) 0 cell = 0 := by simpa only [not_exists, not_not] using absent
  have work : divergenceWork noncubicLayout noncubic_layout_admitted inverseSpacing (profileField true) 0 = 0 := by
    simp only [divergenceWork, zero, mul_zero, sum_const_zero]
  rw [compression_divergence_work] at work
  norm_num at work

theorem compression_energy_work_negative :
    (∑ face, profileField true face *
      transport noncubicLayout noncubic_layout_admitted inverseSpacing (profileField true) face) = -15 := by
  rw [Stencils.face_sum noncubicLayout noncubic_layout_admitted]
  simp only [transport_encode]
  change (∑ component : Fin 3, ∑ cell,
    faceValue noncubicLayout noncubic_layout_admitted (profileField true) component cell *
      convection noncubicLayout noncubic_layout_admitted inverseSpacing (profileField true) component cell) = -15
  rw [show (∑ component : Fin 3, ∑ cell,
    faceValue noncubicLayout noncubic_layout_admitted (profileField true) component cell *
      convection noncubicLayout noncubic_layout_admitted inverseSpacing (profileField true) component cell) =
      ∑ component : Fin 3, (if true then (if component = 0 then -30 else if component = 1 then 15 else 0)
        else (if component = 0 then 30 else 0)) from
    sum_congr rfl (fun component _ => profile_component_work true component)]
  norm_num [Fin.sum_univ_three, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

theorem shear_divergence_zero :
    ∀ cell, divergence noncubicLayout noncubic_layout_admitted inverseSpacing (profileField false) cell = 0 := by
  have diagonal : ∀ direction cell,
      faceValue noncubicLayout noncubic_layout_admitted (profileField false) direction
        (shift noncubicLayout noncubic_layout_admitted direction true cell) =
      faceValue noncubicLayout noncubic_layout_admitted (profileField false) direction cell := by
    intro direction cell
    rw [← Coordinates.flatten_decode noncubicLayout noncubic_layout_admitted cell]
    simp only [profile_forward, profile_at]
    fin_cases direction <;> simp [profile, Coordinates.next, axisOf]
  intro cell
  rw [divergence_apply]
  apply sum_eq_zero
  intro direction _
  have same := diagonal direction (shift noncubicLayout noncubic_layout_admitted direction false cell)
  rw [shift_forward_backward] at same
  rw [same, sub_self, mul_zero]

theorem shear_dual_divergence_zero (component : Fin 3) :
    dualDivergence noncubicLayout noncubic_layout_admitted inverseSpacing (profileField false) component = 0 :=
  dual_divergence_zero _ _ _ _ shear_divergence_zero component

theorem shear_work_positive :
    (∑ cell, faceValue noncubicLayout noncubic_layout_admitted (profileField false) 0 cell *
      convection noncubicLayout noncubic_layout_admitted inverseSpacing (profileField false) 0 cell) = 30 := by
  simpa only [Bool.false_eq_true, if_false, ite_true] using profile_component_work false 0

theorem all_components_momentum (compressible : Bool) (dt : ℝ) (component : Fin 3) :
    (∑ cell, faceValue noncubicLayout noncubic_layout_admitted
      (predictor noncubicLayout noncubic_layout_admitted inverseSpacing dt (profileField compressible)) component cell) =
      ∑ cell, faceValue noncubicLayout noncubic_layout_admitted (profileField compressible) component cell :=
  predictor_momentum _ _ _ _ _ _

end
end Navier.Grid3.MomentumTransportRegressions

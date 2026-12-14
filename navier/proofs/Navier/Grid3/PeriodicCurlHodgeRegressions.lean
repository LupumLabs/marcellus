import Navier.Grid3.PeriodicCurlHodge
import Navier.Grid3.Coordinates

/-! Exact source-backed 3×4×5 checks with anisotropic inverse spacings.
The gradient case retains nonzero divergence; the rotational case exercises
all three edge components. No native arithmetic is identified here. -/

namespace Navier.Grid3.PeriodicCurlHodgeRegressions

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open FaceTable MomentumTransport PeriodicCurlHodge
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

def inverseSpacing : Axis3 → ℝ≥0
  | .X => 1
  | .Y => 2
  | .Z => 3

theorem constant_norms :
    gradientNorm noncubicLayout noncubic_layout_admitted inverseSpacing
        (constant noncubicLayout noncubic_layout_admitted ![2, -3, 1 / 2]) = 0 ∧
      curlNorm noncubicLayout noncubic_layout_admitted inverseSpacing
        (constant noncubicLayout noncubic_layout_admitted ![2, -3, 1 / 2]) = 0 ∧
      divergenceNorm noncubicLayout noncubic_layout_admitted inverseSpacing
        (constant noncubicLayout noncubic_layout_admitted ![2, -3, 1 / 2]) = 0 := by
  have derivative (direction component : Fin 3) (cell : Cells noncubicLayout) :
      forward noncubicLayout noncubic_layout_admitted inverseSpacing direction
        (faceValue noncubicLayout noncubic_layout_admitted
          (constant noncubicLayout noncubic_layout_admitted ![2, -3, 1 / 2]) component) cell = 0 := by
    simp only [forward, faceValue_constant, sub_self, mul_zero]
  have curlZero (component : Fin 3) (cell : Cells noncubicLayout) :
      curl noncubicLayout noncubic_layout_admitted inverseSpacing
        (constant noncubicLayout noncubic_layout_admitted ![2, -3, 1 / 2]) component cell = 0 := by
    fin_cases component <;> simp only [curl, derivative, sub_self]
  simp only [gradientNorm, curlNorm, divergenceNorm, derivative, curlZero,
    constant_divergence, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), sum_const_zero, and_self]

/-- Values are attached through the actual admitted face and cell decoders. -/
def field (profile : Fin 3 → Coordinates.Product noncubicLayout → ℝ) : Faces noncubicLayout → ℝ :=
  fun face => profile (FaceTable.decode noncubicLayout noncubic_layout_admitted face).1
    (Coordinates.decode noncubicLayout noncubic_layout_admitted
      (FaceTable.decode noncubicLayout noncubic_layout_admitted face).2)

theorem field_at (profile : Fin 3 → Coordinates.Product noncubicLayout → ℝ)
    (component : Fin 3) (coords : Coordinates.Product noncubicLayout) :
    faceValue noncubicLayout noncubic_layout_admitted (field profile) component
      (Coordinates.flatten noncubicLayout noncubic_layout_admitted coords) = profile component coords := by
  simp only [faceValue, field, decode_encode, Coordinates.decode_flatten]

theorem field_forward (profile : Fin 3 → Coordinates.Product noncubicLayout → ℝ)
    (component direction : Fin 3) (coords : Coordinates.Product noncubicLayout) :
    faceValue noncubicLayout noncubic_layout_admitted (field profile) component
        (shift noncubicLayout noncubic_layout_admitted direction true
          (Coordinates.flatten noncubicLayout noncubic_layout_admitted coords)) =
      profile component (Coordinates.next noncubicLayout (axisOf direction) coords) := by
  rw [shift, Coordinates.neighbor_flatten, field_at]

private theorem axis_x : axisOf (0 : Fin 3) = Axis3.X := rfl
private theorem axis_y : axisOf (1 : Fin 3) = Axis3.Y := rfl
private theorem axis_z : axisOf (2 : Fin 3) = Axis3.Z := rfl
private theorem two_ne_zero : (2 : Fin 3) ≠ 0 := by decide
private theorem two_ne_one : (2 : Fin 3) ≠ 1 := by decide

private theorem next_x (axis : Axis3) (coords : Coordinates.Product noncubicLayout) :
    (Coordinates.next noncubicLayout axis coords).1.val =
      (match axis with | .X => (coords.1.val + 1) % 3 | _ => coords.1.val) := by
  cases axis
  · change (finRotate 3 coords.1).val = (coords.1.val + 1) % 3
    have values (x : Fin 3) : (finRotate 3 x).val = (x.val + 1) % 3 := by
      fin_cases x <;> decide
    exact values coords.1
  · rfl
  · rfl

private theorem next_y (axis : Axis3) (coords : Coordinates.Product noncubicLayout) :
    (Coordinates.next noncubicLayout axis coords).2.1.val =
      (match axis with | .Y => (coords.2.1.val + 1) % 4 | _ => coords.2.1.val) := by
  cases axis
  · rfl
  · change (finRotate 4 coords.2.1).val = (coords.2.1.val + 1) % 4
    have values (y : Fin 4) : (finRotate 4 y).val = (y.val + 1) % 4 := by
      fin_cases y <;> decide
    exact values coords.2.1
  · rfl

private theorem next_z (axis : Axis3) (coords : Coordinates.Product noncubicLayout) :
    (Coordinates.next noncubicLayout axis coords).2.2.val =
      (match axis with | .Z => (coords.2.2.val + 1) % 5 | _ => coords.2.2.val) := by
  cases axis
  · rfl
  · rfl
  · change (finRotate 5 coords.2.2).val = (coords.2.2.val + 1) % 5
    have values (z : Fin 5) : (finRotate 5 z).val = (z.val + 1) % 5 := by
      fin_cases z <;> decide
    exact values coords.2.2

private theorem sum_four (f : Fin 4 → ℝ) : (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_three]
  change f 0 + (f 1 + f 2 + f 3) = _
  ring

private theorem sum_five (f : Fin 5 → ℝ) : (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Fin.sum_univ_succ, sum_four]
  change f 0 + (f 1 + f 2 + f 3 + f 4) = _
  ring

private def pointDerivative (profile : Fin 3 → Coordinates.Product noncubicLayout → ℝ)
    (component direction : Fin 3) (coords : Coordinates.Product noncubicLayout) : ℝ :=
  (inverseSpacing (axisOf direction) : ℝ) *
    (profile component (Coordinates.next noncubicLayout (axisOf direction) coords) - profile component coords)

theorem field_gradient_norm (profile : Fin 3 → Coordinates.Product noncubicLayout → ℝ) :
    gradientNorm noncubicLayout noncubic_layout_admitted inverseSpacing (field profile) =
      ∑ component : Fin 3, ∑ direction : Fin 3, ∑ x : Fin 3, ∑ y : Fin 4, ∑ z : Fin 5,
        pointDerivative profile component direction (x, y, z) ^ 2 := by
  unfold gradientNorm
  simp_rw [Coordinates.cell_sum noncubicLayout noncubic_layout_admitted]
  simp only [forward, field_forward, field_at, pointDerivative]
  rfl

def potential (cell : Cells noncubicLayout) : ℝ :=
  if (Coordinates.decode noncubicLayout noncubic_layout_admitted cell).2.1.val = 1 then 1 else 0

theorem potential_at (coords : Coordinates.Product noncubicLayout) :
    potential (Coordinates.flatten noncubicLayout noncubic_layout_admitted coords) =
      if coords.2.1.val = 1 then 1 else 0 := by
  simp only [potential, Coordinates.decode_flatten]

def gradientProfile (component : Fin 3) (coords : Coordinates.Product noncubicLayout) : ℝ :=
  if component = 1 then (if coords.2.1.val = 0 then 2 else if coords.2.1.val = 1 then -2 else 0) else 0

theorem gradient_is_actual :
    field gradientProfile = gradient noncubicLayout noncubic_layout_admitted inverseSpacing potential := by
  have pointwise (component : Fin 3) (coords : Coordinates.Product noncubicLayout) :
      gradientProfile component coords = forward noncubicLayout noncubic_layout_admitted inverseSpacing
        component potential (Coordinates.flatten noncubicLayout noncubic_layout_admitted coords) := by
    simp only [forward, shift, Coordinates.neighbor_flatten, potential_at]
    rcases coords with ⟨x, y, z⟩
    fin_cases component
    · change (0 : ℝ) = 1 * ((if y.val = 1 then 1 else 0) - (if y.val = 1 then 1 else 0))
      ring
    · norm_num [gradientProfile, inverseSpacing, axis_y, next_y]
      fin_cases y <;> norm_num
    · change (0 : ℝ) = 3 * ((if y.val = 1 then 1 else 0) - (if y.val = 1 then 1 else 0))
      ring
  funext face
  let decoded := FaceTable.decode noncubicLayout noncubic_layout_admitted face
  rw [← FaceTable.encode_decode noncubicLayout noncubic_layout_admitted face]
  change faceValue noncubicLayout noncubic_layout_admitted (field gradientProfile) decoded.1 decoded.2 =
    faceValue noncubicLayout noncubic_layout_admitted
      (gradient noncubicLayout noncubic_layout_admitted inverseSpacing potential) decoded.1 decoded.2
  rw [← Coordinates.flatten_decode noncubicLayout noncubic_layout_admitted decoded.2]
  rw [field_at, gradient_component]
  exact pointwise decoded.1 _

theorem gradient_curl_zero (component : Fin 3) (cell : Cells noncubicLayout) :
    curl noncubicLayout noncubic_layout_admitted inverseSpacing (field gradientProfile) component cell = 0 := by
  rw [gradient_is_actual]
  exact curl_gradient_zero _ _ _ _ _ _

theorem gradient_norm_value :
    gradientNorm noncubicLayout noncubic_layout_admitted inverseSpacing (field gradientProfile) = 1440 := by
  rw [field_gradient_norm]
  norm_num [pointDerivative, gradientProfile, inverseSpacing, axis_x, axis_y, axis_z,
    next_y, two_ne_one, Fin.sum_univ_three, sum_four, sum_five]

theorem gradient_requires_divergence :
    curlNorm noncubicLayout noncubic_layout_admitted inverseSpacing (field gradientProfile) = 0 ∧
      divergenceNorm noncubicLayout noncubic_layout_admitted inverseSpacing (field gradientProfile) = 1440 := by
  have zero : curlNorm noncubicLayout noncubic_layout_admitted inverseSpacing (field gradientProfile) = 0 := by
    simp only [curlNorm, gradient_curl_zero, zero_pow (by decide : 2 ≠ 0), sum_const_zero]
  have identity := hodge_identity noncubicLayout noncubic_layout_admitted inverseSpacing (field gradientProfile)
  rw [gradient_norm_value, zero, zero_add] at identity
  exact ⟨zero, identity.symm⟩

theorem divergence_term_necessary :
    gradientNorm noncubicLayout noncubic_layout_admitted inverseSpacing (field gradientProfile) ≠
      curlNorm noncubicLayout noncubic_layout_admitted inverseSpacing (field gradientProfile) := by
  rw [gradient_norm_value, gradient_requires_divergence.1]
  norm_num

/-- Each velocity component varies in a transverse direction. -/
def rotationalProfile (component : Fin 3) (coords : Coordinates.Product noncubicLayout) : ℝ :=
  if component = 0 then (if coords.2.1.val = 1 then 1 else 0)
  else if component = 1 then (if coords.2.2.val = 1 then 1 else 0)
  else if coords.1.val = 1 then 1 else 0

theorem rotational_divergence_zero :
    ∀ cell, MomentumTransport.divergence noncubicLayout noncubic_layout_admitted inverseSpacing
      (field rotationalProfile) cell = 0 := by
  have diagonal : ∀ direction cell,
      faceValue noncubicLayout noncubic_layout_admitted (field rotationalProfile) direction
        (shift noncubicLayout noncubic_layout_admitted direction true cell) =
      faceValue noncubicLayout noncubic_layout_admitted (field rotationalProfile) direction cell := by
    intro direction cell
    rw [← Coordinates.flatten_decode noncubicLayout noncubic_layout_admitted cell]
    simp only [field_forward, field_at]
    fin_cases direction <;> simp [rotationalProfile, Coordinates.next, axis_x, axis_y, axis_z,
      two_ne_zero, two_ne_one]
  intro cell
  rw [divergence_apply]
  apply sum_eq_zero
  intro direction _
  have same := diagonal direction (shift noncubicLayout noncubic_layout_admitted direction false cell)
  rw [shift_forward_backward] at same
  rw [same, sub_self, mul_zero]

theorem rotational_gradient_norm :
    gradientNorm noncubicLayout noncubic_layout_admitted inverseSpacing (field rotationalProfile) = 376 := by
  rw [field_gradient_norm]
  norm_num [pointDerivative, rotationalProfile, inverseSpacing, axis_x, axis_y, axis_z,
    next_x, next_y, next_z, two_ne_zero, two_ne_one, Fin.sum_univ_three, sum_four, sum_five]

theorem rotational_curl_norm :
    curlNorm noncubicLayout noncubic_layout_admitted inverseSpacing (field rotationalProfile) = 376 := by
  have zero : divergenceNorm noncubicLayout noncubic_layout_admitted inverseSpacing (field rotationalProfile) = 0 := by
    simp only [divergenceNorm, rotational_divergence_zero, zero_pow (by decide : 2 ≠ 0), sum_const_zero]
  have identity := hodge_identity noncubicLayout noncubic_layout_admitted inverseSpacing (field rotationalProfile)
  rw [rotational_gradient_norm, zero, add_zero] at identity
  exact identity.symm

theorem rotational_curl_at_origin (component : Fin 3) :
    curl noncubicLayout noncubic_layout_admitted inverseSpacing (field rotationalProfile) component
        (Coordinates.flatten noncubicLayout noncubic_layout_admitted ((0 : Fin 3), (0 : Fin 4), (0 : Fin 5))) =
      ![-3, -1, -2] component := by
  fin_cases component
  all_goals simp only [curl, forward, field_forward, field_at]
  all_goals norm_num [rotationalProfile, inverseSpacing, axis_x, axis_y, axis_z, next_x, next_y, next_z,
    two_ne_zero, two_ne_one]

theorem rotational_physical_values :
    enstrophy noncubicLayout noncubic_layout_admitted inverseSpacing (1 / 6) (field rotationalProfile) = 94 / 3 ∧
      (1 / 6 : ℝ) * (Viscosity.model noncubicLayout noncubic_layout_admitted
        (nominalRates inverseSpacing 2)).dissipation (field rotationalProfile) = 376 / 3 := by
  rw [enstrophy, rotational_curl_norm, nominal_viscous_loss, rotational_gradient_norm]
  norm_num

end
end Navier.Grid3.PeriodicCurlHodgeRegressions

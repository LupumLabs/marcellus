import Navier.Grid3.MomentumTransport

/-! Compatible exact-real MAC curl and Hodge identity on the existing
source-backed periodic Layout3. Curl labels denote edges, not native face or
cell constructors. Geometry and native arithmetic correspondence remain inputs. -/

namespace Navier.Grid3.PeriodicCurlHodge

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open FaceTable MomentumTransport
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

variable (grid : Layout3) (admitted : AdmittedIntegerLayout grid)

def forward (c : Axis3 → ℝ≥0) (direction : Fin 3) (f : Cells grid → ℝ) : Cells grid → ℝ :=
  fun cell => (c (axisOf direction) : ℝ) * (f (shift grid admitted direction true cell) - f cell)

def backward (c : Axis3 → ℝ≥0) (direction : Fin 3) (f : Cells grid → ℝ) : Cells grid → ℝ :=
  fun cell => (c (axisOf direction) : ℝ) * (f cell - f (shift grid admitted direction false cell))

theorem forward_commute (c : Axis3 → ℝ≥0) (first second : Fin 3) (f : Cells grid → ℝ) :
    forward grid admitted c first (forward grid admitted c second f) =
      forward grid admitted c second (forward grid admitted c first f) := by
  funext cell
  simp only [forward]
  rw [shift_commute grid admitted second true first true cell]
  ring

theorem mixed_commute (c : Axis3 → ℝ≥0) (first second : Fin 3) (f : Cells grid → ℝ) :
    backward grid admitted c first (forward grid admitted c second f) =
      forward grid admitted c second (backward grid admitted c first f) := by
  funext cell
  simp only [forward, backward]
  rw [shift_commute grid admitted second true first false cell]
  ring

theorem backward_adjoint (c : Axis3 → ℝ≥0) (direction : Fin 3) (f g : Cells grid → ℝ) :
    (∑ cell, f cell * backward grid admitted c direction g cell) =
      -(∑ cell, forward grid admitted c direction f cell * g cell) := by
  calc
    _ = (c (axisOf direction) : ℝ) *
        ∑ cell, f cell * (g cell - g (shift grid admitted direction false cell)) := by
      simp only [backward, mul_sum]
      apply sum_congr rfl
      intro cell _
      ring
    _ = (c (axisOf direction) : ℝ) *
        ∑ cell, (f cell - f (shift grid admitted direction true cell)) * g cell := by
      rw [summation_by_parts]
    _ = _ := by
      simp only [forward, mul_sum, ← sum_neg_distrib]
      apply sum_congr rfl
      intro cell _
      ring

theorem forward_adjoint (c : Axis3 → ℝ≥0) (direction : Fin 3) (f g : Cells grid → ℝ) :
    (∑ cell, forward grid admitted c direction f cell * g cell) =
      -(∑ cell, f cell * backward grid admitted c direction g cell) := by
  have identity := backward_adjoint grid admitted c direction f g
  linarith

/-- The mixed inner products agree only after periodic summation. -/
theorem mixed_product (c : Axis3 → ℝ≥0) (first second : Fin 3) (f g : Cells grid → ℝ) :
    (∑ cell, forward grid admitted c first f cell * forward grid admitted c second g cell) =
      ∑ cell, backward grid admitted c first g cell * backward grid admitted c second f cell := by
  calc
    _ = -(∑ cell, f cell * forward grid admitted c second (backward grid admitted c first g) cell) := by
      rw [forward_adjoint, mixed_commute]
    _ = -(∑ cell, forward grid admitted c second (backward grid admitted c first g) cell * f cell) := by
      congr 1
      apply sum_congr rfl
      intro cell _
      ring
    _ = _ := by rw [forward_adjoint, neg_neg]

theorem difference_norm (c : Axis3 → ℝ≥0) (direction : Fin 3) (f : Cells grid → ℝ) :
    (∑ cell, forward grid admitted c direction f cell ^ 2) =
      ∑ cell, backward grid admitted c direction f cell ^ 2 := by
  have atForward (cell : Cells grid) :
      backward grid admitted c direction f (shift grid admitted direction true cell) =
        forward grid admitted c direction f cell := by
    simp only [forward, backward, shift_backward_forward]
  simpa only [atForward] using shift_sum grid admitted direction true
    (fun cell => backward grid admitted c direction f cell ^ 2)

/-- X curl is located at (x_center,y_face,z_face), with cyclic Y/Z locations.
The component/cell pair is a mathematical label and supplies no native edge API. -/
def curl (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (component : Fin 3) (cell : Cells grid) : ℝ :=
  match component.val with
  | 0 => forward grid admitted c 1 (faceValue grid admitted u 2) cell -
      forward grid admitted c 2 (faceValue grid admitted u 1) cell
  | 1 => forward grid admitted c 2 (faceValue grid admitted u 0) cell -
      forward grid admitted c 0 (faceValue grid admitted u 2) cell
  | _ => forward grid admitted c 0 (faceValue grid admitted u 1) cell -
      forward grid admitted c 1 (faceValue grid admitted u 0) cell

def gradient (c : Axis3 → ℝ≥0) (p : Cells grid → ℝ) : Faces grid → ℝ :=
  (FaceTable.model grid admitted c).gradient p

theorem gradient_component (c : Axis3 → ℝ≥0) (p : Cells grid → ℝ) (component : Fin 3) :
    faceValue grid admitted (gradient grid admitted c p) component = forward grid admitted c component p := by
  funext cell
  exact Stencils.gradient_encode grid admitted c p component cell

theorem curl_gradient_zero (c : Axis3 → ℝ≥0) (p : Cells grid → ℝ) (component : Fin 3) (cell : Cells grid) :
    curl grid admitted c (gradient grid admitted c p) component cell = 0 := by
  fin_cases component <;> simp only [curl, gradient_component]
  all_goals rw [forward_commute]; exact sub_self _

def gradientNorm (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) : ℝ :=
  ∑ component : Fin 3, ∑ direction : Fin 3, ∑ cell,
    forward grid admitted c direction (faceValue grid admitted u component) cell ^ 2

def curlNorm (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) : ℝ :=
  ∑ component : Fin 3, ∑ cell, curl grid admitted c u component cell ^ 2

def divergenceNorm (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) : ℝ :=
  ∑ cell, MomentumTransport.divergence grid admitted c u cell ^ 2

theorem divergence_backward (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (cell : Cells grid) :
    MomentumTransport.divergence grid admitted c u cell =
      backward grid admitted c 0 (faceValue grid admitted u 0) cell +
      backward grid admitted c 1 (faceValue grid admitted u 1) cell +
      backward grid admitted c 2 (faceValue grid admitted u 2) cell := by
  rw [divergence_apply, Fin.sum_univ_three]
  rfl

private theorem square_sub_sum (f g : Cells grid → ℝ) :
    (∑ cell, (f cell - g cell) ^ 2) =
      (∑ cell, f cell ^ 2) + (∑ cell, g cell ^ 2) - 2 * ∑ cell, f cell * g cell := by
  calc
    _ = ∑ cell, (f cell ^ 2 + g cell ^ 2 - 2 * (f cell * g cell)) := by
      apply sum_congr rfl
      intro cell _
      ring
    _ = _ := by simp only [sum_sub_distrib, sum_add_distrib, mul_sum]

private theorem square_three_sum (f g h : Cells grid → ℝ) :
    (∑ cell, (f cell + g cell + h cell) ^ 2) =
      (∑ cell, f cell ^ 2) + (∑ cell, g cell ^ 2) + (∑ cell, h cell ^ 2) +
        2 * ((∑ cell, f cell * g cell) + (∑ cell, g cell * h cell) + ∑ cell, h cell * f cell) := by
  calc
    _ = ∑ cell, (f cell ^ 2 + g cell ^ 2 + h cell ^ 2 +
        2 * (f cell * g cell + g cell * h cell + h cell * f cell)) := by
      apply sum_congr rfl
      intro cell _
      ring
    _ = _ := by simp only [sum_add_distrib, mul_sum, mul_add]

/-- Compatible edge curl plus cell backward divergence equals the complete
forward face-gradient norm. No divergence-free premise is imposed. -/
theorem hodge_identity (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    gradientNorm grid admitted c u = curlNorm grid admitted c u + divergenceNorm grid admitted c u := by
  have diagonalX := difference_norm grid admitted c 0 (faceValue grid admitted u 0)
  have diagonalY := difference_norm grid admitted c 1 (faceValue grid admitted u 1)
  have diagonalZ := difference_norm grid admitted c 2 (faceValue grid admitted u 2)
  have crossX := mixed_product grid admitted c 1 2 (faceValue grid admitted u 2) (faceValue grid admitted u 1)
  have crossY := mixed_product grid admitted c 2 0 (faceValue grid admitted u 0) (faceValue grid admitted u 2)
  have crossZ := mixed_product grid admitted c 0 1 (faceValue grid admitted u 1) (faceValue grid admitted u 0)
  have curlX (cell) : curl grid admitted c u 0 cell =
      forward grid admitted c 1 (faceValue grid admitted u 2) cell -
        forward grid admitted c 2 (faceValue grid admitted u 1) cell := rfl
  have curlY (cell) : curl grid admitted c u 1 cell =
      forward grid admitted c 2 (faceValue grid admitted u 0) cell -
        forward grid admitted c 0 (faceValue grid admitted u 2) cell := rfl
  have curlZ (cell) : curl grid admitted c u 2 cell =
      forward grid admitted c 0 (faceValue grid admitted u 1) cell -
        forward grid admitted c 1 (faceValue grid admitted u 0) cell := rfl
  simp only [gradientNorm, curlNorm, divergenceNorm, Fin.sum_univ_three]
  simp_rw [curlX, curlY, curlZ, divergence_backward]
  rw [square_sub_sum, square_sub_sum, square_sub_sum, square_three_sum]
  linarith

def enstrophy (c : Axis3 → ℝ≥0) (volume : ℝ) (u : Faces grid → ℝ) : ℝ :=
  volume / 2 * curlNorm grid admitted c u

theorem volume_hodge (c : Axis3 → ℝ≥0) (volume : ℝ) (u : Faces grid → ℝ) :
    volume * gradientNorm grid admitted c u =
      2 * enstrophy grid admitted c volume u + volume * divergenceNorm grid admitted c u := by
  rw [hodge_identity]
  unfold enstrophy
  ring

/-- Nominal exact rates, with the same inverse spacings squared. Native stored
rates may be rounded independently and are not identified by this definition. -/
def nominalRates (c : Axis3 → ℝ≥0) (viscosity : ℝ≥0) : Axis3 → ℝ≥0 :=
  fun direction => viscosity * c direction ^ 2

theorem nominal_viscous_loss (c : Axis3 → ℝ≥0) (viscosity : ℝ≥0) (u : Faces grid → ℝ) :
    (Viscosity.model grid admitted (nominalRates c viscosity)).dissipation u =
      (viscosity : ℝ) * gradientNorm grid admitted c u := by
  rw [Viscosity.dissipation_components]
  simp_rw [Stencils.face_sum grid admitted]
  simp only [FaceTable.axis, FaceTable.head, FaceTable.tail, decode_encode, nominalRates,
    NNReal.coe_mul, NNReal.coe_pow, gradientNorm, forward, faceValue, shift, mul_sum]
  apply sum_congr rfl
  intro component _
  apply sum_congr rfl
  intro direction _
  apply sum_congr rfl
  intro cell _
  ring

theorem viscous_enstrophy (c : Axis3 → ℝ≥0) (viscosity : ℝ≥0) (volume : ℝ) (u : Faces grid → ℝ) :
    volume * (Viscosity.model grid admitted (nominalRates c viscosity)).dissipation u =
      (viscosity : ℝ) * (2 * enstrophy grid admitted c volume u + volume * divergenceNorm grid admitted c u) := by
  rw [nominal_viscous_loss, ← volume_hodge]
  ring

theorem viscous_rate_quotient (c : Axis3 → ℝ≥0) (viscosity : ℝ≥0) (positive : 0 < (viscosity : ℝ))
    (volume : ℝ) (u : Faces grid → ℝ) :
    (volume * (Viscosity.model grid admitted (nominalRates c viscosity)).dissipation u) / (viscosity : ℝ) =
      2 * enstrophy grid admitted c volume u + volume * divergenceNorm grid admitted c u := by
  rw [viscous_enstrophy]
  field_simp [positive.ne']

end
end Navier.Grid3.PeriodicCurlHodge

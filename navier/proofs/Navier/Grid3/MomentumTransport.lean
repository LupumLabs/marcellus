import Navier.Grid3.Translations
import Navier.Grid3.Stencils

/-! Exact donor-cell momentum transport on the actual admitted Layout3 topology.
The shared flux is an exact-real definition, not a newly extracted Rust call.
Inverse spacings and the common volume remain explicit inputs. -/

namespace Navier.Grid3.MomentumTransport

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open FaceTable
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

variable (grid : Layout3) (admitted : AdmittedIntegerLayout grid)

def shift (direction : Fin 3) (forward : Bool) (cell : Cells grid) : Cells grid :=
  neighbor grid admitted (axisOf direction) forward cell

def faceValue (u : Faces grid → ℝ) (component : Fin 3) (cell : Cells grid) : ℝ :=
  u (FaceTable.encode grid admitted (component, cell))

theorem shift_source (direction : Fin 3) (forward : Bool) (cell : Cells grid) :
    Layout3.neighbor grid (wordOfFin grid.cells cell) (axisOf direction) forward =
      ok (some (wordOfFin grid.cells (shift grid admitted direction forward cell))) :=
  neighbor_source grid admitted (axisOf direction) forward cell

theorem faceValue_source (component : Fin 3) (cell : Cells grid) :
    Layout3.face_index grid (wordOfFin grid.cells cell) (axisOf component) =
      ok (some (wordOfFin grid.faces (FaceTable.encode grid admitted (component, cell)))) := by
  simpa only [FaceTable.axis, FaceTable.tail, decode_encode] using
    face_index_source grid admitted (FaceTable.encode grid admitted (component, cell))

@[simp] theorem shift_forward_backward (direction : Fin 3) (cell : Cells grid) :
    shift grid admitted direction true (shift grid admitted direction false cell) = cell :=
  neighbor_reverse grid admitted (axisOf direction) false cell

@[simp] theorem shift_backward_forward (direction : Fin 3) (cell : Cells grid) :
    shift grid admitted direction false (shift grid admitted direction true cell) = cell :=
  neighbor_reverse grid admitted (axisOf direction) true cell

theorem shift_commute (first : Fin 3) (forward : Bool) (second : Fin 3) (otherForward : Bool)
    (cell : Cells grid) :
    shift grid admitted first forward (shift grid admitted second otherForward cell) =
      shift grid admitted second otherForward (shift grid admitted first forward cell) :=
  Translations.neighbor_commute grid admitted (axisOf first) forward (axisOf second) otherForward cell

theorem shift_sum (direction : Fin 3) (forward : Bool) (f : Cells grid → ℝ) :
    (∑ cell, f (shift grid admitted direction forward cell)) = ∑ cell, f cell :=
  Stencils.neighbor_sum grid admitted (axisOf direction) forward f

/-- One oriented flux per beta boundary, reused with the opposite sign by its neighbor. -/
def fluxDivergence (inverseSpacing : Axis3 → ℝ≥0) (fluxes : Fin 3 → Cells grid → ℝ)
    (cell : Cells grid) : ℝ :=
  ∑ direction : Fin 3, (inverseSpacing (axisOf direction) : ℝ) *
    (fluxes direction cell - fluxes direction (shift grid admitted direction false cell))

def speed (u : Faces grid → ℝ) (component direction : Fin 3) (cell : Cells grid) : ℝ :=
  (faceValue grid admitted u direction cell +
    faceValue grid admitted u direction (shift grid admitted component true cell)) / 2

def donor (a left right : ℝ) : ℝ := a * if 0 ≤ a then left else right

def flux (u : Faces grid → ℝ) (component direction : Fin 3) (cell : Cells grid) : ℝ :=
  donor (speed grid admitted u component direction cell)
    (faceValue grid admitted u component cell)
    (faceValue grid admitted u component (shift grid admitted direction true cell))

def convection (inverseSpacing : Axis3 → ℝ≥0) (u : Faces grid → ℝ)
    (component : Fin 3) : Cells grid → ℝ :=
  fluxDivergence grid admitted inverseSpacing (flux grid admitted u component)

def dualDivergence (inverseSpacing : Axis3 → ℝ≥0) (u : Faces grid → ℝ)
    (component : Fin 3) : Cells grid → ℝ :=
  fluxDivergence grid admitted inverseSpacing (speed grid admitted u component)

def divergence (inverseSpacing : Axis3 → ℝ≥0) (u : Faces grid → ℝ) : Cells grid → ℝ :=
  (FaceTable.model grid admitted inverseSpacing).divergence u

theorem divergence_apply (inverseSpacing : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (cell : Cells grid) :
    divergence grid admitted inverseSpacing u cell =
      ∑ direction : Fin 3, (inverseSpacing (axisOf direction) : ℝ) *
        (faceValue grid admitted u direction cell -
          faceValue grid admitted u direction (shift grid admitted direction false cell)) :=
  Stencils.divergence_stencil grid admitted inverseSpacing u cell

/-- The dual divergence is derived from the actual MAC divergence and commuting source shifts. -/
theorem dual_divergence (inverseSpacing : Axis3 → ℝ≥0) (u : Faces grid → ℝ)
    (component : Fin 3) (cell : Cells grid) :
    dualDivergence grid admitted inverseSpacing u component cell =
      (divergence grid admitted inverseSpacing u cell +
        divergence grid admitted inverseSpacing u (shift grid admitted component true cell)) / 2 := by
  rw [divergence_apply, divergence_apply, ← sum_add_distrib, sum_div]
  unfold dualDivergence fluxDivergence speed
  apply sum_congr rfl
  intro direction _
  rw [shift_commute grid admitted component true direction false cell]
  ring

theorem dual_divergence_zero (inverseSpacing : Axis3 → ℝ≥0) (u : Faces grid → ℝ)
    (closed : ∀ cell, divergence grid admitted inverseSpacing u cell = 0) (component : Fin 3) :
    dualDivergence grid admitted inverseSpacing u component = 0 := by
  funext cell
  simp only [dual_divergence, closed, add_zero, zero_div, Pi.zero_apply]

theorem flux_total (inverseSpacing : Axis3 → ℝ≥0) (fluxes : Fin 3 → Cells grid → ℝ) :
    ∑ cell, fluxDivergence grid admitted inverseSpacing fluxes cell = 0 := by
  unfold fluxDivergence
  rw [sum_comm]
  apply sum_eq_zero
  intro direction _
  rw [← mul_sum, sum_sub_distrib, shift_sum, sub_self, mul_zero]

theorem momentum_cancellation (inverseSpacing : Axis3 → ℝ≥0) (u : Faces grid → ℝ)
    (component : Fin 3) : ∑ cell, convection grid admitted inverseSpacing u component cell = 0 :=
  flux_total grid admitted inverseSpacing (flux grid admitted u component)

theorem summation_by_parts (direction : Fin 3) (q f : Cells grid → ℝ) :
    (∑ cell, q cell * (f cell - f (shift grid admitted direction false cell))) =
      ∑ cell, (q cell - q (shift grid admitted direction true cell)) * f cell := by
  have incoming : (∑ cell, q cell * f (shift grid admitted direction false cell)) =
      ∑ cell, q (shift grid admitted direction true cell) * f cell := by
    simpa only [shift_forward_backward] using
      shift_sum grid admitted direction false (fun cell => q (shift grid admitted direction true cell) * f cell)
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [incoming]

theorem flux_pairing (inverseSpacing : Axis3 → ℝ≥0) (q : Cells grid → ℝ)
    (fluxes : Fin 3 → Cells grid → ℝ) :
    (∑ cell, q cell * fluxDivergence grid admitted inverseSpacing fluxes cell) =
      ∑ direction : Fin 3, (inverseSpacing (axisOf direction) : ℝ) *
        ∑ cell, (q cell - q (shift grid admitted direction true cell)) * fluxes direction cell := by
  simp only [fluxDivergence, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro direction _
  calc
    _ = (inverseSpacing (axisOf direction) : ℝ) *
        ∑ cell, q cell * (fluxes direction cell - fluxes direction (shift grid admitted direction false cell)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro cell _
      ring
    _ = _ := by rw [summation_by_parts, mul_sum]

/-- The local identity includes signed central work; donor dissipation alone is incomplete. -/
theorem donor_identity (a left right : ℝ) :
    2 * ((left - right) * donor a left right) =
      |a| * (right - left) ^ 2 + (left ^ 2 - right ^ 2) * a := by
  by_cases nonnegative : 0 ≤ a
  · simp only [donor, if_pos nonnegative, abs_of_nonneg nonnegative]
    ring
  · simp only [donor, if_neg nonnegative, abs_of_neg (lt_of_not_ge nonnegative)]
    ring

def jumpLoss (inverseSpacing : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (component : Fin 3) : ℝ :=
  ∑ direction : Fin 3, (inverseSpacing (axisOf direction) : ℝ) * ∑ cell,
    |speed grid admitted u component direction cell| *
      (faceValue grid admitted u component (shift grid admitted direction true cell) -
        faceValue grid admitted u component cell) ^ 2

def divergenceWork (inverseSpacing : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (component : Fin 3) : ℝ :=
  ∑ cell, faceValue grid admitted u component cell ^ 2 *
    dualDivergence grid admitted inverseSpacing u component cell

theorem jumpLoss_nonnegative (inverseSpacing : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (component : Fin 3) :
    0 ≤ jumpLoss grid admitted inverseSpacing u component := by
  apply sum_nonneg
  intro direction _
  exact mul_nonneg (inverseSpacing (axisOf direction)).property
    (sum_nonneg fun cell _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))

theorem component_energy_work (inverseSpacing : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (component : Fin 3) :
    2 * (∑ cell, faceValue grid admitted u component cell *
      convection grid admitted inverseSpacing u component cell) =
        jumpLoss grid admitted inverseSpacing u component + divergenceWork grid admitted inverseSpacing u component := by
  rw [convection, flux_pairing]
  unfold divergenceWork dualDivergence
  rw [flux_pairing]
  unfold jumpLoss
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro direction _
  rw [← mul_add, ← sum_add_distrib]
  calc
    _ = (inverseSpacing (axisOf direction) : ℝ) *
        ∑ cell, 2 * ((faceValue grid admitted u component cell -
          faceValue grid admitted u component (shift grid admitted direction true cell)) *
          flux grid admitted u component direction cell) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro cell _
      ring
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro cell _
      exact donor_identity _ _ _

def transport (inverseSpacing : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (face : Faces grid) : ℝ :=
  convection grid admitted inverseSpacing u (FaceTable.decode grid admitted face).1
    (FaceTable.decode grid admitted face).2

@[simp] theorem transport_encode (inverseSpacing : Axis3 → ℝ≥0) (u : Faces grid → ℝ)
    (component : Fin 3) (cell : Cells grid) :
    transport grid admitted inverseSpacing u (FaceTable.encode grid admitted (component, cell)) =
      convection grid admitted inverseSpacing u component cell := by
  simp only [transport, decode_encode]

def predictor (inverseSpacing : Axis3 → ℝ≥0) (dt : ℝ) (u : Faces grid → ℝ) : Faces grid → ℝ :=
  fun face => u face - dt * transport grid admitted inverseSpacing u face

theorem predictor_momentum (inverseSpacing : Axis3 → ℝ≥0) (dt : ℝ) (u : Faces grid → ℝ)
    (component : Fin 3) :
    (∑ cell, faceValue grid admitted (predictor grid admitted inverseSpacing dt u) component cell) =
      ∑ cell, faceValue grid admitted u component cell := by
  simp only [faceValue, predictor, transport_encode, sum_sub_distrib, ← mul_sum, momentum_cancellation,
    mul_zero, sub_zero]

theorem energy_work (inverseSpacing : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    2 * (∑ face, u face * transport grid admitted inverseSpacing u face) =
      ∑ component : Fin 3, (jumpLoss grid admitted inverseSpacing u component +
        divergenceWork grid admitted inverseSpacing u component) := by
  rw [Stencils.face_sum grid admitted, mul_sum]
  apply sum_congr rfl
  intro component _
  simpa only [faceValue, transport_encode] using component_energy_work grid admitted inverseSpacing u component

def energy (volume : ℝ) (u : Faces grid → ℝ) : ℝ := volume / 2 * ∑ face, u face ^ 2

/-- Exact forward Euler retains its positive dt-squared remainder; no CFL conclusion is assumed. -/
theorem predictor_energy (inverseSpacing : Axis3 → ℝ≥0) (volume dt : ℝ) (u : Faces grid → ℝ) :
    energy grid volume (predictor grid admitted inverseSpacing dt u) =
      energy grid volume u - dt * volume / 2 *
        (∑ component : Fin 3, (jumpLoss grid admitted inverseSpacing u component +
          divergenceWork grid admitted inverseSpacing u component)) +
        dt ^ 2 * volume / 2 * ∑ face, transport grid admitted inverseSpacing u face ^ 2 := by
  have expansion : (∑ face, predictor grid admitted inverseSpacing dt u face ^ 2) =
      (∑ face, u face ^ 2) - 2 * dt * (∑ face, u face * transport grid admitted inverseSpacing u face) +
        dt ^ 2 * ∑ face, transport grid admitted inverseSpacing u face ^ 2 := by
    simp only [predictor, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro face _
    ring
  unfold energy
  rw [expansion, ← energy_work]
  ring

theorem divergence_free_work_nonnegative (inverseSpacing : Axis3 → ℝ≥0) (u : Faces grid → ℝ)
    (closed : ∀ cell, divergence grid admitted inverseSpacing u cell = 0) :
    0 ≤ ∑ face, u face * transport grid admitted inverseSpacing u face := by
  have identity := energy_work grid admitted inverseSpacing u
  have zero : ∀ component, divergenceWork grid admitted inverseSpacing u component = 0 := by
    intro component
    simp only [divergenceWork, dual_divergence_zero grid admitted inverseSpacing u closed,
      Pi.zero_apply, mul_zero, sum_const_zero]
  simp only [zero, add_zero] at identity
  have nonnegative : 0 ≤ ∑ component : Fin 3, jumpLoss grid admitted inverseSpacing u component :=
    sum_nonneg (fun component _ => jumpLoss_nonnegative grid admitted inverseSpacing u component)
  linarith

def constant (values : Fin 3 → ℝ) : Faces grid → ℝ :=
  fun face => values (FaceTable.decode grid admitted face).1

@[simp] theorem faceValue_constant (values : Fin 3 → ℝ) (component : Fin 3) (cell : Cells grid) :
    faceValue grid admitted (constant grid admitted values) component cell = values component := by
  simp only [faceValue, constant, decode_encode]

theorem constant_convection (inverseSpacing : Axis3 → ℝ≥0) (values : Fin 3 → ℝ) (component : Fin 3) :
    convection grid admitted inverseSpacing (constant grid admitted values) component = 0 := by
  funext cell
  simp only [convection, fluxDivergence, flux, speed, faceValue_constant, donor, sub_self, mul_zero,
    sum_const_zero, Pi.zero_apply]

theorem constant_divergence (inverseSpacing : Axis3 → ℝ≥0) (values : Fin 3 → ℝ) :
    divergence grid admitted inverseSpacing (constant grid admitted values) = 0 := by
  funext cell
  simp only [divergence_apply, faceValue_constant, sub_self, mul_zero, sum_const_zero, Pi.zero_apply]

end
end Navier.Grid3.MomentumTransport

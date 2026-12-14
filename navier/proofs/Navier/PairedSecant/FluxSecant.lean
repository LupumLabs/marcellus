import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The ideal secant compares the actual incoming primitives before rounding. -/

namespace Navier.PairedSecant.FluxSecant

noncomputable section

structure Face where
  position : ℝ
  leftWidth : ℝ
  rightWidth : ℝ
  position_nonneg : 0 ≤ position
  position_le_one : position ≤ 1
  leftWidth_pos : 0 < leftWidth
  rightWidth_pos : 0 < rightWidth

structure Stencil where
  left : ℝ
  center : ℝ
  right : ℝ

def shape (x : ℝ) : ℝ := x * (1 - x) / 2

theorem shape_nonneg (face : Face) : 0 ≤ shape face.position :=
  div_nonneg (mul_nonneg face.position_nonneg (sub_nonneg.mpr face.position_le_one)) (by norm_num)

theorem shape_le (x : ℝ) : shape x ≤ 1 / 8 := by
  unfold shape
  nlinarith [sq_nonneg (x - 1 / 2)]

def leftDensity (face : Face) (z : Stencil) : ℝ := (z.center - z.left) / face.leftWidth

def rightDensity (face : Face) (z : Stencil) : ℝ := (z.right - z.center) / face.rightWidth

def numericalFlux (x nonlinearity left right : ℝ) : ℝ :=
  shape x * (1 + nonlinearity * ((left - 1) ^ 2 + (right - 1) ^ 2) / 2) -
    nonlinearity * (right - left) / 4

def flux (face : Face) (nonlinearity : ℝ) (z : Stencil) : ℝ :=
  numericalFlux face.position nonlinearity (leftDensity face z) (rightDensity face z)

/-- Average of the two incoming density deviations from one. -/
def meanDeviation (left right : ℝ) : ℝ := ((left - 1) + (right - 1)) / 2

def leftWeight (face : Face) (nonlinearity elapsed : ℝ) (rounded ideal : Stencil) : ℝ :=
  elapsed / face.leftWidth * nonlinearity *
    (1 / 4 + shape face.position * meanDeviation (leftDensity face rounded) (leftDensity face ideal))

def rightWeight (face : Face) (nonlinearity elapsed : ℝ) (rounded ideal : Stencil) : ℝ :=
  elapsed / face.rightWidth * nonlinearity *
    (1 / 4 - shape face.position * meanDeviation (rightDensity face rounded) (rightDensity face ideal))

def rowValue (leftWeight rightWeight : ℝ) (v : Stencil) : ℝ :=
  leftWeight * v.left + (1 - leftWeight - rightWeight) * v.center + rightWeight * v.right

def normalizedDifference (h : ℝ) (rounded ideal : Stencil) : Stencil :=
  ⟨(rounded.left - ideal.left) / h, (rounded.center - ideal.center) / h,
    (rounded.right - ideal.right) / h⟩

/-- The density tube needed for convexity of the ideal secant. -/
def InTube (face : Face) (z : Stencil) : Prop :=
  |leftDensity face z - 1| ≤ 2 ∧ |rightDensity face z - 1| ≤ 2

private theorem meanDeviation_abs_le {u v : ℝ} (hu : |u - 1| ≤ 2) (hv : |v - 1| ≤ 2) :
    |meanDeviation u v| ≤ 2 := by
  rcases abs_le.mp hu with ⟨hu₁, hu₂⟩
  rcases abs_le.mp hv with ⟨hv₁, hv₂⟩
  apply abs_le.mpr
  unfold meanDeviation
  constructor <;> linarith

private theorem shape_mul_abs_le (face : Face) {m : ℝ} (hm : |m| ≤ 2) :
    |shape face.position * m| ≤ 1 / 4 := by
  rw [abs_mul, abs_of_nonneg (shape_nonneg face)]
  exact (mul_le_mul (shape_le face.position) hm (abs_nonneg m) (by norm_num)).trans (by norm_num)

/-- The registered width bound gives convex weights even at unequal cells. -/
theorem weights_nonneg (face : Face) {nonlinearity elapsed h : ℝ} {rounded ideal : Stencil}
    (nonlinearity_nonneg : 0 ≤ nonlinearity) (nonlinearity_le : nonlinearity ≤ 1 / 20)
    (elapsed_nonneg : 0 ≤ elapsed) (elapsed_le : elapsed ≤ h)
    (left_width : 2 * h / 3 ≤ face.leftWidth) (right_width : 2 * h / 3 ≤ face.rightWidth)
    (rounded_tube : InTube face rounded) (ideal_tube : InTube face ideal) :
    let left := leftWeight face nonlinearity elapsed rounded ideal
    let right := rightWeight face nonlinearity elapsed rounded ideal
    0 ≤ left ∧ 0 ≤ right ∧ 0 ≤ 1 - left - right := by
  have left_mean := shape_mul_abs_le face (meanDeviation_abs_le rounded_tube.1 ideal_tube.1)
  have right_mean := shape_mul_abs_le face (meanDeviation_abs_le rounded_tube.2 ideal_tube.2)
  have weight_bound (width term : ℝ) (width_pos : 0 < width) (width_le : 2 * h / 3 ≤ width)
      (term_nonneg : 0 ≤ term) (term_le : term ≤ 1 / 2) :
      0 ≤ elapsed / width * nonlinearity * term ∧ elapsed / width * nonlinearity * term ≤ 3 / 80 := by
    have ratio_nonneg := div_nonneg elapsed_nonneg width_pos.le
    have ratio_le : elapsed / width ≤ 3 / 2 := (div_le_iff₀ width_pos).2 (by linarith)
    refine ⟨mul_nonneg (mul_nonneg ratio_nonneg nonlinearity_nonneg) term_nonneg, ?_⟩
    exact (mul_le_mul (mul_le_mul ratio_le nonlinearity_le nonlinearity_nonneg (by norm_num))
      term_le term_nonneg (by norm_num)).trans (by norm_num)
  rw [abs_le] at left_mean right_mean
  have hleft := weight_bound face.leftWidth
    (1 / 4 + shape face.position * meanDeviation (leftDensity face rounded) (leftDensity face ideal))
    face.leftWidth_pos left_width (by linarith [left_mean.1])
    (by linarith [left_mean.2])
  have hright := weight_bound face.rightWidth
    (1 / 4 - shape face.position * meanDeviation (rightDensity face rounded) (rightDensity face ideal))
    face.rightWidth_pos right_width (by linarith [right_mean.2])
    (by linarith [right_mean.1])
  dsimp only [leftWeight, rightWeight]
  exact ⟨hleft.1, hright.1, by linarith [hleft.2, hright.2]⟩

/-- Inject the defect of the rounded incoming flux after the ideal secant row. -/
theorem normalized_step (face : Face) (nonlinearity elapsed : ℝ) {h : ℝ} (h_ne : h ≠ 0)
    (rounded ideal : Stencil) (sharedFlux : ℝ) :
    ((rounded.center - elapsed * sharedFlux) - (ideal.center - elapsed * flux face nonlinearity ideal)) / h =
      rowValue (leftWeight face nonlinearity elapsed rounded ideal)
        (rightWeight face nonlinearity elapsed rounded ideal) (normalizedDifference h rounded ideal) -
      elapsed * (sharedFlux - flux face nonlinearity rounded) / h := by
  unfold rowValue leftWeight rightWeight normalizedDifference flux numericalFlux leftDensity rightDensity
    meanDeviation
  dsimp only
  field_simp [h_ne, face.leftWidth_pos.ne', face.rightWidth_pos.ne']
  ring

/-- Full and partial evolution use the same frozen flux. -/
theorem normalized_step_with_residual (face : Face) (nonlinearity elapsed : ℝ) {h : ℝ} (h_ne : h ≠ 0)
    (rounded ideal : Stencil) (quantum residual : ℝ) :
    ((rounded.center - elapsed * (flux face nonlinearity rounded + quantum * residual)) -
      (ideal.center - elapsed * flux face nonlinearity ideal)) / h =
      rowValue (leftWeight face nonlinearity elapsed rounded ideal)
        (rightWeight face nonlinearity elapsed rounded ideal) (normalizedDifference h rounded ideal) -
      elapsed * (quantum / h) * residual := by
  rw [normalized_step face nonlinearity elapsed h_ne rounded ideal]
  ring

end

end Navier.PairedSecant.FluxSecant

/-- info: 'Navier.PairedSecant.FluxSecant.normalized_step_with_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSecant.FluxSecant.normalized_step_with_residual

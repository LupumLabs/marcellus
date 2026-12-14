import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.CornerArithmetic.Geometry

/-! Exact squared-gradient, cross, and residual energies on the rational triangle grid. -/

open scoped BigOperators

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.CornerArithmetic

def squareNorm (u : ℚ × ℚ) : ℚ := u.1 ^ 2 + u.2 ^ 2

theorem squareNorm_nonneg (u : ℚ × ℚ) : 0 ≤ squareNorm u :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

def dot (u v : ℚ × ℚ) : ℚ := u.1 * v.1 + u.2 * v.2

/-- The stream convention sends `(∂ₛχ, ∂ₜχ)` to `(∂ₜχ, -∂ₛχ)`. -/
def rotate (u : ℚ × ℚ) : ℚ × ℚ := (u.2, -u.1)

@[simp] theorem squareNorm_rotate (u : ℚ × ℚ) : squareNorm (rotate u) = squareNorm u := by
  unfold squareNorm rotate
  ring

/-- Dotting the rotated gradient with the rotated directed edge gives its nodal difference. -/
theorem Affine.rotated_edge_flux (f : Affine) (z w : ℚ × ℚ) :
    dot (rotate f.gradient) (w.2 - z.2, -(w.1 - z.1)) = f.eval w - f.eval z := by
  unfold dot rotate eval
  ring

/-- Oppositely directed copies of an edge cancel when both endpoint values agree. -/
theorem Affine.opposite_edge_fluxes_cancel (f g : Affine) (z w z' w' : ℚ × ℚ)
    (hz : f.eval z = g.eval z') (hw : f.eval w = g.eval w') :
    dot (rotate f.gradient) (w.2 - z.2, -(w.1 - z.1)) +
      dot (rotate g.gradient) (z'.2 - w'.2, -(z'.1 - w'.1)) = 0 := by
  rw [f.rotated_edge_flux, g.rotated_edge_flux, hz, hw]
  ring

namespace Triangle

def gradientEnergy (t : Triangle) (s : Sides) (u : CellNodes ℚ) : ℚ :=
  t.area s * squareNorm (t.gradient s u)

theorem gradientEnergy_eq (t : Triangle) (s : Sides) (u : CellNodes ℚ) :
    t.gradientEnergy s u =
      s.height / (2 * s.width) * (t.differences u).1 ^ 2 +
        s.width / (2 * s.height) * (t.differences u).2 ^ 2 := by
  simp only [gradientEnergy, area_eq, squareNorm, gradient]
  field_simp [s.width_pos.ne', s.height_pos.ne']

def rotatedCross (t : Triangle) (s : Sides) (χ ψ : CellNodes ℚ) : ℚ :=
  t.area s * dot (rotate (t.gradient s χ)) (t.gradient s ψ)

/-- The side widths cancel in the cross term. Its sign comes from `rotate`. -/
theorem rotatedCross_eq (t : Triangle) (s : Sides) (χ ψ : CellNodes ℚ) :
    t.rotatedCross s χ ψ =
      ((t.differences χ).2 * (t.differences ψ).1 -
        (t.differences χ).1 * (t.differences ψ).2) / 2 := by
  simp only [rotatedCross, area_eq, dot, rotate, gradient]
  field_simp [s.width_pos.ne', s.height_pos.ne']
  ring

/-- Only the stream field is extended by zero outside the selected cells. -/
def residualEnergy (t : Triangle) (s : Sides) (inQ : Bool) (χ ψ : CellNodes ℚ) : ℚ :=
  let f := if inQ then rotate (t.gradient s χ) else (0, 0)
  let g := t.gradient s ψ
  t.area s * squareNorm (f.1 - g.1, f.2 - g.2)

theorem residualEnergy_nonneg (t : Triangle) (s : Sides) (inQ : Bool)
    (χ ψ : CellNodes ℚ) : 0 ≤ t.residualEnergy s inQ χ ψ :=
  mul_nonneg (t.area_pos s).le (squareNorm_nonneg _)

@[simp] theorem residualEnergy_outside (t : Triangle) (s : Sides) (χ ψ : CellNodes ℚ) :
    t.residualEnergy s false χ ψ = t.gradientEnergy s ψ := by
  simp [residualEnergy, gradientEnergy, squareNorm]

theorem residualEnergy_inside (t : Triangle) (s : Sides) (χ ψ : CellNodes ℚ) :
    t.residualEnergy s true χ ψ =
      t.gradientEnergy s χ + t.gradientEnergy s ψ - 2 * t.rotatedCross s χ ψ := by
  simp only [residualEnergy, if_true, gradientEnergy, rotatedCross, rotate, squareNorm, dot]
  ring

end Triangle

namespace Sides

def rectangleEnergy (s : Sides) (u : CellNodes ℚ) : ℚ :=
  Triangle.lower.gradientEnergy s u + Triangle.upper.gradientEnergy s u

def rectangleCross (s : Sides) (χ ψ : CellNodes ℚ) : ℚ :=
  Triangle.lower.rotatedCross s χ ψ + Triangle.upper.rotatedCross s χ ψ

def rectangleResidual (s : Sides) (inQ : Bool) (χ ψ : CellNodes ℚ) : ℚ :=
  Triangle.lower.residualEnergy s inQ χ ψ + Triangle.upper.residualEnergy s inQ χ ψ

@[simp] theorem rectangleResidual_outside (s : Sides) (χ ψ : CellNodes ℚ) :
    s.rectangleResidual false χ ψ = s.rectangleEnergy ψ := by
  simp [rectangleResidual, rectangleEnergy]

theorem rectangleResidual_inside (s : Sides) (χ ψ : CellNodes ℚ) :
    s.rectangleResidual true χ ψ =
      s.rectangleEnergy χ + s.rectangleEnergy ψ - 2 * s.rectangleCross χ ψ := by
  simp only [rectangleResidual, rectangleEnergy, rectangleCross, Triangle.residualEnergy_inside]
  ring

end Sides

namespace Grid

variable {nx ny : ℕ} (grid : Grid nx ny)

def fieldEnergy (inQ : Cell nx ny → Bool) (χ : NodalValues ℚ nx ny) : ℚ :=
  ∑ c, if inQ c then (grid.sides c).rectangleEnergy (cellNodes χ c) else 0

def comparisonEnergy (ψ : NodalValues ℚ nx ny) : ℚ :=
  ∑ c, (grid.sides c).rectangleEnergy (cellNodes ψ c)

def crossEnergy (inQ : Cell nx ny → Bool) (χ ψ : NodalValues ℚ nx ny) : ℚ :=
  ∑ c, if inQ c then (grid.sides c).rectangleCross (cellNodes χ c) (cellNodes ψ c) else 0

def residualEnergy (inQ : Cell nx ny → Bool) (χ ψ : NodalValues ℚ nx ny) : ℚ :=
  ∑ c, (grid.sides c).rectangleResidual (inQ c) (cellNodes χ c) (cellNodes ψ c)

def insideResidualEnergy (inQ : Cell nx ny → Bool) (χ ψ : NodalValues ℚ nx ny) : ℚ :=
  ∑ c, if inQ c then (grid.sides c).rectangleResidual true (cellNodes χ c) (cellNodes ψ c)
    else 0

def outsideComparisonEnergy (inQ : Cell nx ny → Bool) (ψ : NodalValues ℚ nx ny) : ℚ :=
  ∑ c, if inQ c then 0 else (grid.sides c).rectangleEnergy (cellNodes ψ c)

theorem residualEnergy_nonneg (inQ : Cell nx ny → Bool) (χ ψ : NodalValues ℚ nx ny) :
    0 ≤ grid.residualEnergy inQ χ ψ :=
  Finset.sum_nonneg fun _ _ => add_nonneg (Triangle.lower.residualEnergy_nonneg _ _ _ _)
    (Triangle.upper.residualEnergy_nonneg _ _ _ _)

/-- Summing the local squared residuals charges the comparison gradient on the whole grid. -/
theorem residualEnergy_eq (inQ : Cell nx ny → Bool) (χ ψ : NodalValues ℚ nx ny) :
    grid.residualEnergy inQ χ ψ =
      grid.fieldEnergy inQ χ + grid.comparisonEnergy ψ - 2 * grid.crossEnergy inQ χ ψ := by
  simp only [residualEnergy, fieldEnergy, comparisonEnergy, crossEnergy, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases inQ c <;> simp [Sides.rectangleResidual_inside]

theorem residualEnergy_eq_inside_add_outside (inQ : Cell nx ny → Bool)
    (χ ψ : NodalValues ℚ nx ny) :
    grid.residualEnergy inQ χ ψ =
      grid.insideResidualEnergy inQ χ ψ + grid.outsideComparisonEnergy inQ ψ := by
  simp only [residualEnergy, insideResidualEnergy, outsideComparisonEnergy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases inQ c <;> simp

end Grid

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.CornerArithmetic

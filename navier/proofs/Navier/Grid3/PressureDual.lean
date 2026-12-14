import Navier.Grid3.PressureEstimate

/-! Signed pressure observation on the admitted periodic grid. The observer
uses the exact cell mean. A dual field can be approximate, with its defect
measured against the same positive pressure operator as the residual. -/

namespace Navier.Grid3.PressureDual

open Finset
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open FaceTable PressureEstimate
open Navier.Semantics.PressureBounds Navier.Semantics.TransientStokes
open scoped NNReal

set_option autoImplicit false

noncomputable section

variable {grid : Layout3} (admitted : AdmittedIntegerLayout grid)

/-- The signed patch pairing after exact removal of the cell mean. -/
def observe (row pressure : Cells grid → ℝ) : ℝ := dot row (centered pressure)

include admitted in
theorem observe_add_constant (row pressure : Cells grid → ℝ) (gauge : ℝ) :
    observe row (fun cell => pressure cell + gauge) = observe row pressure := by
  have nonzero : (grid.cells.val : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (cells_positive grid admitted))
  have shift : centered (fun cell => pressure cell + gauge) = centered pressure := by
    funext cell
    simp only [centered, mean, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, add_div]
    field_simp
    ring
  simp only [observe, shift]

/-- The defect from representing the centered observation row by `k L dual`,
where `L = -D∇` is the positive FaceTable pressure operator. -/
def dualDefect (c : Axis3 → ℝ≥0) (k : ℝ) (row dual : Cells grid → ℝ) : Cells grid → ℝ :=
  centered row - k • (model grid admitted c).laplacian dual

private theorem centered_sub (p q : Cells grid → ℝ) : centered (p - q) = centered p - centered q := by
  funext i
  simp only [centered, mean, Pi.sub_apply, sum_sub_distrib, sub_div]
  ring

private theorem dot_centered_left (row z : Cells grid → ℝ) (total : ∑ i, z i = 0) :
    dot (centered row) z = dot row z := by
  simp only [dot, centered, sub_mul, sum_sub_distrib, ← mul_sum, total, mul_zero, sub_zero]

private theorem dot_smul_right (row z : Cells grid → ℝ) (k : ℝ) :
    dot row (k • z) = k * dot row z := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

private theorem laplacian_symmetric (c : Axis3 → ℝ≥0) (p q : Cells grid → ℝ) :
    dot p ((model grid admitted c).laplacian q) =
      dot ((model grid admitted c).laplacian p) q := by
  rw [dot_comm ((model grid admitted c).laplacian p) q]
  simp only [dot, Semantics.CartesianProjection.Model.laplacian,
    mul_neg, sum_neg_distrib, (model grid admitted c).pairing, neg_neg]
  apply sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem dualDefect_total (c : Axis3 → ℝ≥0) (k : ℝ) (row dual : Cells grid → ℝ) :
    ∑ i, dualDefect admitted c k row dual i = 0 := by
  simp only [dualDefect, Pi.sub_apply, sum_sub_distrib, centered_total (cells_positive grid admitted),
    Pi.smul_apply, smul_eq_mul, ← mul_sum, Semantics.CartesianProjection.Model.laplacian,
    sum_neg_distrib, (model grid admitted c).divergence_total, neg_zero, mul_zero, sub_zero]

/-- The signed error splits into the dual-residual correction and the remaining
defect applied to the centered pressure difference. The residual has the
candidate-minus-reference sign for the positive pressure operator. -/
theorem correction_identity (c : Axis3 → ℝ≥0) (k : ℝ) (row dual p pRef residual : Cells grid → ℝ)
    (equation : residual = k • (model grid admitted c).laplacian (p - pRef)) :
    observe row p - observe row pRef = dot dual residual +
      dot (dualDefect admitted c k row dual) (centered (p - pRef)) := by
  let z := centered (p - pRef)
  have observed : observe row p - observe row pRef = dot (centered row) z := by
    unfold observe
    rw [← dot_sub, ← centered_sub, dot_centered_left row z
      (centered_total (cells_positive grid admitted) (p - pRef))]
  have leading : dot dual residual = k * dot ((model grid admitted c).laplacian dual) z := by
    rw [equation, ← laplacian_centered (model grid admitted c) (p - pRef), dot_smul_right,
      laplacian_symmetric admitted]
  have remaining : dot (dualDefect admitted c k row dual) z =
      dot (centered row) z - k * dot ((model grid admitted c).laplacian dual) z := by
    rw [dot_comm (dualDefect admitted c k row dual) z, dualDefect, dot_sub, dot_smul_right,
      dot_comm z (centered row), dot_comm z ((model grid admitted c).laplacian dual)]
  rw [observed, leading, remaining]
  ring

/-- The chord gap bounds the squared remainder without introducing a square
root. Both the dual defect and the supplied residual get their own norm. -/
theorem correction_sq (c : Axis3 → ℝ≥0) (positive : PressureKernel.PositiveCoefficients c)
    (k : ℝ) (row dual p pRef residual : Cells grid → ℝ)
    (equation : residual = k • (model grid admitted c).laplacian (p - pRef)) :
    (k * chordGap grid c) ^ 2 * (observe row p - observe row pRef - dot dual residual) ^ 2 ≤
      squareSum (dualDefect admitted c k row dual) * squareSum residual := by
  let defect := dualDefect admitted c k row dual
  let z := centered (p - pRef)
  have cs : dot defect z ^ 2 ≤ squareSum defect * squareSum z :=
    sum_mul_sq_le_sq_mul_sq univ defect z
  have inverse : (k * chordGap grid c) ^ 2 * squareSum z ≤ squareSum residual :=
    scaled_laplacian_inverse_sq (cells_positive grid admitted) (model grid admitted c)
      (chordGap grid c) (chordGap_positive grid admitted c positive)
      (mean_zero_coercivity grid admitted c positive) k (p - pRef) residual equation
  rw [correction_identity admitted c k row dual p pRef residual equation, add_sub_cancel_left]
  change (k * chordGap grid c) ^ 2 * dot defect z ^ 2 ≤ _
  calc
    _ ≤ (k * chordGap grid c) ^ 2 * (squareSum defect * squareSum z) :=
      mul_le_mul_of_nonneg_left cs (sq_nonneg _)
    _ = squareSum defect * ((k * chordGap grid c) ^ 2 * squareSum z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left inverse (squareSum_nonnegative _)

/-- An outward squared threshold certifies the radius around the signed dual
correction. All operands can be supplied by exact finite arithmetic. -/
theorem correction_radius (c : Axis3 → ℝ≥0) (positive : PressureKernel.PositiveCoefficients c)
    {k : ℝ} (scale : 0 < k) (row dual p pRef residual : Cells grid → ℝ)
    (equation : residual = k • (model grid admitted c).laplacian (p - pRef))
    {radius : ℝ} (nonnegative : 0 ≤ radius)
    (margin : squareSum (dualDefect admitted c k row dual) * squareSum residual ≤
      (k * chordGap grid c * radius) ^ 2) :
    |observe row p - observe row pRef - dot dual residual| ≤ radius := by
  have gap : 0 < k * chordGap grid c := mul_pos scale (chordGap_positive grid admitted c positive)
  have square := (correction_sq admitted c positive k row dual p pRef residual equation).trans margin
  have charge : (observe row p - observe row pRef - dot dual residual) ^ 2 ≤ radius ^ 2 :=
    (mul_le_mul_iff_right₀ (sq_pos_of_pos gap)).mp (square.trans_eq (mul_pow _ _ _))
  exact (sq_le_sq.mp charge).trans_eq (abs_of_nonneg nonnegative)

end
end Navier.Grid3.PressureDual

/-- info: 'Navier.Grid3.PressureDual.dualDefect_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.PressureDual.dualDefect_total

/-- info: 'Navier.Grid3.PressureDual.observe_add_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.PressureDual.observe_add_constant

/-- info: 'Navier.Grid3.PressureDual.correction_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.PressureDual.correction_identity

/-- info: 'Navier.Grid3.PressureDual.correction_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.PressureDual.correction_sq

/-- info: 'Navier.Grid3.PressureDual.correction_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.PressureDual.correction_radius

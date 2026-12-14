import Max.Geometry.DiamondStripModelControls
import Max.Geometry.DiamondStripModelThreeQuarters

/-! # Controls for the diamond strip model on `[-3/4, 3/4]`

Each control is an exact statement in doubled coordinates. The tactic `gram_value` of
`Max.DiamondStripModelControls` proves `gram s t = M` for rational `s`, `t` and a literal matrix
`M`; for `s ≤ t` in `[-1, 1]`, `gram s t i j = ⟪jumpField s i, jumpField t j⟫_ℝ` (`realizes`).

`markov_defect`: the defect `G(r, t) - G(r, s) G(s, s)⁻¹ G(s, t)` of the cross Gram at
`(r, s, t) = (-1/2, 0, 1/2)` is `-!![1/512, 1/3072; 1/3072, 1/18432]`, which is not zero
(`markov_defect_ne`). `gram_zero_inv` gives `(gram 0 0)⁻¹ = !![20, 24; 24, 36]`.

`cross01_diagonal_neg` and `tqCross_01_neg` of `Max.SimplexBernsteinDiamondThreeQuarters` are the
controls of the certificate: the quotient `cross01Quotient` is negative at `(19/25, 19/25)`, and
the cross entry `(0, 1)` of the frames `tqFrame` is negative at the pair `(19/25, 761/1000)`.
-/

namespace Max.DiamondStripModelThreeQuartersControls

open SimplexBernsteinDiamond DiamondStripModel
open Matrix hiding gram

set_option autoImplicit false
set_option Elab.async false

private theorem gram_neg_half_half : gram (-1 / 2) (1 / 2) =
    !![33 / 512, -155 / 3072; -155 / 3072, 283 / 6144] := by
  gram_value

private theorem gram_neg_half_zero : gram (-1 / 2) 0 = !![1 / 8, -3 / 32; -1 / 12, 5 / 64] := by
  gram_value

private theorem gram_zero_zero : gram 0 0 = !![1 / 4, -1 / 6; -1 / 6, 5 / 36] := by
  gram_value

private theorem gram_zero_half : gram 0 (1 / 2) = !![1 / 8, -1 / 12; -3 / 32, 5 / 64] := by
  gram_value

/-- `(gram 0 0)⁻¹ = !![20, 24; 24, 36]`. -/
theorem gram_zero_inv : (gram 0 0)⁻¹ = !![20, 24; 24, 36] := by
  rw [gram_zero_zero]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- The defect `G(r, t) - G(r, s) G(s, s)⁻¹ G(s, t)` of the cross Gram at
`(r, s, t) = (-1/2, 0, 1/2)` is `-!![1/512, 1/3072; 1/3072, 1/18432]`. -/
theorem markov_defect :
    gram (-1 / 2) (1 / 2) - gram (-1 / 2) 0 * (gram 0 0)⁻¹ * gram 0 (1 / 2) =
      !![-1 / 512, -1 / 3072; -1 / 3072, -1 / 18432] := by
  rw [gram_zero_inv, gram_neg_half_half, gram_neg_half_zero, gram_zero_half]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- The defect of `markov_defect` is not zero. -/
theorem markov_defect_ne :
    gram (-1 / 2) (1 / 2) - gram (-1 / 2) 0 * (gram 0 0)⁻¹ * gram 0 (1 / 2) ≠ 0 := by
  rw [markov_defect]
  intro h
  have := congrFun (congrFun h 0) 0
  norm_num at this

end Max.DiamondStripModelThreeQuartersControls

/-- info: 'Max.DiamondStripModelThreeQuartersControls.markov_defect' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModelThreeQuartersControls.markov_defect

/-- info: 'Max.DiamondStripModelThreeQuartersControls.markov_defect_ne' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModelThreeQuartersControls.markov_defect_ne

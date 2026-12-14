import Max.Remeshing.RemeshingProjectionContraction
import Max.Remeshing.RemeshingProjectionNestedControls

/-! # Controls for the contraction and segment bounds

The controls live in the Euclidean plane `Plane`. `axisLine` and `tiltLine` are the projections
onto the lines through `(1, 0)` and `(3, 4)` of `Max.RemeshingProjectionNestedControls`, and
`mirrorLine` is the projection onto the line through `(-3, 4)`.

`lines_attain`: the word `[tiltLine, mirrorLine, axisLine]` sends `x = (1, 0)` to
`(-63/625, 0)`, so `‖W x‖ = 63/625 * ‖x‖`, and for the read `g = (1, 0)` the squared read equals
`(1 + q) / (1 - q) * ‖g‖ ^ 2 * (2 * loss w x)` with `q = 63/625`. So the constant of
`read_sq_le_of_contraction` is attained, and it equals `344/281`, which exceeds `1`.

`segment_needs_nonneg`: with `c = -1`, `g = 0`, `x = (1, 0)`, `a = (0, 1)`, `b = (0, -1)` and
`t = 1/2`, both endpoint bounds of `read_sq_le_segment` hold and its conclusion fails. So the
hypothesis `0 ≤ c` cannot be dropped. `convex_needs_nonneg` is the same fixture for
`read_sq_le_convex` with the weights `1/2, 1/2`. `convex_needs_weights`: with `c = 1`, `g = 0`,
`x = (1, 0)`, the vectors `(0, 1)`, `(0, -1)` and the weights `2, -1`, which sum to `1`, both
vectors satisfy the bound and the combination `(0, 3)` does not. So the weights must be
nonnegative.
-/

namespace Max.RemeshingProjectionContractionControls

open RemeshingProjectionCycle RemeshingProjectionReturnControls
open RemeshingProjectionConeOrderControls RemeshingProjectionNestedControls
open scoped InnerProductSpace

set_option autoImplicit false

/-- The projection onto the line through `(-3, 4)`. -/
noncomputable def mirrorLine : Projection Plane :=
  hyperplane (vec 4 3) (by rw [vec_inner]; norm_num)

/-- `mirrorLine` in coordinates. -/
theorem mirrorLine_vec (u v : ℝ) :
    mirrorLine (vec u v) = vec ((9 * u - 12 * v) / 25) ((-12 * u + 16 * v) / 25) := by
  rw [mirrorLine, hyperplane_vec]
  congr 1 <;> ring

private theorem norm_vec_axis (r : ℝ) : ‖vec r 0‖ = |r| := by
  rw [← Real.sqrt_sq (norm_nonneg _), vec_norm_sq, zero_pow two_ne_zero, add_zero,
    Real.sqrt_sq_eq_abs]

/-- The word `[tiltLine, mirrorLine, axisLine]` sends `(1, 0)` to `(-63/625, 0)`, and for the read
`(1, 0)` the squared read equals `(1 + q) / (1 - q) * ‖g‖ ^ 2 * (2 * loss w x)` with
`q = 63/625`; that constant is `344/281`, and the squared read exceeds `‖g‖ ^ 2 * (2 * loss w x)`.
-/
theorem lines_attain :
    let w := [tiltLine, mirrorLine, axisLine]
    wordMap w (vec 1 0) = vec (-63 / 625) 0 ∧
      ‖wordMap w (vec 1 0)‖ = 63 / 625 * ‖vec 1 0‖ ∧
      ⟪vec 1 0, wordMap w (vec 1 0) - vec 1 0⟫_ℝ ^ 2 =
        (1 + 63 / 625) / (1 - 63 / 625) * ‖vec 1 0‖ ^ 2 * (2 * loss w (vec 1 0)) ∧
      (1 + 63 / 625) / (1 - 63 / 625) = (344 / 281 : ℝ) ∧
      ‖vec 1 0‖ ^ 2 * (2 * loss w (vec 1 0)) < ⟪vec 1 0, wordMap w (vec 1 0) - vec 1 0⟫_ℝ ^ 2 := by
  intro w
  have image : wordMap w (vec 1 0) = vec (-63 / 625) 0 := by
    simp only [w, wordMap_cons, wordMap_nil, tiltLine_vec, mirrorLine_vec, axisLine_vec]
    norm_num
  have twice : 2 * loss w (vec 1 0) = 386656 / 390625 := by
    rw [word_loss, image, vec_norm_sq, vec_norm_sq]
    norm_num
  have read : ⟪vec 1 0, wordMap w (vec 1 0) - vec 1 0⟫_ℝ = -688 / 625 := by
    rw [image, vec_sub, vec_inner]
    norm_num
  have one : ‖vec (1 : ℝ) 0‖ = 1 := by rw [norm_vec_axis, abs_one]
  refine ⟨image, ?_, ?_, by norm_num, ?_⟩
  · rw [image, norm_vec_axis, one]
    norm_num [abs_of_neg]
  · rw [read, twice, one]
    norm_num
  · rw [read, twice, one]
    norm_num

/-- With `c = -1`, `g = 0`, `x = (1, 0)`, `a = (0, 1)`, `b = (0, -1)` and `t = 1/2`, both endpoint
bounds of `read_sq_le_segment` hold and its conclusion fails. -/
theorem segment_needs_nonneg :
    ⟪vec 0 0, vec 0 1 - vec 1 0⟫_ℝ ^ 2 ≤ -1 * (‖vec 1 0‖ ^ 2 - ‖vec 0 1‖ ^ 2) ∧
      ⟪vec 0 0, vec 0 (-1) - vec 1 0⟫_ℝ ^ 2 ≤ -1 * (‖vec 1 0‖ ^ 2 - ‖vec 0 (-1)‖ ^ 2) ∧
      ¬ (⟪vec 0 0, (1 / 2 : ℝ) • vec 0 1 + (1 - 1 / 2 : ℝ) • vec 0 (-1) - vec 1 0⟫_ℝ ^ 2 ≤
        -1 * (‖vec 1 0‖ ^ 2 - ‖(1 / 2 : ℝ) • vec 0 1 + (1 - 1 / 2 : ℝ) • vec 0 (-1)‖ ^ 2)) := by
  simp only [vec_smul, vec_add, vec_sub, vec_inner, vec_norm_sq]
  norm_num

/-- With `c = -1`, `g = 0`, `x = (1, 0)`, the vectors `(0, 1)`, `(0, -1)` and the weights
`1/2, 1/2`, every hypothesis of `read_sq_le_convex` except `0 ≤ c` holds and its conclusion
fails. -/
theorem convex_needs_nonneg :
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let a : Fin 2 → Plane := ![vec 0 1, vec 0 (-1)]
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, ⟪vec 0 0, a i - vec 1 0⟫_ℝ ^ 2 ≤ -1 * (‖vec 1 0‖ ^ 2 - ‖a i‖ ^ 2)) ∧
      ¬ (⟪vec 0 0, ∑ i, w i • a i - vec 1 0⟫_ℝ ^ 2 ≤
        -1 * (‖vec 1 0‖ ^ 2 - ‖∑ i, w i • a i‖ ^ 2)) := by
  intro w a
  simp only [w, a, Fin.sum_univ_two, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, vec_smul, vec_add, vec_sub, vec_inner, vec_norm_sq]
  norm_num

/-- With `c = 1`, `g = 0`, `x = (1, 0)`, the vectors `(0, 1)`, `(0, -1)` and the weights `2, -1`,
the weights sum to `1`, both vectors satisfy the bound, and the combination does not. -/
theorem convex_needs_weights :
    let w : Fin 2 → ℝ := ![2, -1]
    let a : Fin 2 → Plane := ![vec 0 1, vec 0 (-1)]
    ∑ i, w i = 1 ∧ w 1 < 0 ∧
      (∀ i, ⟪vec 0 0, a i - vec 1 0⟫_ℝ ^ 2 ≤ 1 * (‖vec 1 0‖ ^ 2 - ‖a i‖ ^ 2)) ∧
      ¬ (⟪vec 0 0, ∑ i, w i • a i - vec 1 0⟫_ℝ ^ 2 ≤
        1 * (‖vec 1 0‖ ^ 2 - ‖∑ i, w i • a i‖ ^ 2)) := by
  intro w a
  simp only [w, a, Fin.sum_univ_two, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, vec_smul, vec_add, vec_sub, vec_inner, vec_norm_sq]
  norm_num

end Max.RemeshingProjectionContractionControls

/-- info: 'Max.RemeshingProjectionContractionControls.lines_attain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionContractionControls.lines_attain

/-- info: 'Max.RemeshingProjectionContractionControls.segment_needs_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionContractionControls.segment_needs_nonneg

/-- info: 'Max.RemeshingProjectionContractionControls.convex_needs_weights' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionContractionControls.convex_needs_weights

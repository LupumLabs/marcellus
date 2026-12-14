import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rational comparison on the orthonormal transverse mean axes. -/

set_option autoImplicit false

namespace Navier.Stokes3Analytic.FiniteWaveResponse

noncomputable section

abbrev TransverseMean := EuclideanSpace ℂ (Fin 2)

private def a00 : ℝ := -285056500 / 10 ^ 12
private def a01 : ℝ := -33569386 / 10 ^ 12
private def a10 : ℝ := 93734896 / 10 ^ 12
private def a11 : ℝ := -64689667 / 10 ^ 12

/-- Fixed comparison on the physical mean coordinates ordered as e_y, e_z. -/
def principalComparison : TransverseMean →L[ℂ] TransverseMean :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![(a00 : ℂ), a01; a10, a11]

private theorem principalComparison_apply (x : TransverseMean) :
    principalComparison x 0 = (a00 : ℂ) * x 0 + (a01 : ℂ) * x 1 ∧
    principalComparison x 1 = (a10 : ℂ) * x 0 + (a11 : ℂ) * x 1 := by
  constructor <;> simp [principalComparison, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Completing the square proves the two-by-two principal-minor test. -/
private theorem quadratic_nonneg {a b d : ℝ} (ha : 0 < a) (hd : 0 ≤ a * d - b ^ 2)
    (x y : ℝ) : 0 ≤ a * x ^ 2 + 2 * b * x * y + d * y ^ 2 := by
  apply (mul_nonneg_iff_of_pos_left ha).mp
  calc
    0 ≤ (a * x + b * y) ^ 2 + (a * d - b ^ 2) * y ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg hd (sq_nonneg _))
    _ = a * (a * x ^ 2 + 2 * b * x * y + d * y ^ 2) := by ring

private theorem dissipative_real (x y : ℝ) :
    x * (a00 * x + a01 * y) + y * (a10 * x + a11 * y) ≤ -(6 / 100000) * (x ^ 2 + y ^ 2) := by
  apply sub_nonneg.mp
  convert quadratic_nonneg
    (a := -a00 - 6 / 100000) (b := -(a01 + a10) / 2) (d := -a11 - 6 / 100000)
    (by norm_num [a00]) (by norm_num [a00, a01, a10, a11]) x y using 1
  ring

private theorem norm_sq_le_real (x y : ℝ) :
    (a00 * x + a01 * y) ^ 2 + (a10 * x + a11 * y) ^ 2 ≤ (301 / 1000000) ^ 2 * (x ^ 2 + y ^ 2) := by
  apply sub_nonneg.mp
  convert quadratic_nonneg
    (a := (301 / 1000000) ^ 2 - a00 ^ 2 - a10 ^ 2)
    (b := -(a00 * a01 + a10 * a11)) (d := (301 / 1000000) ^ 2 - a01 ^ 2 - a11 ^ 2)
    (by norm_num [a00, a10]) (by norm_num [a00, a01, a10, a11]) x y using 1
  ring

private theorem mean_norm_sq (x : TransverseMean) :
    ‖x‖ ^ 2 = ((x 0).re ^ 2 + (x 1).re ^ 2) + ((x 0).im ^ 2 + (x 1).im ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply]
  ring

private theorem mean_inner_re (x y : TransverseMean) :
    (inner ℂ x y).re =
      ((x 0).re * (y 0).re + (x 1).re * (y 1).re) +
        ((x 0).im * (y 0).im + (x 1).im * (y 1).im) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [Complex.add_re, Complex.mul_re]
  ring

/-- The comparison has the stated dissipativity in the physical Hilbert norm. -/
theorem principalComparison_dissipative (x : TransverseMean) :
    (inner ℂ x (principalComparison x)).re ≤ -(6 / 100000) * ‖x‖ ^ 2 := by
  rw [mean_inner_re, mean_norm_sq, (principalComparison_apply x).1, (principalComparison_apply x).2]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, sub_zero]
  simpa only [← mul_add] using
    add_le_add (dissipative_real (x 0).re (x 1).re) (dissipative_real (x 0).im (x 1).im)

/-- The Gram of the full comparison gives the stated induced operator norm. -/
theorem principalComparison_norm : ‖principalComparison‖ ≤ 301 / 1000000 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, mean_norm_sq (principalComparison x),
    mean_norm_sq x, (principalComparison_apply x).1, (principalComparison_apply x).2]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, sub_zero]
  simpa only [← mul_add] using
    add_le_add (norm_sq_le_real (x 0).re (x 1).re) (norm_sq_le_real (x 0).im (x 1).im)

private def triangular : Matrix (Fin 2) (Fin 2) ℂ := !![-1, 4; 0, -1]

/-- A double eigenvalue at -1 still permits a positive numerical range. The
spectral abscissa cannot replace the comparison's dissipative form. -/
theorem nonnormal_comparison_regression :
    (∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - triangular).det = (z + 1) ^ 2) ∧
      ∃ x : TransverseMean,
        0 < (inner ℂ x (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) triangular x)).re := by
  constructor
  · intro z
    rw [Matrix.det_fin_two]
    simp [triangular]
    ring
  · let x : TransverseMean := WithLp.toLp 2 ![1, 1]
    let A := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) triangular
    refine ⟨x, ?_⟩
    have h0 : A x 0 = 3 := by
      norm_num [A, x, triangular, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h1 : A x 1 = -1 := by
      norm_num [A, x, triangular, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change 0 < (inner ℂ x (A x)).re
    rw [mean_inner_re, h0, h1]
    norm_num [x]

end

/-- info: 'Navier.Stokes3Analytic.FiniteWaveResponse.principalComparison_dissipative' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms principalComparison_dissipative

/-- info: 'Navier.Stokes3Analytic.FiniteWaveResponse.principalComparison_norm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms principalComparison_norm

/-- info: 'Navier.Stokes3Analytic.FiniteWaveResponse.nonnormal_comparison_regression' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonnormal_comparison_regression

end Navier.Stokes3Analytic.FiniteWaveResponse

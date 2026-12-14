import Navier.FreeSurfaceResponseCurl.GraphMechanical.Geometry
import Navier.FreeSurfaceResponseCurl.GraphStress.Bounds

/-! Global error coefficients from the graph-area polynomial. -/

namespace Navier.FreeSurfaceResponseCurl.GraphMechanical

open GraphStress
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def areaError (q : ℝ) : ℝ := 5 / 128 * q ^ 4

def slopeError (q : ℝ) : ℝ := 5 / 16 * q ^ 3

def hessianError (q : ℝ) : ℝ := 15 / 8 * q ^ 2

theorem one_le_graphArea {q : ℝ} (hq : 0 ≤ q) : 1 ≤ graphArea q := by
  simpa only [Real.sqrt_one, graphArea] using Real.sqrt_le_sqrt (show 1 ≤ 1 + q by linarith)

private theorem graphArea_shift {q : ℝ} (hq : 0 ≤ q) :
    let w := graphArea q - 1
    0 ≤ w ∧ graphArea q = 1 + w ∧ q = w * (w + 2) := by
  let w := graphArea q - 1
  have J : graphArea q = 1 + w := by dsimp only [w]; ring
  have sq := graphArea_sq hq
  rw [J] at sq
  exact ⟨sub_nonneg.mpr (one_le_graphArea hq), J, by nlinarith⟩

/-- The area polynomial overestimates the true area for all nonnegative slope squares. -/
theorem areaPolynomial_error {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ areaPolynomial q - graphArea q ∧ areaPolynomial q - graphArea q ≤ areaError q := by
  let w := graphArea q - 1
  obtain ⟨hw, J, qeq⟩ := graphArea_shift hq
  change 0 ≤ w at hw
  change graphArea q = 1 + w at J
  change q = w * (w + 2) at qeq
  have error : areaPolynomial q - graphArea q = w ^ 4 * (w ^ 2 + 6 * w + 10) / 16 := by
    rw [areaPolynomial, J, qeq]
    ring
  have slack : areaError q - (areaPolynomial q - graphArea q) =
      w ^ 5 * (5 * w ^ 3 + 40 * w ^ 2 + 112 * w + 112) / 128 := by
    rw [areaError, error, qeq]
    ring
  exact ⟨by rw [error]; positivity, sub_nonneg.mp (by rw [slack]; positivity)⟩

theorem slopePolynomial_error {q : ℝ} (hq : 0 ≤ q) :
    |slopePolynomial q - (graphArea q)⁻¹| ≤ slopeError q := by
  have polynomial : taylorInvSqrt q = slopePolynomial q := by
    unfold taylorInvSqrt normalizationTaylor slopePolynomial
    ring
  rw [abs_sub_comm, ← invSqrt_eq_inv_graphArea, ← polynomial]
  exact invSqrt_error hq

theorem hessianPolynomial_error {q : ℝ} (hq : 0 ≤ q) :
    |hessianPolynomial q - (graphArea q ^ 3)⁻¹| ≤ hessianError q := by
  let w := graphArea q - 1
  obtain ⟨hw, J, qeq⟩ := graphArea_shift hq
  change 0 ≤ w at hw
  change graphArea q = 1 + w at J
  change q = w * (w + 2) at qeq
  have error : (graphArea q ^ 3)⁻¹ - hessianPolynomial q =
      w ^ 2 * (15 + 25 * w + 15 * w ^ 2 + 3 * w ^ 3) / (2 * (1 + w) ^ 3) := by
    rw [hessianPolynomial, J, qeq]
    field_simp [show 1 + w ≠ 0 by positivity]
    ring
  rw [abs_sub_comm, error, abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ (by positivity : 0 < 2 * (1 + w) ^ 3)).2
  have slack : hessianError q * (2 * (1 + w) ^ 3) -
      w ^ 2 * (15 + 25 * w + 15 * w ^ 2 + 3 * w ^ 3) =
      w ^ 3 * (15 * w ^ 4 + 105 * w ^ 3 + 273 * w ^ 2 + 315 * w + 140) / 4 := by
    rw [hessianError, qeq]
    ring
  exact sub_nonneg.mp (by rw [slack]; positivity)

theorem area_error_of_le {q qMax : ℝ} (hq : 0 ≤ q) (hmax : q ≤ qMax) :
    |graphArea q - areaPolynomial q| ≤ areaError qMax := by
  obtain ⟨nonneg, bound⟩ := areaPolynomial_error hq
  rw [abs_sub_comm, abs_of_nonneg nonneg]
  exact bound.trans (by unfold areaError; gcongr)

theorem slope_error_of_le {q qMax : ℝ} (hq : 0 ≤ q) (hmax : q ≤ qMax) :
    |(graphArea q)⁻¹ - slopePolynomial q| ≤ slopeError qMax := by
  rw [abs_sub_comm]
  exact (slopePolynomial_error hq).trans (by unfold slopeError; gcongr)

theorem hessian_error_of_le {q qMax : ℝ} (hq : 0 ≤ q) (hmax : q ≤ qMax) :
    |(graphArea q ^ 3)⁻¹ - hessianPolynomial q| ≤ hessianError qMax := by
  rw [abs_sub_comm]
  exact (hessianPolynomial_error hq).trans (by unfold hessianError; gcongr)

/-- The weight is left inside each numerator before bounding the error. -/
theorem weighted_curvature_error (s : Fin 2 → ℝ) (H : HeightHessian) {qMax w lMax hMax : ℝ}
    (hq : slopeSquare s ≤ qMax) (hl : |laplacian H * w| ≤ lMax)
    (hh : |hessianContraction s H * w| ≤ hMax) :
    |(GraphStress.curvature s H - curvaturePolynomial s H) * w| ≤
      slopeError qMax * lMax + hessianError qMax * hMax := by
  let q := slopeSquare s
  let l := ((graphArea q)⁻¹ - slopePolynomial q) * (laplacian H * w)
  let h := ((graphArea q ^ 3)⁻¹ - hessianPolynomial q) * (hessianContraction s H * w)
  have qMax_nonneg : 0 ≤ qMax := (slopeSquare_nonneg s).trans hq
  have diff : (GraphStress.curvature s H - curvaturePolynomial s H) * w = l - h := by
    rw [curvature_eq_area_factors, curvaturePolynomial]
    simp only [div_eq_mul_inv, l, h, q]
    ring
  rw [diff]
  calc
    |l - h| ≤ |l| + |h| := by simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le l 0 h
    _ ≤ _ := by
      rw [show |l| = |(graphArea q)⁻¹ - slopePolynomial q| * |laplacian H * w| from abs_mul _ _,
        show |h| = |(graphArea q ^ 3)⁻¹ - hessianPolynomial q| * |hessianContraction s H * w|
          from abs_mul _ _]
      exact add_le_add
        (mul_le_mul (slope_error_of_le (slopeSquare_nonneg s) hq) hl (abs_nonneg _)
          (by unfold slopeError; positivity))
        (mul_le_mul (hessian_error_of_le (slopeSquare_nonneg s) hq) hh (abs_nonneg _)
          (by unfold hessianError; positivity))

end
end Navier.FreeSurfaceResponseCurl.GraphMechanical

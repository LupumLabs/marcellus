import Navier.HangingFaceFlux.Volume

/-! Exact whole-plane defect moments for the even biquadratic horizontal flux. -/

namespace Navier.HangingFaceFlux

open MeasureTheory Real Set

noncomputable section

private def evenBiquadratic (c00 c20 c02 c22 : ℝ) (z : ℂ) : ℝ :=
  c00 + c20 * z.re ^ 2 + c02 * z.im ^ 2 + c22 * z.re ^ 2 * z.im ^ 2

private theorem circleAverage_evenBiquadratic (c00 c20 c02 c22 y s : ℝ) :
    circleAverage (evenBiquadratic c00 c20 c02 c22) ⟨0, y⟩ s =
      c00 + c20 * s ^ 2 / 2 + c02 * (y ^ 2 + s ^ 2 / 2) +
        c22 * (s ^ 2 * y ^ 2 / 2 + s ^ 4 / 8) := by
  have expanded (θ : ℝ) :
      evenBiquadratic c00 c20 c02 c22 (circleMap ⟨0, y⟩ s θ) =
        (c00 + c02 * y ^ 2) + (2 * c02 * y * s) * sin θ +
          (c02 * s ^ 2) * sin θ ^ 2 + ((c20 + c22 * y ^ 2) * s ^ 2) * cos θ ^ 2 +
          (2 * c22 * y * s ^ 3) * (sin θ * cos θ ^ 2) +
          (c22 * s ^ 4) * (sin θ ^ 2 * cos θ ^ 2) := by
    simp [evenBiquadratic, circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.mul_re, Complex.mul_im]
    ring
  have sinEightPi : sin (4 * (2 * π)) = 0 := by
    rw [← mul_assoc, show (4 : ℝ) * 2 = (↑(8 : ℕ) : ℝ) by norm_num]
    exact sin_nat_mul_pi 8
  simp_rw [circleAverage_def, smul_eq_mul, expanded]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add]
  all_goals try exact Continuous.intervalIntegrable (by fun_prop) _ _
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    integral_sin, integral_sin_sq, integral_cos_sq, integral_sin_mul_cos_sq,
    integral_sin_sq_mul_cos_sq, sin_zero, sin_two_pi, cos_zero, cos_two_pi,
    sinEightPi, mul_zero, sub_zero, sub_self, zero_div, add_zero, smul_eq_mul]
  field_simp [pi_ne_zero]
  ring

private theorem integral_radialDensity_mul_pow {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (∫ s in 0..r, collarRadialDensity r s * s ^ n) =
      48 * r ^ n / (((n : ℝ) + 2) * ((n : ℝ) + 4) * ((n : ℝ) + 6)) := by
  have expanded (s : ℝ) : collarRadialDensity r s * s ^ n =
      6 / r ^ 2 * s ^ (n + 1) - 12 / r ^ 4 * s ^ (n + 3) + 6 / r ^ 6 * s ^ (n + 5) := by
    unfold collarRadialDensity
    simp only [pow_add, pow_one]
    field_simp [hr.ne']
    ring
  simp_rw [expanded]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub]
  all_goals try exact Continuous.intervalIntegrable (by fun_prop) _ _
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  norm_num [pow_add, Nat.cast_add]
  field_simp [hr.ne', show (n : ℝ) + 2 ≠ 0 by positivity,
    show (n : ℝ) + 4 ≠ 0 by positivity, show (n : ℝ) + 6 ≠ 0 by positivity]
  ring

private theorem radial_mean_evenBiquadratic {h r : ℝ} (hh : 0 < h) (hr : 0 < r)
    (c00 c20 c02 c22 : ℝ) :
    upperRadialMean h r (collarRadialDensity r) (evenBiquadratic c00 c20 c02 c22) =
      c00 + c20 * r ^ 2 / 8 + c02 * (h ^ 2 / 3 + r ^ 2 / 8) +
        c22 * (r ^ 2 * h ^ 2 / 24 + r ^ 4 / 80) := by
  have radial (y : ℝ) :
      (∫ s in 0..r, collarRadialDensity r s *
        circleAverage (evenBiquadratic c00 c20 c02 c22) ⟨0, y⟩ s) =
        (c00 + (c20 + c02) * r ^ 2 / 8 + c22 * r ^ 4 / 80) +
          (c02 + c22 * r ^ 2 / 8) * y ^ 2 := by
    have expanded (s : ℝ) :
        collarRadialDensity r s * circleAverage (evenBiquadratic c00 c20 c02 c22) ⟨0, y⟩ s =
          (c00 + c02 * y ^ 2) * collarRadialDensity r s +
            ((c20 + c02 + c22 * y ^ 2) / 2) * (collarRadialDensity r s * s ^ 2) +
            (c22 / 8) * (collarRadialDensity r s * s ^ 4) := by
      rw [circleAverage_evenBiquadratic]
      ring
    simp_rw [expanded]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
    all_goals try exact Continuous.intervalIntegrable (by unfold collarRadialDensity; fun_prop) _ _
    simp only [intervalIntegral.integral_const_mul, collarRadialDensity_normalized hr,
      integral_radialDensity_mul_pow hr]
    norm_num
    ring
  simp_rw [upperRadialMean, radial]
  rw [intervalIntegral.integral_add]
  all_goals try exact Continuous.intervalIntegrable (by fun_prop) _ _
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_pow, smul_eq_mul]
  norm_num
  field_simp [hh.ne']
  ring

/-- An antiderivative with the sign convention of the horizontal flux. -/
private def fluxPrimitive (c00 c20 c02 c22 : ℝ) (z : ℂ) : ℝ :=
  -((c00 + c02 * z.im ^ 2) * z.re + (c20 + c22 * z.im ^ 2) * z.re ^ 3 / 3)

private theorem contDiff_fluxPrimitive (c00 c20 c02 c22 : ℝ) :
    ContDiff ℝ 1 (fluxPrimitive c00 c20 c02 c22) := by
  have hre : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff
  unfold fluxPrimitive
  exact (((contDiff_const.add (contDiff_const.mul (him.pow 2))).mul hre).add
    (((contDiff_const.add (contDiff_const.mul (him.pow 2))).mul (hre.pow 3)).div_const 3)).neg

private theorem horizontalFlux_fluxPrimitive (c00 c20 c02 c22 : ℝ) :
    horizontalFlux 1 (fluxPrimitive c00 c20 c02 c22) = evenBiquadratic c00 c20 c02 c22 := by
  funext z
  rcases z with ⟨x, y⟩
  have smooth := (contDiff_fluxPrimitive c00 c20 c02 c22).differentiable one_ne_zero
  have actual := hasDerivAt_horizontal (smooth (⟨x, y⟩ : ℂ))
  have linear := (hasDerivAt_id x).const_mul (c00 + c02 * y ^ 2)
  have cubic := (((hasDerivAt_id x).pow 3).const_mul (c20 + c22 * y ^ 2)).div_const 3
  have derivative : HasDerivAt (fun t => fluxPrimitive c00 c20 c02 c22 ⟨t, y⟩)
      (-evenBiquadratic c00 c20 c02 c22 ⟨x, y⟩) x := by
    exact (linear.add cubic).neg.congr_deriv (by norm_num [evenBiquadratic, id]; ring)
  rw [horizontalFlux, actual.unique derivative]
  ring

private theorem box_mean_fluxPrimitive (c00 c20 c02 c22 : ℝ) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) :
    (∫ y in c..d, ∫ x in a..b, fluxPrimitive c00 c20 c02 c22 ⟨x, y⟩) /
        ((b - a) * (d - c)) =
      -((c00 + c02 * momentTwo c d) * momentOne a b +
        (c20 + c22 * momentTwo c d) * momentThree a b / 3) := by
  have inner (y : ℝ) :
      (∫ x in a..b, fluxPrimitive c00 c20 c02 c22 ⟨x, y⟩) =
        -(b - a) * ((c00 * momentOne a b + c20 * momentThree a b / 3) +
          (c02 * momentOne a b + c22 * momentThree a b / 3) * y ^ 2) := by
    simp only [fluxPrimitive]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_add]
    all_goals try exact Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_const_mul (c00 + c02 * y ^ 2) (fun x => x), integral_id]
    simp only [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
      integral_pow, momentOne, momentThree]
    norm_num
    ring
  simp_rw [inner]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add]
  all_goals try exact Continuous.intervalIntegrable (by fun_prop) _ _
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_pow, momentTwo, smul_eq_mul]
  norm_num
  field_simp [(sub_pos.mpr hab).ne', (sub_pos.mpr hcd).ne']
  ring

private theorem row_fluxPrimitive {h : ℝ} (hh : 0 < h) (c00 c20 c02 c22 : ℝ) :
    1 / h * (upperNumerator (pressureMeans (fluxPrimitive c00 c20 c02 c22) h) / 8) =
      c00 + c20 * (2 * h ^ 2 / 3) + c02 * (h ^ 2 / 3) + c22 * (2 * h ^ 4 / 9) := by
  have coarseX : -2 * h < 0 := by linarith
  have coarseY : -h < h := by linarith
  have lowerY : -h < 0 := by linarith
  have nextX : h < 2 * h := by linarith
  simp only [pressureMeans, onFiveSquares, upperNumerator,
    box_mean_fluxPrimitive _ _ _ _ coarseX coarseY, box_mean_fluxPrimitive _ _ _ _ hh lowerY,
    box_mean_fluxPrimitive _ _ _ _ hh hh, box_mean_fluxPrimitive _ _ _ _ nextX lowerY,
    box_mean_fluxPrimitive _ _ _ _ nextX hh, momentOne, momentTwo, momentThree]
  field_simp [hh.ne']
  ring

/-- The disk lift and row primitive pair exactly with the even biquadratic flux at
radius `h / 2`. The constant term cancels. -/
theorem integral_upperDefectWeight_even_biquadratic {h : ℝ} (hh : 0 < h)
    (c00 c20 c02 c22 : ℝ) :
    (∫ z, upperDefectWeight h (h / 2) z *
      (c00 + c20 * z.re ^ 2 + c02 * z.im ^ 2 + c22 * z.re ^ 2 * z.im ^ 2)) =
      -(61 * h ^ 2 / 96) * c20 + (h ^ 2 / 32) * c02 - (2431 * h ^ 4 / 11520) * c22 := by
  have hr : 0 < h / 2 := by positivity
  have continuousFlux : Continuous (evenBiquadratic c00 c20 c02 c22) := by
    unfold evenBiquadratic
    fun_prop
  have split := integral_upperDefectWeight_mul_horizontalFlux
    (κ := 1) (pressure := fluxPrimitive c00 c20 c02 c22)
    hh hr isOpen_univ (subset_univ _) (contDiff_fluxPrimitive c00 c20 c02 c22).contDiffOn
    (by rw [horizontalFlux_fluxPrimitive]; exact continuousFlux.continuousOn)
  rw [horizontalFlux_fluxPrimitive] at split
  change (∫ z, upperDefectWeight h (h / 2) z * evenBiquadratic c00 c20 c02 c22 z) = _
  rw [split, radial_mean_evenBiquadratic hh hr, row_fluxPrimitive hh]
  ring

end

end Navier.HangingFaceFlux

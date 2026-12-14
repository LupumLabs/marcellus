import Navier.FreeSurfaceResponseCurl.GraphMechanical.ControlsGeometry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact period averages for the two-mode curvature-work falsifier. -/

namespace Navier.FreeSurfaceResponseCurl.GraphMechanical

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceHorizontalRealization Transport GraphStress
open scoped BigOperators ContDiff Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private def lineMean (f : ℝ → ℝ) : ℝ :=
  period⁻¹ * ∫ x in (0 : ℝ)..period, f x

private theorem lineMean_scaled (c : ℝ) (hc : c ≠ 0) (f : ℝ → ℝ) :
    lineMean (fun x => f (c * x)) = (c * period)⁻¹ * ∫ x in (0 : ℝ)..c * period, f x := by
  unfold lineMean
  rw [intervalIntegral.integral_comp_mul_left f hc, mul_zero, smul_eq_mul, mul_inv_rev, ← mul_assoc]

private theorem sine_integrals {b : ℝ} (hb : Real.sin b = 0) :
    (∫ x in (0 : ℝ)..b, Real.sin x ^ 2) = b * (1 / 2) ∧
    (∫ x in (0 : ℝ)..b, Real.sin x ^ 4) = b * (3 / 8) ∧
    (∫ x in (0 : ℝ)..b, Real.sin x ^ 6) = b * (5 / 16) := by
  have h2 : (∫ x in (0 : ℝ)..b, Real.sin x ^ 2) = b * (1 / 2) := by
    rw [integral_sin_sq]
    simp [hb, div_eq_mul_inv]
  have h4 : (∫ x in (0 : ℝ)..b, Real.sin x ^ 4) = b * (3 / 8) := by
    rw [show (4 : ℕ) = 2 + 2 by decide, integral_sin_pow, h2]
    norm_num [hb]
    ring
  refine ⟨h2, h4, ?_⟩
  rw [show (6 : ℕ) = 4 + 2 by decide, integral_sin_pow, h4]
  norm_num [hb]
  ring

private theorem lineMean_sineMoments (c : ℝ) (hc : c ≠ 0) (hs : Real.sin (c * period) = 0) :
    lineMean (fun x => Real.sin (c * x) ^ 2) = 1 / 2 ∧
    lineMean (fun x => Real.sin (c * x) ^ 4) = 3 / 8 ∧
    lineMean (fun x => Real.sin (c * x) ^ 6) = 5 / 16 := by
  obtain ⟨h2, h4, h6⟩ := sine_integrals hs
  have C : c * period ≠ 0 := mul_ne_zero hc period_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [lineMean_scaled c hc (fun x => Real.sin x ^ 2), h2, ← mul_assoc, inv_mul_cancel₀ C, one_mul]
  · rw [lineMean_scaled c hc (fun x => Real.sin x ^ 4), h4, ← mul_assoc, inv_mul_cancel₀ C, one_mul]
  · rw [lineMean_scaled c hc (fun x => Real.sin x ^ 6), h6, ← mul_assoc, inv_mul_cancel₀ C, one_mul]

private theorem sine_period : Real.sin period = 0 := by
  simp [period]

private theorem sine_twice_period : Real.sin (2 * period) = 0 := by
  rw [period, ← mul_assoc]
  norm_num only [show (2 : ℝ) * 2 = 4 by norm_num]
  simpa using Real.sin_nat_mul_pi 4

private theorem lineMean_sineCosineMoments :
    lineMean (fun x => Real.cos x ^ 2) = 1 / 2 ∧
    lineMean (fun x => Real.sin x ^ 2 * Real.cos x ^ 2) = 1 / 8 ∧
    lineMean (fun x => Real.sin x ^ 4 * Real.cos x ^ 2) = 1 / 16 := by
  obtain ⟨h2, h4, h6⟩ := lineMean_sineMoments (1 : ℝ) one_ne_zero (by simpa only [one_mul] using sine_period)
  simp only [one_mul] at h2 h4 h6
  have reduction (n : ℕ) : lineMean (fun x => Real.sin x ^ n * Real.cos x ^ 2) =
      lineMean (fun x => Real.sin x ^ n) - lineMean (fun x => Real.sin x ^ (n + 2)) := by
    have integrands : (fun x => Real.sin x ^ n * Real.cos x ^ 2) =
        fun x => Real.sin x ^ n - Real.sin x ^ (n + 2) := by
      funext x
      rw [Real.cos_sq', pow_add, mul_sub, mul_one]
    have c2 : Continuous (fun x => Real.sin x ^ n) := Real.continuous_sin.pow n
    have c4 : Continuous (fun x => Real.sin x ^ (n + 2)) := Real.continuous_sin.pow (n + 2)
    rw [lineMean, integrands, intervalIntegral.integral_sub (c2.intervalIntegrable _ _) (c4.intervalIntegrable _ _),
      mul_sub]
    rfl
  have hc : lineMean (fun x => Real.cos x ^ 2) = 1 / 2 := by
    rw [lineMean, integral_cos_sq]
    simp only [sine_period, mul_zero, Real.sin_zero, sub_zero, zero_add]
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ period_pos.ne', one_mul, one_div]
  have h24 := reduction 2
  have h46 := reduction 4
  change _ = lineMean (fun x => Real.sin x ^ 2) - lineMean (fun x => Real.sin x ^ 4) at h24
  change _ = lineMean (fun x => Real.sin x ^ 4) - lineMean (fun x => Real.sin x ^ 6) at h46
  exact ⟨hc, by rw [h24, h2, h4]; norm_num, by rw [h46, h4, h6]; norm_num⟩

private theorem lineMean_oddCosine (n : ℕ) :
    lineMean (fun x => Real.sin (2 * x) ^ n * Real.cos (2 * x)) = 0 := by
  rw [lineMean_scaled 2 (by norm_num) (fun x => Real.sin x ^ n * Real.cos x)]
  have h := integral_sin_pow_mul_cos_pow_odd (a := 0) (b := 2 * period) n 0
  simp only [Nat.mul_zero, zero_add, pow_one, Real.sin_zero, sine_twice_period,
    intervalIntegral.integral_same] at h
  rw [h, mul_zero]

private def separated (c : ℝ) (f g : ℝ → ℝ) (x : Horizontal) : ℝ :=
  c * f (x 0) * g (x 1)

private theorem patchMean_separated (c : ℝ) (f g : ℝ → ℝ) :
    patchMean (separated c f g) = c * lineMean f * lineMean g := by
  change (period⁻¹ * ∫ u in (0 : ℝ)..period, period⁻¹ * ∫ v in (0 : ℝ)..period,
    c * f u * g v) = _
  have inner (u : ℝ) : (∫ v in (0 : ℝ)..period, c * f u * g v) =
      c * f u * (∫ v in (0 : ℝ)..period, g v) :=
    intervalIntegral.integral_const_mul (c * f u) g
  simp_rw [inner]
  have reorder : (fun u => period⁻¹ * (c * f u * ∫ v in (0 : ℝ)..period, g v)) =
      fun u => (c * (period⁻¹ * ∫ v in (0 : ℝ)..period, g v)) * f u := by
    funext u
    ring
  rw [reorder, intervalIntegral.integral_const_mul]
  unfold lineMean
  ring

private theorem patchMean_mismatch_trigonometry :
    patchMean (fun x =>
      (Real.sin (x 0) ^ 2 + 4 * Real.sin (2 * x 1) ^ 2) ^ 2 *
        (Real.sin (2 * x 1) ^ 2 * Real.cos (x 0) ^ 2 +
          Real.sin (x 0) ^ 2 * Real.cos (x 0) * Real.cos (2 * x 1))) = 93 / 32 := by
  let terms : Fin 6 → Horizontal → ℝ :=
    ![separated 1 (fun x => Real.sin x ^ 4 * Real.cos x ^ 2)
        (fun y => Real.sin (2 * y) ^ 2),
      separated 8 (fun x => Real.sin x ^ 2 * Real.cos x ^ 2)
        (fun y => Real.sin (2 * y) ^ 4),
      separated 16 (fun x => Real.cos x ^ 2) (fun y => Real.sin (2 * y) ^ 6),
      separated 1 (fun x => Real.sin x ^ 6 * Real.cos x) (fun y => Real.cos (2 * y)),
      separated 8 (fun x => Real.sin x ^ 4 * Real.cos x)
        (fun y => Real.sin (2 * y) ^ 2 * Real.cos (2 * y)),
      separated 16 (fun x => Real.sin x ^ 2 * Real.cos x)
        (fun y => Real.sin (2 * y) ^ 4 * Real.cos (2 * y))]
  have terms_sum : (fun x =>
      (Real.sin (x 0) ^ 2 + 4 * Real.sin (2 * x 1) ^ 2) ^ 2 *
        (Real.sin (2 * x 1) ^ 2 * Real.cos (x 0) ^ 2 +
          Real.sin (x 0) ^ 2 * Real.cos (x 0) * Real.cos (2 * x 1))) =
      fun x => ∑ i, terms i x := by
    funext x
    simp [terms, separated, Fin.sum_univ_succ]
    ring
  have terms_c (i : Fin 6) : Continuous (terms i) := by
    fin_cases i <;> simp [terms] <;> unfold separated <;> fun_prop
  obtain ⟨s2, s4, s6⟩ := lineMean_sineMoments 2 (by norm_num) sine_twice_period
  obtain ⟨c2, sc2, sc4⟩ := lineMean_sineCosineMoments
  have cross0 : lineMean (fun x => Real.cos (2 * x)) = 0 := by
    simpa only [pow_zero, one_mul] using lineMean_oddCosine 0
  rw [terms_sum, patchMean_sum terms terms_c]
  norm_num [terms, Fin.sum_univ_succ, patchMean_separated, s2, s4, s6, c2, sc2, sc4, cross0,
    lineMean_oddCosine]

/-- The difference of the two curvature work densities has a nonzero mean
on the two noncollinear catalogue modes and the stored first-mode rate. -/
theorem twoWave_mismatch_mean (p : Parameters) (fundamental : p.fundamental = 1) (a b : ℝ) :
    normalizedMean p (fun x =>
      (independentCurvature (heightGradient (twoWaveHeight p a) x) (heightHessian (twoWaveHeight p a) x) -
       curvaturePolynomial (heightGradient (twoWaveHeight p a) x) (heightHessian (twoWaveHeight p a) x)) *
        sameModeRate p b x) = -(1395 * a ^ 7 * b / 64) := by
  simp_rw [twoWave_mismatch_density p fundamental a b]
  rw [GraphKinetic.normalizedMean_const_mul]
  simp only [normalizedMean, fundamental, inv_one, one_smul, patchMean_mismatch_trigonometry]
  ring

/-- With fixed original orthonormal phase coefficients 1/8, the difference
keeps its sign and its exact rational period average. -/
theorem twoWave_mismatch_native_fixture (p : Parameters) (fundamental : p.fundamental = 1) :
    let a := Real.sqrt 2 / 8
    let eta := twoWaveHeight p a
    let e := sameModeRate p a
    normalizedMean p (fun x =>
      (independentCurvature (heightGradient eta x) (heightHessian eta x) -
       curvaturePolynomial (heightGradient eta x) (heightHessian eta x)) * e x) = -(1395 / 67108864) := by
  dsimp only
  rw [twoWave_mismatch_mean p fundamental]
  have eighthPower : (Real.sqrt 2 / 8) ^ 8 = (1 : ℝ) / 1048576 := by
    rw [div_pow, show (8 : ℕ) = 2 * 4 by decide, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [mul_assoc, ← pow_succ, eighthPower]
  norm_num

/-- Substituting the independent fit in the power gives an exact spurious
contribution relative to the derivative of the common polynomial area. -/
theorem twoWave_independent_work_excess (p : Parameters) (fundamental : p.fundamental = 1) (a b : ℝ) :
    let eta := twoWaveHeight p a
    let e := sameModeRate p b
    normalizedMean p (fun x => -(p.physical.1.surfaceTension *
      independentCurvature (heightGradient eta x) (heightHessian eta x)) * e x) -
      capillaryPower .polynomial p eta e = p.physical.1.surfaceTension * (1395 * a ^ 7 * b / 64) := by
  dsimp only
  let eta := twoWaveHeight p a
  let e := sameModeRate p b
  let γ := p.physical.1.surfaceTension
  let κ (x : Horizontal) := curvaturePolynomial (heightGradient eta x) (heightHessian eta x)
  let K (x : Horizontal) := independentCurvature (heightGradient eta x) (heightHessian eta x)
  let d (x : Horizontal) := (K x - κ x) * e x
  have heta : ContDiff ℝ ∞ eta := GraphFlux.physicalHeight_smooth p _
  have he : ContDiff ℝ ∞ e := GraphFlux.physicalHeight_smooth p _
  have power := capillaryPower_eq_curvature .polynomial p heta he
    (Transport.physicalHeight_periodic p _) (Transport.physicalHeight_periodic p _)
  have diff : (fun x => -(γ * K x) * e x) =
      fun x => -(γ * κ x) * e x + (-γ) * d x := by
    funext x
    unfold d
    ring
  have cκ : Continuous (fun x => -(γ * κ x) * e x) :=
    (((SurfaceModel.curvature_smooth .polynomial heta).continuous.const_mul γ).neg).mul he.continuous
  have cd : Continuous d := by
    rw [show d = _ from funext (twoWave_mismatch_density p fundamental a b)]
    fun_prop
  have cGap : Continuous (fun x => (-γ) * d x) := cd.const_mul _
  change normalizedMean p (fun x => -(γ * K x) * e x) - capillaryPower .polynomial p eta e = _
  rw [power, diff, GraphKinetic.normalizedMean_add p cκ cGap, GraphKinetic.normalizedMean_const_mul]
  rw [show normalizedMean p d = _ from twoWave_mismatch_mean p fundamental a b]
  change (normalizedMean p (fun x => -(γ * κ x) * e x)) +
      -γ * -(1395 * a ^ 7 * b / 64) - (normalizedMean p (fun x => -(γ * κ x) * e x)) =
    γ * (1395 * a ^ 7 * b / 64)
  ring

end
end Navier.FreeSurfaceResponseCurl.GraphMechanical

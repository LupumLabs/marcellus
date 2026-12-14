import Navier.Semantics.TractionCapStationary
import Navier.Semantics.TractionCapWitness

/-! Fixed-family regressions. Numeric Korn comparisons below compare constants;
they do not prove a graph Korn inequality or authenticate the unknown tube.
The observation disk and initial-data compatibility are outside this module. -/

namespace Navier.Semantics.TractionCapStationaryRegressions

open MeasureTheory TractionCapBoundary TractionCapStationaryMoments TractionCapStationary

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem centered_probability_area : (∫ _x : Point, (1 : ℝ) ∂area) = 1 := by simp

theorem real_cosine_coefficient_has_half_square_mean :
    (∫ x : Point, Real.cos (x 0) ^ 2 ∂area) = 1 / 2 := cosine_square_mean

theorem reciprocal_remainder_at_zero :
    1 - 1 / Real.sqrt (1 + (0 : ℝ)) ^ 3 = 0 := by norm_num

theorem nonlinear_flux_derivative_at_flat_point : deriv graphFlux 0 = -amplitude := by
  rw [(hasDerivAt_graphFlux 0).deriv]
  simp [graphJacobian, curveSlope]

theorem restoring_at_origin : restoring (0 : Point) = 1 := by
  rw [restoring_formula]
  norm_num [graphJacobian, curveSlope, density, gravity, surfaceTension, amplitude]

/-- Curvature is genuinely nonlinear away from the flat-slope points. -/
theorem nonlinear_remainder_strictly_negative :
    remainder ![Real.pi / 4, 0] < 0 := by
  have ha := amplitude_pos
  have hg := surfaceTension_pos
  have hs : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  have hc : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  have slope_nonzero : curveSlope (Real.pi / 4) ≠ 0 := by
    unfold curveSlope
    exact mul_ne_zero (neg_ne_zero.mpr ha.ne') hs.ne'
  have hj : 1 < graphJacobian (Real.pi / 4) := by
    have hpos := graphJacobian_pos (Real.pi / 4)
    have hsq := graphJacobian_sq (Real.pi / 4)
    nlinarith [sq_pos_of_ne_zero slope_nonzero]
  have cube_gt : 1 < graphJacobian (Real.pi / 4) ^ 3 := by
    nlinarith [mul_pos (sub_pos.mpr hj) (sq_pos_of_pos (lt_trans zero_lt_one hj))]
  have reciprocal_lt : 1 / graphJacobian (Real.pi / 4) ^ 3 < 1 :=
    (div_lt_one (lt_trans zero_lt_one cube_gt)).mpr cube_gt
  rw [remainder_formula]
  simp only [Matrix.cons_val_zero]
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hg ha) hc) (sub_neg.mpr reciprocal_lt)

theorem candidate_in_common_tube (x : Point) :
    (-2 * amplitude ≤ candidate x ∧ candidate x ≤ 2 * amplitude) ∧
      ‖candidateSlope x‖ ≤ maxSlope :=
  ⟨candidate_height_tube x, candidateSlope_admitted x⟩

theorem transverse_unknown_slope_admitted :
    ‖(WithLp.toLp 2 ![0, maxSlope] : Horizontal)‖ ≤ maxSlope := by
  have square : ‖(WithLp.toLp 2 ![0, maxSlope] : Horizontal)‖ ^ 2 = maxSlope ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  exact (sq_le_sq₀ (norm_nonneg _) maxSlope_pos.le).mp square.le

/-- At a point where the candidate has zero slope and zero defect, an admitted
unknown slope transverse to the cosine still gives nonzero complete defect. -/
theorem transverse_unknown_slope_has_nonzero_defect :
    0 < ‖boundary (restoring (0 : Point)) (load (0 : Point))
      (WithLp.toLp 2 ![0, maxSlope] : Horizontal)‖ ^ 2 := by
  have square : ‖(WithLp.toLp 2 ![0, maxSlope] : Horizontal)‖ ^ 2 = maxSlope ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [restoring_at_origin, boundary_norm_sq, load_horizontal, load_vertical]
  simp only [smul_zero, add_zero, one_smul]
  rw [square]
  nlinarith [sq_pos_of_pos maxSlope_pos, sq_nonneg
    (1 - jacobian (WithLp.toLp 2 ![0, maxSlope] : Horizontal) * Real.cos ((0 : Point) 0))]

theorem two_component_unknown_slope_admitted :
    ‖(WithLp.toLp 2 ![maxSlope / 2, maxSlope / 2] : Horizontal)‖ ≤ maxSlope := by
  apply (sq_le_sq₀ (norm_nonneg _) maxSlope_pos.le).mp
  have square : ‖(WithLp.toLp 2 ![maxSlope / 2, maxSlope / 2] : Horizontal)‖ ^ 2 =
      maxSlope ^ 2 / 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    ring
  rw [square]
  nlinarith [sq_nonneg maxSlope]

theorem two_component_unknown_slope_cap :
    ‖boundary (restoring (0 : Point)) (load (0 : Point))
      (WithLp.toLp 2 ![maxSlope / 2, maxSlope / 2] : Horizontal)‖ ^ 2 ≤
      capSquared maxSlope (restoring (0 : Point)) (load (0 : Point)) :=
  boundary_norm_sq_le_cap maxSlope_pos.le _ _ _ two_component_unknown_slope_admitted

theorem unchanged_report_cap :
    (∫ x, capSquared maxSlope (restoring x) (load x) ∂area) ≤ (145 / 10 ^ 6 : ℝ) ^ 2 :=
  signed_normal_complete_cap

theorem numeric_korn_delta_margin :
    maxSlope ^ 2 + (2 * amplitude / depth) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
  norm_num [maxSlope, amplitude, depth]

/-- This is a comparison of constants only. Flat and graph Korn estimates
remain separate physical/analytic premises. -/
theorem numeric_korn_constant_comparison :
    2 * Real.sqrt ((depth + 2 * amplitude) / (depth - 2 * amplitude)) /
      (1 - 3 * (1 / 1000 : ℝ)) ≤ 3 := by
  apply Navier.Semantics.TractionCap.korn_bound_of_polynomial_margin
  · norm_num [depth, amplitude]
  · norm_num [depth, amplitude]
  · norm_num
  · norm_num
  · norm_num [depth, amplitude]

end

end Navier.Semantics.TractionCapStationaryRegressions

-- BEGIN EXACT PUBLIC AXIOM GUARDS

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.centered_probability_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.centered_probability_area

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.real_cosine_coefficient_has_half_square_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.real_cosine_coefficient_has_half_square_mean

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.reciprocal_remainder_at_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.reciprocal_remainder_at_zero

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.nonlinear_flux_derivative_at_flat_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.nonlinear_flux_derivative_at_flat_point

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.restoring_at_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.restoring_at_origin

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.nonlinear_remainder_strictly_negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.nonlinear_remainder_strictly_negative

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.candidate_in_common_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.candidate_in_common_tube

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.transverse_unknown_slope_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.transverse_unknown_slope_admitted

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.transverse_unknown_slope_has_nonzero_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.transverse_unknown_slope_has_nonzero_defect

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.two_component_unknown_slope_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.two_component_unknown_slope_admitted

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.two_component_unknown_slope_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.two_component_unknown_slope_cap

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.unchanged_report_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.unchanged_report_cap

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.numeric_korn_delta_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.numeric_korn_delta_margin

/-- info: 'Navier.Semantics.TractionCapStationaryRegressions.numeric_korn_constant_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryRegressions.numeric_korn_constant_comparison

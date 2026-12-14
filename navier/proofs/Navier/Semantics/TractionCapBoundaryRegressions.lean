import Navier.Semantics.TractionCapBoundary

/-! Boundary-cap regressions for load signs, mixed directions and full tubes.

The equality of two rotated load envelopes concerns the pointwise slope ball;
it does not assert symmetry of any nonlinear solution or zero height response.
-/

namespace Navier.Semantics.TractionCapBoundaryRegressions

open TractionCapBoundary

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private theorem first_axis_norm (s : ℝ) :
    ‖(WithLp.toLp 2 ![s, 0] : Horizontal)‖ = |s| := by
  have square : ‖(WithLp.toLp 2 ![s, 0] : Horizontal)‖ ^ 2 = s ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![s, 0] : Horizontal), abs_nonneg s, sq_abs s]

private theorem second_axis_norm (s : ℝ) :
    ‖(WithLp.toLp 2 ![0, s] : Horizontal)‖ = |s| := by
  have square : ‖(WithLp.toLp 2 ![0, s] : Horizontal)‖ ^ 2 = s ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![0, s] : Horizontal), abs_nonneg s, sq_abs s]

theorem zero_slope_cap (b : ℝ) (tau : Cartesian) :
    capSquared 0 b tau = ‖horizontal tau‖ ^ 2 + (b - tau 2) ^ 2 := by
  simp [capSquared, radiusJacobian]

theorem zero_slope_boundary (b : ℝ) (tau : Cartesian) :
    ‖boundary b tau 0‖ ^ 2 = capSquared 0 b tau := by
  rw [boundary_norm_sq, zero_slope_cap]
  simp [jacobian, radiusJacobian]

theorem zero_load_cap (M b : ℝ) : capSquared M b 0 = (1 + M ^ 2) * b ^ 2 := by
  rw [capSquared_expand, radiusJacobian_sq]
  simp [horizontal, first_axis_norm]

theorem zero_stress_cap (M : ℝ) (tau : Cartesian) :
    capSquared M 0 tau = (1 + M ^ 2) * ‖tau‖ ^ 2 := by
  rw [capSquared_expand, cartesian_norm_sq, radiusJacobian_sq]
  simp

theorem vertical_signed_load (M b t : ℝ) :
    capSquared M b (WithLp.toLp 2 ![0, 0, t]) =
      (M * |b|) ^ 2 + (b - radiusJacobian M * t) ^ 2 := by
  simp [capSquared, horizontal, first_axis_norm]

/-- Reversing a vertical Cartesian load changes the retained signed work. -/
theorem reversing_vertical_load (M b t : ℝ) :
    capSquared M b (WithLp.toLp 2 ![0, 0, -t]) -
      capSquared M b (WithLp.toLp 2 ![0, 0, t]) = 4 * b * radiusJacobian M * t := by
  rw [vertical_signed_load, vertical_signed_load]
  ring

/-- Even exact balance of the flat vertical stress leaves slope work for an
upward Cartesian vector on the unknown graph. -/
theorem upward_balanced_pressure_keeps_slope_work {M F : ℝ} (hM : 0 < M) (hF : 0 < F) :
    0 < capSquared M F (WithLp.toLp 2 ![0, 0, F]) := by
  rw [vertical_signed_load]
  have first : 0 < (M * |F|) ^ 2 := sq_pos_of_pos (mul_pos hM (abs_pos.mpr hF.ne'))
  exact add_pos_of_pos_of_nonneg first (sq_nonneg _)

theorem mixed_longitudinal_cross_term (M b t s : ℝ) :
    capSquared M b (WithLp.toLp 2 ![s, 0, t]) =
      capSquared M b (WithLp.toLp 2 ![0, 0, t]) + radiusJacobian M ^ 2 * s ^ 2 +
        2 * M * radiusJacobian M * |b| * |s| := by
  simp only [capSquared]
  simp [horizontal, first_axis_norm]
  simp only [add_sq, mul_pow, sq_abs]
  ring

/-- Rotation changes the horizontal direction, not the ball envelope. This
equality supplies no symmetry premise about the physical flow. -/
theorem mixed_transverse_same_ball_cap (M b t s : ℝ) :
    capSquared M b (WithLp.toLp 2 ![s, 0, t]) =
      capSquared M b (WithLp.toLp 2 ![0, s, t]) := by
  simp [capSquared, horizontal, first_axis_norm, second_axis_norm]

theorem mixed_cross_term_strictly_positive {M b s : ℝ} (hM : 0 < M)
    (hb : b ≠ 0) (hs : s ≠ 0) (t : ℝ) :
    capSquared M b (WithLp.toLp 2 ![0, 0, t]) + radiusJacobian M ^ 2 * s ^ 2 <
      capSquared M b (WithLp.toLp 2 ![s, 0, t]) := by
  rw [mixed_longitudinal_cross_term M b t s]
  have jacobian_pos : 0 < radiusJacobian M := lt_of_lt_of_le zero_lt_one (one_le_radiusJacobian M)
  have cross : 0 < 2 * M * radiusJacobian M * |b| * |s| := by positivity
  linarith

theorem two_component_slope_and_load (b : ℝ) :
    ‖boundary b (WithLp.toLp 2 ![2, -3, -4]) (WithLp.toLp 2 ![1, 1])‖ ^ 2 ≤
      capSquared 2 b (WithLp.toLp 2 ![2, -3, -4]) := by
  apply boundary_norm_sq_le_cap (by norm_num)
  have square : ‖(WithLp.toLp 2 ![1, 1] : Horizontal)‖ ^ 2 = 2 := by
    norm_num [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 1] : Horizontal)]

/-- A zero candidate-graph defect alone cannot certify the complete tube cap. -/
theorem candidate_graph_zero_defect_positive_tube_cap :
    boundary 1 (WithLp.toLp 2 ![0, 0, 1]) 0 = 0 ∧
      0 < capSquared 1 1 (WithLp.toLp 2 ![0, 0, 1]) := by
  constructor
  · ext i
    fin_cases i <;> norm_num [boundary, normal, jacobian, radiusJacobian]
  · exact upward_balanced_pressure_keeps_slope_work (by norm_num) (by norm_num)

/-- A separated cap can change under a reconstructed-pressure shift. Complete
pressure cancellation is a work identity and is not asserted by this cap. -/
theorem separated_cap_changes_with_pressure :
    capSquared 0 (0 - 0) 0 = 0 ∧ capSquared 0 (0 - 1) 0 = 1 := by
  constructor <;> rw [zero_load_cap] <;> norm_num

/-- A concrete admitted nonzero slope has nonzero defect even though the
same stress and load agree exactly on the candidate's flat graph. -/
theorem candidate_graph_zero_defect_nonzero_admitted_slope :
    boundary 1 (WithLp.toLp 2 ![0, 0, 1]) 0 = 0 ∧
      ‖(WithLp.toLp 2 ![1, 0] : Horizontal)‖ ≤ 1 ∧
      1 ≤ ‖boundary 1 (WithLp.toLp 2 ![0, 0, 1]) (WithLp.toLp 2 ![1, 0])‖ ^ 2 := by
  refine ⟨candidate_graph_zero_defect_positive_tube_cap.1, ?_, ?_⟩
  · simp [first_axis_norm]
  · have zero_horizontal : horizontal (WithLp.toLp 2 ![0, 0, 1]) = 0 := by
      ext i
      fin_cases i <;> simp [horizontal]
    rw [boundary_norm_sq, zero_horizontal]
    simp only [smul_zero, add_zero, one_smul, first_axis_norm, abs_one, one_pow]
    exact le_add_of_nonneg_right (sq_nonneg _)

end

end Navier.Semantics.TractionCapBoundaryRegressions

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.zero_slope_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.zero_slope_cap

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.zero_slope_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.zero_slope_boundary

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.zero_load_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.zero_load_cap

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.zero_stress_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.zero_stress_cap

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.vertical_signed_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.vertical_signed_load

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.reversing_vertical_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.reversing_vertical_load

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.upward_balanced_pressure_keeps_slope_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.upward_balanced_pressure_keeps_slope_work

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.mixed_longitudinal_cross_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.mixed_longitudinal_cross_term

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.mixed_transverse_same_ball_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.mixed_transverse_same_ball_cap

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.mixed_cross_term_strictly_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.mixed_cross_term_strictly_positive

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.two_component_slope_and_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.two_component_slope_and_load

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.candidate_graph_zero_defect_positive_tube_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.candidate_graph_zero_defect_positive_tube_cap

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.separated_cap_changes_with_pressure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.separated_cap_changes_with_pressure

/-- info: 'Navier.Semantics.TractionCapBoundaryRegressions.candidate_graph_zero_defect_nonzero_admitted_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapBoundaryRegressions.candidate_graph_zero_defect_nonzero_admitted_slope

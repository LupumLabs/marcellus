import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! The discrete transverse factor for periods `(2,3,5)` and physical spans `(4/5,6/5)`. -/

namespace Navier.Stokes3Analytic.Observation.HeatMixedViscousTransverse

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

noncomputable section

private def ay (y : ℝ) : ℝ := 4 * Real.pi * y / 15
private def az (z : ℝ) : ℝ := 6 * Real.pi * z / 25

private def square (y z : ℝ) : ℝ :=
  (25 / 4 : ℝ) * Real.sin (ay y) ^ 2 * Real.sinc (az z) ^ 2 +
    (25 / 9 : ℝ) * Real.sin (az z) ^ 2 * Real.sinc (ay y) ^ 2

private theorem cos_lower : (99 / 100 : ℝ) < Real.cos (Real.pi / 30) := by
  have upper : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
  have psq : Real.pi ^ 2 ≤ 16 := by
    nlinarith [mul_nonneg (show 0 ≤ 4 - Real.pi by linarith)
      (show 0 ≤ 4 + Real.pi by positivity)]
  have bound := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 30)
  nlinarith

private theorem ay_one_bounds : (5 / 6 : ℝ) < ay 1 ∧ ay 1 < 21 / 25 := by
  dsimp [ay]
  constructor <;> linarith [Real.pi_gt_d2, Real.pi_lt_d2]

private theorem az_one_bounds : (3 / 4 : ℝ) < az 1 ∧ az 1 < 19 / 25 := by
  dsimp [az]
  constructor <;> linarith [Real.pi_gt_d2, Real.pi_lt_d2]

private theorem mul_sinc (x : ℝ) : x * Real.sinc x = Real.sin x := by
  by_cases zero : x = 0
  · simp [zero]
  · rw [Real.sinc_of_ne_zero zero]
    field_simp

private theorem abs_sinc_le_inv {x : ℝ} (positive : 0 < x) :
    |Real.sinc x| ≤ 1 / x := by
  rw [Real.sinc_of_ne_zero positive.ne', abs_div, abs_of_pos positive]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one x) positive.le

private theorem square_of_abs_le {x c : ℝ} (bound : |x| ≤ c) : x ^ 2 ≤ c ^ 2 := by
  calc
    _ = |x| ^ 2 := (sq_abs x).symm
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg x) bound 2

private theorem sin_small_le (x : ℝ) (nonneg : 0 ≤ x)
    (upper : x ≤ Real.pi / 2 - Real.pi / 30) :
    Real.sin x ≤ Real.cos (Real.pi / 30) := by
  have result := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi / 2) ≤ x by linarith [Real.pi_pos])
    (show Real.pi / 2 - Real.pi / 30 ≤ Real.pi / 2 by linarith [Real.pi_pos]) upper
  simpa only [Real.sin_pi_div_two_sub] using result

private theorem abs_sin_axis (y : ℤ) :
    |Real.sin (ay (y : ℝ))| ≤ Real.cos (Real.pi / 30) := by
  let r : ℤ := (4 * y) % 15
  let n : ℤ := (4 * y) / 15
  have r_nonneg : 0 ≤ r := Int.emod_nonneg _ (by norm_num)
  have r_lt : r < 15 := Int.emod_lt_of_pos _ (by norm_num)
  have decomposition : (r : ℝ) + 15 * (n : ℝ) = 4 * (y : ℝ) := by
    exact_mod_cast Int.emod_add_mul_ediv (4 * y) 15
  have angle : ay (y : ℝ) = Real.pi * (r : ℝ) / 15 + (n : ℝ) * Real.pi := by
    dsimp [ay]
    linear_combination -Real.pi / 15 * decomposition
  rw [angle, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one,
    one_zpow, one_mul]
  have nonneg : 0 ≤ Real.pi * (r : ℝ) / 15 := by positivity
  have upper : Real.pi * (r : ℝ) / 15 ≤ Real.pi := by
    have cast_lt : (r : ℝ) < 15 := by exact_mod_cast r_lt
    nlinarith [Real.pi_pos]
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi nonneg upper)]
  by_cases low : r ≤ 7
  · apply sin_small_le _ nonneg
    have cast_low : (r : ℝ) ≤ 7 := by exact_mod_cast low
    nlinarith [Real.pi_pos]
  · have high : 8 ≤ r := by omega
    rw [← Real.sin_pi_sub (Real.pi * (r : ℝ) / 15)]
    apply sin_small_le _ (by linarith)
    have cast_high : 8 ≤ (r : ℝ) := by exact_mod_cast high
    nlinarith [Real.pi_pos]

private theorem abs_sinc_az_one : |Real.sinc (az 1)| ≤ (94 / 100 : ℝ) := by
  have bounds := az_one_bounds
  have positive : 0 < az 1 := by linarith [bounds.1]
  have upper : az 1 ≤ (4 / 5 : ℝ) := by linarith [bounds.2]
  have sine_nonneg : 0 ≤ Real.sin (az 1) :=
    Real.sin_nonneg_of_nonneg_of_le_pi positive.le (by
      dsimp [az]
      nlinarith [Real.pi_pos])
  rw [Real.sinc_of_ne_zero positive.ne', abs_div, abs_of_nonneg sine_nonneg,
    abs_of_pos positive]
  apply (div_le_iff₀ positive).mpr
  have remainder := Real.sin_bound (x := az 1) (by
    rw [abs_of_pos positive]
    exact upper.trans (by norm_num))
  rw [abs_of_pos positive] at remainder
  have sine_upper := (abs_le.mp remainder).2
  have square_lower : (3 / 4 : ℝ) ^ 2 ≤ az 1 ^ 2 :=
    pow_le_pow_left₀ (by norm_num) bounds.1.le 2
  have cube_lower : (9 / 16 : ℝ) * az 1 ≤ az 1 ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right square_lower positive.le]
  have cube_upper : az 1 ^ 3 ≤ (4 / 5 : ℝ) ^ 3 :=
    pow_le_pow_left₀ positive.le upper 3
  have fourth_upper : az 1 ^ 4 ≤ (64 / 125 : ℝ) * az 1 := by
    nlinarith [mul_le_mul_of_nonneg_right cube_upper positive.le]
  nlinarith

private theorem abs_sinc_az_ge_two (z : ℤ) (large : 2 ≤ z) :
    |Real.sinc (az (z : ℝ))| ≤ (2 / 3 : ℝ) := by
  have cast_large : (2 : ℝ) ≤ z := by exact_mod_cast large
  have base_positive : 0 < az 1 := by linarith [az_one_bounds.1]
  have scale : az (z : ℝ) = az 1 * (z : ℝ) := by dsimp [az]; ring
  have lower : (3 / 2 : ℝ) ≤ az (z : ℝ) := by
    rw [scale]
    nlinarith [mul_le_mul_of_nonneg_left cast_large base_positive.le, az_one_bounds.1]
  have positive : 0 < az (z : ℝ) := by linarith
  refine (abs_sinc_le_inv positive).trans ((div_le_iff₀ positive).mpr ?_)
  linarith

private theorem abs_sinc_az_pos (z : ℤ) (positive : 1 ≤ z) :
    |Real.sinc (az (z : ℝ))| ≤ (94 / 100 : ℝ) := by
  by_cases one : z = 1
  · simpa only [one, Int.cast_one] using abs_sinc_az_one
  · exact (abs_sinc_az_ge_two z (by omega)).trans (by norm_num)

private theorem abs_sinc_ay_ge_three (y : ℤ) (large : 3 ≤ y) :
    |Real.sinc (ay (y : ℝ))| ≤ (2 / 5 : ℝ) := by
  have cast_large : (3 : ℝ) ≤ y := by exact_mod_cast large
  have base_positive : 0 < ay 1 := by linarith [ay_one_bounds.1]
  have scale : ay (y : ℝ) = ay 1 * (y : ℝ) := by dsimp [ay]; ring
  have lower : (5 / 2 : ℝ) ≤ ay (y : ℝ) := by
    rw [scale]
    nlinarith [mul_le_mul_of_nonneg_left cast_large base_positive.le, ay_one_bounds.1]
  have positive : 0 < ay (y : ℝ) := by linarith
  refine (abs_sinc_le_inv positive).trans ((div_le_iff₀ positive).mpr ?_)
  linarith

private theorem abs_sinc_ay_ge_two (y : ℤ) (large : 2 ≤ y) :
    |Real.sinc (ay (y : ℝ))| ≤ (3 / 5 : ℝ) := by
  have cast_large : (2 : ℝ) ≤ y := by exact_mod_cast large
  have base_positive : 0 < ay 1 := by linarith [ay_one_bounds.1]
  have scale : ay (y : ℝ) = ay 1 * (y : ℝ) := by dsimp [ay]; ring
  have lower : (5 / 3 : ℝ) ≤ ay (y : ℝ) := by
    rw [scale]
    nlinarith [mul_le_mul_of_nonneg_left cast_large base_positive.le, ay_one_bounds.1]
  have positive : 0 < ay (y : ℝ) := by linarith
  refine (abs_sinc_le_inv positive).trans ((div_le_iff₀ positive).mpr ?_)
  linarith

private theorem sin_ay_one_sq : Real.sin (ay 1) ^ 2 ≤ (21 / 25 : ℝ) ^ 2 := by
  apply square_of_abs_le
  calc
    _ ≤ |ay 1| := Real.abs_sin_le_abs
    _ ≤ _ := by rw [abs_of_pos (by linarith [ay_one_bounds.1])]; exact ay_one_bounds.2.le

private theorem sin_az_one_sq : Real.sin (az 1) ^ 2 ≤ (19 / 25 : ℝ) ^ 2 := by
  apply square_of_abs_le
  calc
    _ ≤ |az 1| := Real.abs_sin_le_abs
    _ ≤ _ := by rw [abs_of_pos (by linarith [az_one_bounds.1])]; exact az_one_bounds.2.le

private theorem square_le_of_bounds {y z A B C D : ℝ}
    (sy : Real.sin (ay y) ^ 2 ≤ A) (sz : Real.sin (az z) ^ 2 ≤ B)
    (cy : Real.sinc (ay y) ^ 2 ≤ C) (cz : Real.sinc (az z) ^ 2 ≤ D)
    (a_nonneg : 0 ≤ A) (b_nonneg : 0 ≤ B) :
    square y z ≤ (25 / 4 : ℝ) * A * D + (25 / 9 : ℝ) * B * C := by
  have first := mul_le_mul sy cz (sq_nonneg _) a_nonneg
  have second := mul_le_mul sz cy (sq_nonneg _) b_nonneg
  dsimp [square]
  nlinarith

private theorem square_mixed_le (y z : ℤ) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    square (y : ℝ) (z : ℝ) ≤ (25 / 4 : ℝ) * (99 / 100 : ℝ) ^ 2 := by
  by_cases large_y : 3 ≤ y
  · refine (square_le_of_bounds (Real.sin_sq_le_one _) (Real.sin_sq_le_one _)
      (square_of_abs_le (abs_sinc_ay_ge_three y large_y))
      (square_of_abs_le (abs_sinc_az_pos z hz)) (by norm_num) (by norm_num)).trans ?_
    norm_num
  by_cases large_z : 2 ≤ z
  · refine (square_le_of_bounds (Real.sin_sq_le_one _) (Real.sin_sq_le_one _)
      (square_of_abs_le (Real.abs_sinc_le_one _))
      (square_of_abs_le (abs_sinc_az_ge_two z large_z)) (by norm_num) (by norm_num)).trans ?_
    norm_num
  have zone : z = 1 := by omega
  subst z
  rcases (show y = 1 ∨ y = 2 by omega) with yone | ytwo
  · subst y
    refine (square_le_of_bounds (by simpa using sin_ay_one_sq) (by simpa using sin_az_one_sq)
      (square_of_abs_le (Real.abs_sinc_le_one _))
      (by simpa using square_of_abs_le abs_sinc_az_one) (by norm_num) (by norm_num)).trans ?_
    norm_num
  · subst y
    refine (square_le_of_bounds (Real.sin_sq_le_one _) (by simpa using sin_az_one_sq)
      (square_of_abs_le (abs_sinc_ay_ge_two 2 (by norm_num)))
      (by simpa using square_of_abs_le abs_sinc_az_one) (by norm_num) (by norm_num)).trans ?_
    norm_num

private theorem square_le_nonneg (y z : ℤ) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    square (y : ℝ) (z : ℝ) ≤ (25 / 4 : ℝ) * Real.cos (Real.pi / 30) ^ 2 := by
  by_cases zzero : z = 0
  · subst z
    simpa [square, az] using
      mul_le_mul_of_nonneg_left (square_of_abs_le (abs_sin_axis y))
        (by norm_num : (0 : ℝ) ≤ 25 / 4)
  have cosine : (99 / 100 : ℝ) ^ 2 ≤ Real.cos (Real.pi / 30) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) cos_lower.le 2
  by_cases yzero : y = 0
  · subst y
    have sine := Real.sin_sq_le_one (az (z : ℝ))
    simp only [square, ay, Int.cast_zero, mul_zero, zero_div, Real.sin_zero,
      Real.sinc_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, zero_add]
    nlinarith
  exact (square_mixed_le y z (by omega) (by omega)).trans
    (mul_le_mul_of_nonneg_left cosine (by norm_num))

private theorem square_neg_left (y z : ℝ) : square (-y) z = square y z := by
  have angle : ay (-y) = -ay y := by dsimp [ay]; ring
  simp only [square, angle, Real.sin_neg, Real.sinc_neg, neg_sq]

private theorem square_neg_right (y z : ℝ) : square y (-z) = square y z := by
  have angle : az (-z) = -az z := by dsimp [az]; ring
  simp only [square, angle, Real.sin_neg, Real.sinc_neg, neg_sq]

private theorem square_integer_le (y z : ℤ) :
    square (y : ℝ) (z : ℝ) ≤ (25 / 4 : ℝ) * Real.cos (Real.pi / 30) ^ 2 := by
  by_cases hy : 0 ≤ y
  · by_cases hz : 0 ≤ z
    · exact square_le_nonneg y z hy hz
    · simpa only [Int.cast_neg, square_neg_right] using
        square_le_nonneg y (-z) hy (by omega)
  · by_cases hz : 0 ≤ z
    · simpa only [Int.cast_neg, square_neg_left] using
        square_le_nonneg (-y) z (by omega) hz
    · simpa only [Int.cast_neg, square_neg_left, square_neg_right] using
        square_le_nonneg (-y) (-z) (by omega) (by omega)

private theorem scaled_square (y z : ℝ) :
    ((2 * Real.pi * y / 3) ^ 2 + (2 * Real.pi * z / 5) ^ 2) *
      (Real.sinc (ay y) * Real.sinc (az z)) ^ 2 = square y z := by
  have yscale : (2 * Real.pi * y / 3) * Real.sinc (ay y) =
      (5 / 2 : ℝ) * Real.sin (ay y) := by
    calc
      _ = (5 / 2 : ℝ) * (ay y * Real.sinc (ay y)) := by dsimp [ay]; ring
      _ = _ := by rw [mul_sinc]
  have zscale : (2 * Real.pi * z / 5) * Real.sinc (az z) =
      (5 / 3 : ℝ) * Real.sin (az z) := by
    calc
      _ = (5 / 3 : ℝ) * (az z * Real.sinc (az z)) := by dsimp [az]; ring
      _ = _ := by rw [mul_sinc]
  calc
    _ = ((2 * Real.pi * y / 3) * Real.sinc (ay y)) ^ 2 * Real.sinc (az z) ^ 2 +
        ((2 * Real.pi * z / 5) * Real.sinc (az z)) ^ 2 * Real.sinc (ay y) ^ 2 := by ring
    _ = _ := by rw [yscale, zscale]; dsimp [square]; ring

/-- The squared transverse factor retains the physical periods and both zero axes. -/
theorem transverse_sq_le (y z : ℤ) :
    ((2 * Real.pi * (y : ℝ) / 3) ^ 2 + (2 * Real.pi * (z : ℝ) / 5) ^ 2) *
      (Real.sinc (4 * Real.pi * (y : ℝ) / 15) *
        Real.sinc (6 * Real.pi * (z : ℝ) / 25)) ^ 2 ≤
      (25 / 4 : ℝ) * Real.cos (Real.pi / 30) ^ 2 := by
  change ((2 * Real.pi * (y : ℝ) / 3) ^ 2 + (2 * Real.pi * (z : ℝ) / 5) ^ 2) *
    (Real.sinc (ay (y : ℝ)) * Real.sinc (az (z : ℝ))) ^ 2 ≤ _
  rw [scaled_square]
  exact square_integer_le y z

/-- The exact discrete ceiling for all signed integer transverse frequencies. -/
theorem transverse_le (y z : ℤ) :
    Real.sqrt ((2 * Real.pi * (y : ℝ) / 3) ^ 2 + (2 * Real.pi * (z : ℝ) / 5) ^ 2) *
      |Real.sinc (4 * Real.pi * (y : ℝ) / 15) *
        Real.sinc (6 * Real.pi * (z : ℝ) / 25)| ≤
      (5 / 2 : ℝ) * Real.cos (Real.pi / 30) := by
  have cosine : 0 ≤ Real.cos (Real.pi / 30) := by linarith [cos_lower]
  have bound := transverse_sq_le y z
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), sq_abs]
  nlinarith

/-- The transverse ceiling is attained on the y-axis at the integer pair `(2,0)`. -/
theorem transverse_two_zero :
    Real.sqrt ((2 * Real.pi * (2 : ℝ) / 3) ^ 2 + (2 * Real.pi * (0 : ℝ) / 5) ^ 2) *
      |Real.sinc (4 * Real.pi * (2 : ℝ) / 15) *
        Real.sinc (6 * Real.pi * (0 : ℝ) / 25)| =
      (5 / 2 : ℝ) * Real.cos (Real.pi / 30) := by
  have sine : Real.sin (ay 2) = Real.cos (Real.pi / 30) := by
    rw [show ay 2 = Real.pi / 30 + Real.pi / 2 by dsimp [ay]; ring,
      Real.sin_add_pi_div_two]
  have cosine : 0 ≤ Real.cos (Real.pi / 30) := by linarith [cos_lower]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), sq_abs]
  change ((2 * Real.pi * 2 / 3) ^ 2 + (2 * Real.pi * 0 / 5) ^ 2) *
    (Real.sinc (ay 2) * Real.sinc (az 0)) ^ 2 = _
  rw [scaled_square]
  simp [square, az, sine]
  ring

end

end Navier.Stokes3Analytic.Observation.HeatMixedViscousTransverse

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousTransverse.transverse_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousTransverse.transverse_sq_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousTransverse.transverse_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousTransverse.transverse_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousTransverse.transverse_two_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousTransverse.transverse_two_zero

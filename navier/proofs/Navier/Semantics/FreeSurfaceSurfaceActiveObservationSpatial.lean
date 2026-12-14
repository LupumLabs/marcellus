import Navier.Semantics.FreeSurfaceFiniteFootprint
import Navier.Semantics.FreeSurfaceModeKineticRegressions

/-! One centered physical detector for two original real modes. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial

open Set MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceModeFamilyRegressions FreeSurfaceModeKineticRegressions
open FreeSurfaceHorizontalRealization FreeSurfaceFiniteFootprint
open scoped BigOperators RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

def frequency (i : Fin 2) : Frequency := ![unitX, doubleY] i

def detector : Rectangle where
  lower := ![-(Real.pi / 4), -(Real.pi / 8)]
  upper := ![Real.pi / 4, Real.pi / 8]
  positive := by
    intro i
    fin_cases i <;> dsimp <;> nlinarith [Real.pi_pos]

def gain : ℝ := 4 / Real.pi
def row : PhaseVector := WithLp.toLp 2 ![gain, 0]

theorem gain_pos : 0 < gain := by unfold gain; positivity

private theorem centered_sine (n : ℤ) (nonzero : n ≠ 0) (a : ℝ) :
    sinWindow n (-a) a = 0 := by
  rw [sinWindow_nonzero n nonzero]
  simp only [mul_neg, Real.cos_neg, sub_self, zero_div]

private theorem centered_cosine_one :
    cosWindow 1 (-(Real.pi / 4)) (Real.pi / 4) = 2 * Real.sqrt 2 / Real.pi := by
  rw [cosWindow_nonzero 1 (by norm_num)]
  norm_num [Real.sin_pi_div_four]
  field_simp [Real.pi_ne_zero]
  ring

private theorem centered_cosine_two :
    cosWindow 2 (-(Real.pi / 8)) (Real.pi / 8) = 2 * Real.sqrt 2 / Real.pi := by
  rw [cosWindow_nonzero 2 (by norm_num)]
  norm_num [show (2 : ℝ) * (Real.pi / 8) = Real.pi / 4 by ring,
    show (2 : ℝ) * -(Real.pi / 8) = -(Real.pi / 4) by ring,
    Real.sin_pi_div_four]
  field_simp [Real.pi_ne_zero]
  ring

theorem detector_moment (i : Fin 2) : moment detector (frequency i).wavevector = row := by
  have hx : -(Real.pi / 4) < Real.pi / 4 := by nlinarith [Real.pi_pos]
  have hy : -(Real.pi / 8) < Real.pi / 8 := by nlinarith [Real.pi_pos]
  fin_cases i <;> apply PiLp.ext <;> intro j <;> fin_cases j <;>
    simp [moment, detector, frequency, unitX, doubleY, row, gain,
      cosWindow_zero hx, cosWindow_zero hy, sinWindow_zero,
      centered_sine 1 (by norm_num), centered_sine 2 (by norm_num),
      centered_cosine_one, centered_cosine_two]
  all_goals
    field_simp [Real.pi_ne_zero]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem row_norm : ‖row‖ = gain := by
  have square : ‖row‖ ^ 2 = gain ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [row, Real.norm_eq_abs]
  nlinarith [norm_nonneg row, gain_pos]

def field (a : Fin 2 → PhaseVector) (x : Horizontal) : ℝ :=
  height (frequency 0).wavevector (a 0) x + height (frequency 1).wavevector (a 1) x

def observation (a : Fin 2 → PhaseVector) : ℝ := detector.mean (field a)

theorem observation_denotes (a : Fin 2 → PhaseVector) :
    observation a = heightFunctional detector (frequency 0).wavevector (a 0) +
      heightFunctional detector (frequency 1).wavevector (a 1) := by
  unfold observation field
  change detector.mean (height (frequency 0).wavevector (a 0) +
    height (frequency 1).wavevector (a 1)) = _
  rw [Rectangle.mean_add detector (height_continuous _ _) (height_continuous _ _),
    mean_height, mean_height]

theorem observation_formula (a : Fin 2 → PhaseVector) :
    observation a = gain * (a 0 0 + a 1 0) := by
  rw [observation_denotes]
  simp [heightFunctional, detector_moment, row, PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem observation_difference (a b : Fin 2 → PhaseVector) :
    observation a - observation b = gain * ((a 0 0 - b 0 0) + (a 1 0 - b 1 0)) := by
  rw [observation_formula, observation_formula]
  ring

theorem observation_difference_bound (a b : Fin 2 → PhaseVector) :
    |observation a - observation b| ≤ gain * (‖a 0 - b 0‖ + ‖a 1 - b 1‖) := by
  have first : |a 0 0 - b 0 0| ≤ ‖a 0 - b 0‖ := by
    simpa only [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply] using PiLp.norm_apply_le (a 0 - b 0) 0
  have second : |a 1 0 - b 1 0| ≤ ‖a 1 - b 1‖ := by
    simpa only [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply] using PiLp.norm_apply_le (a 1 - b 1) 0
  rw [observation_difference, abs_mul, abs_of_pos gain_pos]
  exact mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add first second)) gain_pos.le

def rawPhase (c : ℝ) : PhaseVector := WithLp.toLp 2 ![c / Real.sqrt 2, 0]

theorem raw_field (H J : ℝ) (x : Horizontal) :
    field ![rawPhase H, rawPhase J] x = H * Real.cos (x 0) + J * Real.cos (2 * x 1) := by
  simp [field, height_apply, frequency, unitX, doubleY, angle, rawPhase]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]

theorem raw_observation (H J : ℝ) :
    detector.mean (fun x => H * Real.cos (x 0) + J * Real.cos (2 * x 1)) =
      (2 * Real.sqrt 2 / Real.pi) * (H + J) := by
  have same : (fun x => H * Real.cos (x 0) + J * Real.cos (2 * x 1)) =
      field ![rawPhase H, rawPhase J] := (funext (raw_field H J)).symm
  rw [same, ← observation, observation_formula]
  simp only [rawPhase, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold gain
  field_simp [Real.pi_ne_zero, Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

end
end Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial

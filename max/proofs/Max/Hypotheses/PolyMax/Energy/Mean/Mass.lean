import Max.Hypotheses.PolyMax.Energy.Mean.Kernel.Weight
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Three-dimensional mass of the quadratic weight -/

namespace Max.Hypotheses.PolyMax.Energy.Mean

open MeasureTheory Set
open scoped Real

set_option autoImplicit false
noncomputable section

variable {r : ℝ}

theorem weight_integrable (x : Space) (hr : 0 < r) : Integrable (weight x r) :=
  (weight_continuous x r).integrable_of_hasCompactSupport (weight_compact x hr)

private def radial (r t : ℝ) := 15 / (2*r^3) * max (1 - t^2/r^2) 0

private theorem radial_integral (hr : 0 < r) :
    (∫ t in Ioi (0:ℝ), t^2 * radial r t) = 1 := by
  let f (t : ℝ) := t^2 * (15 / (2*r^3) * (1 - t^2/r^2))
  let F (t : ℝ) := 15 / (2*r^3) * (t^3/3 - t^5/(5*r^2))
  have der (t : ℝ) : HasDerivAt F (f t) t := by
    convert! ((((hasDerivAt_pow 3 t).div_const 3).sub
      ((hasDerivAt_pow 5 t).div_const (5*r^2))).const_mul (15 / (2*r^3))) using 1
    norm_num [f]
    field_simp
  have van (t : ℝ) (ht : t ∉ Iic r) : t^2 * radial r t = 0 := by
    have e := (one_le_div (by positivity : 0 < r^2)).mpr
      (pow_le_pow_left₀ hr.le (le_of_not_ge ht) 2)
    rw [radial, max_eq_right (sub_nonpos.mpr e), mul_zero, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero van,
    Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
  refine (setIntegral_congr_fun measurableSet_Ioc (g := f) fun t ht => ?_).trans ?_
  · have e := (div_le_one (by positivity : 0 < r^2)).mpr (pow_le_pow_left₀ ht.1.le ht.2 2)
    rw [radial, max_eq_left (sub_nonneg.mpr e)]
  rw [← intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => der t) (Continuous.intervalIntegrable (by unfold f; fun_prop) _ _)]
  simp only [F]
  field_simp
  ring

theorem weight_mass (x : Space) (hr : 0 < r) : (∫ y, weight x r y) = 4 * π := by
  have eq : weight x r = fun y => radial r ‖y-x‖ := by
    ext y
    rw [weight, dist_comm, dist_eq_norm]
    rfl
  rw [eq, integral_sub_right_eq_self (fun y : Space => radial r ‖y‖) x,
    integral_fun_norm_addHaar, finrank_euclideanSpace_fin]
  simp only [Nat.reduceSub, smul_eq_mul, radial_integral hr]
  norm_num [Measure.real, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  ring

end
end Max.Hypotheses.PolyMax.Energy.Mean

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Max.Hypotheses.PolyMax.Balance.PowerKernel.Rolle

/-! # A complex disk for each real inverse-cube profile

The projected contribution of an equatorial source has the factor
(1+a t²)^(−3/2), where a is its inverse squared radius. On a disk
where a |t|² ≤ 1/2 the continuation stays on the principal branch
and its magnitude is bounded by four.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRadical

set_option autoImplicit false
noncomputable section

def profile (a : ℝ) (z : ℂ) := (1+(a:ℂ)*z^2)^((-(3/2):ℝ):ℂ)

variable {a : ℝ} {z : ℂ}

theorem real (ha : 0 ≤ a) (t : ℝ) :
    profile a t = (PowerKernel.value (3/2) a (t^2) : ℂ) := by
  rw [profile,PowerKernel.value,Complex.ofReal_cpow (by positivity),
    Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_pow]

theorem sqrt (ha : 0 ≤ a) (t : ℝ) :
    PowerKernel.value (3/2) a (t^2) = (Real.sqrt (1+a*t^2)^3)⁻¹ := by
  rw [PowerKernel.value,Real.rpow_neg (by positivity),Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem smooth (small : |a| * ‖z‖^2 ≤ 1/2) :
    DifferentiableAt ℂ (profile a) z := by
  have h : ‖(a:ℂ)*z^2‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
    linarith
  have g : AnalyticAt ℂ (fun u : ℂ => 1+(a:ℂ)*u^2) z := by fun_prop
  exact (g.cpow analyticAt_const (Complex.mem_slitPlane_of_norm_lt_one h)).differentiableAt

theorem bound (small : |a| * ‖z‖^2 ≤ 1/2) : ‖profile a z‖ ≤ 4 := by
  have low : 1/2 ≤ ‖1+(a:ℂ)*z^2‖ := by
    have h := norm_sub_norm_le (1:ℂ) (-((a:ℂ)*z^2))
    rw [norm_one,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,sub_neg_eq_add]
      at h
    linarith
  rw [profile,Complex.norm_cpow_real]
  refine (Real.rpow_le_rpow_of_nonpos (by norm_num) low (by norm_num)).trans ?_
  exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    (by norm_num : -(2:ℕ) ≤ -(3/2:ℝ))).trans (by norm_num [Real.rpow_neg])

theorem at_zero (a : ℝ) : profile a 0 = 1 := by simp [profile]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRadical

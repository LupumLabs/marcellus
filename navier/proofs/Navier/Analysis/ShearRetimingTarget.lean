import Navier.Analysis.ShearRetiming
import Navier.Analysis.ShearQuartic

/-!
#. Conditional target at one percent

The quartic coefficient refers to the reoptimized input. Neither selection
of a physical envelope nor its slope error, curvature or outside comparison
is inferred here from the finite polynomial. The implications apply pointwise
in the amplitude, so a uniform certificate can be reused down to zero.
-/

namespace Navier.Shear.Nonlinear

open Set Retiming

set_option autoImplicit false
noncomputable section

variable {F : ℝ → ℝ} {T e ε k K C : ℝ}

/-- The three remaining tests on the normalized envelope. The last one
requires a feasible comparison with *every* time in the complement. -/
structure Retiming.Target (F : ℝ → ℝ) (T e C : ℝ) : Prop where
  slope : |deriv F T - deriv G T - e * deriv quartic T| ≤ C * e^2
  curvature : Curvature F 0.62329 0.67330 8 10
  outside : Excludes F 0.62329 0.67330 e 0

/-- Keep the measured coefficient and slope error as separate inputs. The
reported time box guarantees more than 0.02499 units of room to the left. -/
theorem LinearPeak.retiming (peak : LinearPeak T) (he : 0 < e)
    (coefficient : -deriv quartic T ∈ Icc k K) (data : Target F T e C)
    (signal : 0 < k - C * e) (room : (K + C * e) * e ≤ 8 * 0.02499) :
    Bounds F 0.62329 0.67330 T e (k - C * e) (K + C * e) 8 10 := by
  have slope := data.slope
  rw [peak.stationary, sub_zero, abs_le] at slope
  refine ⟨Icc_subset_Icc (by norm_num) (by norm_num),
    ⟨by linarith [peak.time.1], by linarith [peak.time.2]⟩, he, signal,
    by norm_num, by norm_num, ?_, by linarith only [room, peak.time.1],
    data.curvature, data.outside⟩
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left coefficient.1 he.le, slope.2],
    by linarith only [mul_le_mul_of_nonneg_left coefficient.2 he.le, slope.1]⟩

/-- Conditional Theorem B throughout the amplitude range. The bounds on
the slope coefficient tighten as the amplitude shrinks. -/
theorem LinearPeak.retiming_target (peak : LinearPeak T) (hε : ε ∈ Ioc (0 : ℝ) 0.01)
    (coefficient : -deriv quartic T ∈ Icc 0.74845239 0.74845241) (data : Target F T (ε^2) 500) :
    Bounds F 0.62329 0.67330 T (ε^2) (0.74845239 - 500 * ε^2) (0.74845241 + 500 * ε^2) 8 10 := by
  have small := pow_le_pow_left₀ hε.1.le hε.2 2
  have pos := sq_pos_of_pos hε.1
  refine peak.retiming pos coefficient data (by linarith only [small]) ?_
  have cap : 0.74845241 + 500 * ε^2 ≤ 0.79845241 := by linarith only [small]
  linarith only [mul_le_mul_of_nonneg_right cap pos.le, small]

/-- Physical time advance and energy benefit at one percent under the
three envelope tests. The energy benefit is in units of detector energy. -/
theorem LinearPeak.retiming_one_percent (peak : LinearPeak T)
    (coefficient : -deriv quartic T ∈ Icc 0.74845239 0.74845241)
    (data : Target F T (0.01^2) 500) :
    ∃ p, Peak F 0.62329 0.67330 T (0.01^2) 0.69845239 0.79845241 8 10 p ∧
      T - p ∈ Icc 6.9845239e-6 9.980655125e-6 ∧
      sSup ((fun t => 0.01^2 * F t) '' Icc (0 : ℝ) 1) - 0.01^2 * F T ∈
        Icc 2.4391787054835605e-14 3.984539068967550625e-14 := by
  obtain ⟨p, hp⟩ := (peak.retiming_target (ε := 0.01) (by norm_num) coefficient data).peak
  rw [show (0.74845239 : ℝ) - 500 * 0.01^2 = 0.69845239 by norm_num,
    show (0.74845241 : ℝ) + 500 * 0.01^2 = 0.79845241 by norm_num] at hp
  refine ⟨p, hp, ?_, ?_⟩
  · convert hp.shift using 2 <;> norm_num
  · rw [hp.sup]
    convert hp.gain using 2 <;> norm_num

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.LinearPeak.retiming' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.LinearPeak.retiming

/-- info: 'Navier.Shear.Nonlinear.LinearPeak.retiming_target' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.LinearPeak.retiming_target

/-- info: 'Navier.Shear.Nonlinear.LinearPeak.retiming_one_percent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.LinearPeak.retiming_one_percent

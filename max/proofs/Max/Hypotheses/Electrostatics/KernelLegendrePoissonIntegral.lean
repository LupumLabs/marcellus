import Max.Hypotheses.Electrostatics.KernelCircleBasic
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Integration by parts against the Poisson kernel on an interval

The derivative of the inverse distance gives the Poisson weight. Multiplying
the inverse distance by a polynomial gives a first-order identity for moments.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude.Circle

set_option autoImplicit false
noncomputable section

open Polynomial

variable {r : ℝ} (hr : 0 < r) (hr' : r < 1)

namespace Legendre

def moment (hr : 0 < r) (hr' : r < 1) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ t in (-1:ℝ)..1, p.eval t * poisson r t
  map_add' p q := by
    simp only [eval_add, add_mul]
    apply intervalIntegral.integral_add
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
      exact p.continuousOn.mul (poisson_cont hr hr')
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
      exact q.continuousOn.mul (poisson_cont hr hr')
  map_smul' c p := by
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply, mul_assoc,
      intervalIntegral.integral_const_mul]

theorem moment_C_mul (c : ℝ) (p : ℝ[X]) :
    moment hr hr' (C c * p) = c * moment hr hr' p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

def transport (r : ℝ) (p : ℝ[X]) :=
  (C (1+r^2) - C (2*r)*X) * derivative p + C r * p

private def primitive (r : ℝ) (p : ℝ[X]) (t : ℝ) :=
  p.eval t * (1-r^2) / Real.sqrt (1+r^2-2*r*t)

include hr hr' in
private theorem primitive_deriv (p : ℝ[X]) (t : ℝ) (ht : t ≤ 1) :
    HasDerivAt (primitive r p) ((transport r p).eval t * poisson r t) t := by
  have pos := denom_pos hr hr' ht
  have sq := Real.sq_sqrt pos.le
  have ne := (Real.sqrt_pos.2 pos).ne'
  have hd : HasDerivAt (fun u => 1+r^2-2*r*u) (0-2*r*1) t :=
    (hasDerivAt_const t (1+r^2)).sub ((hasDerivAt_id' t).const_mul (2*r))
  convert ((p.hasDerivAt t).mul_const (1-r^2)).div (hd.sqrt pos.ne') ne using 1
  all_goals try rfl
  simp only [transport, eval_add, eval_mul, eval_sub, eval_C, eval_X, poisson]
  generalize Real.sqrt (1+r^2-2*r*t) = d at sq ne ⊢
  field_simp
  linear_combination -2 * (1-r^2) * (derivative p).eval t * sq

/-- First-order identity including both boundary terms. -/
theorem moment_transport (p : ℝ[X]) :
    moment hr hr' (transport r p) = (1+r)*p.eval 1 - (1-r)*p.eval (-1) := by
  have up : Real.sqrt (1+r^2-2*r*1) = 1-r := by
    rw [show 1+r^2-2*r*1 = (1-r)^2 by ring, Real.sqrt_sq (by linarith)]
  have lo : Real.sqrt (1+r^2-2*r*(-1)) = 1+r := by
    rw [show 1+r^2-2*r*(-1) = (1+r)^2 by ring, Real.sqrt_sq (by linarith)]
  change (∫ t in (-1:ℝ)..1, (transport r p).eval t * poisson r t) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := primitive r p)]
  · unfold primitive
    rw [up, lo]
    have ne : 1-r ≠ 0 := by linarith
    field_simp
    ring
  · rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact fun t ht => primitive_deriv hr hr' p t ht.2
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact (transport r p).continuousOn.mul (poisson_cont hr hr')

theorem moment_one : moment hr hr' 1 = 2 := by
  have h := moment_transport hr hr' 1
  rw [transport, derivative_one, mul_zero, zero_add, moment_C_mul, eval_one, eval_one] at h
  apply mul_left_cancel₀ hr.ne'
  linear_combination h

theorem moment_X : moment hr hr' X = 2*r := by
  have h := moment_transport hr hr' X
  rw [transport, derivative_X, mul_one, map_add, map_sub, ← mul_one (C (1+r^2)),
    moment_C_mul, moment_C_mul, moment_C_mul, moment_one, eval_X, eval_X] at h
  apply mul_left_cancel₀ hr.ne'
  linear_combination -h

end Legendre

theorem poisson_mass (hr : 0 < r) (hr' : r < 1) :
    (∫ t in (-1:ℝ)..1, poisson r t) = 2 := by
  simpa [Legendre.moment] using Legendre.moment_one hr hr'

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude.Circle

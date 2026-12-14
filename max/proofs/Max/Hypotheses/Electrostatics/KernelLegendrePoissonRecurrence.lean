import Max.Hypotheses.Electrostatics.KernelLegendrePoissonIntegral

/-! # Three-term recurrence for Poisson moments

The Legendre differential equation lowers degree by a first-order operator.
Testing the first-order moment identity on the flux of the lowered polynomial
relates the moments in three consecutive degrees.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude.Circle.Legendre

set_option autoImplicit false
noncomputable section

open Polynomial

def flux (p : ℝ[X]) := (1-X^2)*derivative p

def Eigen (m : ℕ) (p : ℝ[X]) : Prop :=
  derivative (flux p) = -(m : ℝ[X]) * (m+1) * p

private def lower (m : ℕ) (p : ℝ[X]) := flux p + (m : ℝ[X])*X*p

variable {m : ℕ} {p : ℝ[X]}

private theorem lower_eval (m : ℕ) (p : ℝ[X]) :
    (lower m p).eval 1 = m * p.eval 1 := by
  simp [lower, flux]

private theorem lower_deriv (h : Eigen m p) :
    derivative (lower m p) = (m : ℝ[X]) * (X * derivative p - (m:ℝ[X]) * p) := by
  rw [lower, map_add, show derivative (flux p) = _ from h,
    derivative_mul, derivative_mul, derivative_X, derivative_natCast]
  ring

private theorem flux_lower (h : Eigen m p) :
    flux (lower m p) = (m : ℝ[X]) * (X * lower m p - (m:ℝ[X]) * p) := by
  rw [flux, lower_deriv h]
  unfold lower flux
  ring

private theorem eigen_lower (h : Eigen (m+1) p) :
    Eigen m (lower (m+1) p) := by
  unfold Eigen
  rw [flux_lower h, derivative_mul, derivative_natCast, map_sub, derivative_mul, derivative_X,
    lower_deriv h, derivative_mul, derivative_natCast]
  unfold lower flux
  push_cast
  ring

private theorem eigen_zero (h : Eigen 0 p) : p = C (p.eval 1) := by
  have hz : flux p = 0 := by
    have eq := eq_C_of_derivative_eq_zero (p := flux p) (by simpa using (show
      derivative (flux p) = -(↑(0:ℕ) : ℝ[X]) * (↑(0:ℕ)+1) * p from h))
    have ev := congrArg (eval 1) eq
    rw [eval_C] at ev
    rw [eq, ← ev]
    simp [flux]
  have ne : (1-X^2 : ℝ[X]) ≠ 0 := fun eq => by
    have e := congrArg (eval 0) eq
    norm_num at e
  have eq := eq_C_of_derivative_eq_zero ((mul_eq_zero.mp hz).resolve_left ne)
  rw [eq, eval_C]

private theorem eigen_one (h : Eigen 1 p) : p = C (p.eval 1) * X := by
  have eq := flux_lower h
  rw [eigen_zero (eigen_lower (m := 0) h), lower_eval] at eq
  simp only [Nat.zero_add, Nat.cast_one, one_mul, flux, derivative_C, mul_zero] at eq
  rw [mul_comm]
  linear_combination eq

variable {r : ℝ} (hr : 0 < r) (hr' : r < 1)

private theorem recurrence (h : Eigen (m+1) p) :
    r * (moment hr hr' (lower m (lower (m+1) p)) +
      m * ((m:ℝ)+1) * moment hr hr' p) =
    m * (1+r^2) * moment hr hr' (lower (m+1) p) := by
  let q := lower (m+1) p
  have iden : transport r (flux q) =
      C ((m:ℝ)+1) * (C r * (lower m q + C (m*((m:ℝ)+1)) * p) -
        C (m*(1+r^2)) * q) := by
    have eq : derivative (flux q) = -(m:ℝ[X]) * (m+1) * q := eigen_lower h
    rw [transport, eq, lower]
    dsimp only [q]
    rw [flux_lower h]
    simp only [map_add, map_one, map_mul, map_natCast, map_pow, map_ofNat, Nat.cast_succ]
    ring
  have eq := moment_transport hr hr' (flux q)
  rw [iden, moment_C_mul, map_sub, moment_C_mul, map_add,
    moment_C_mul, moment_C_mul] at eq
  have zero : (flux q).eval 1 = 0 := by simp [flux]
  have zero' : (flux q).eval (-1) = 0 := by simp [flux]
  rw [zero, zero', mul_zero, mul_zero, sub_zero] at eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by positivity))

theorem moment_eigen (m : ℕ) (p : ℝ[X]) (h : Eigen m p) :
    moment hr hr' p = 2 * r^m * p.eval 1 := by
  induction m using Nat.strong_induction_on generalizing p with
  | h m ih =>
    match m with
    | 0 =>
      rw [eigen_zero h, ← mul_one (C (p.eval 1)), moment_C_mul, moment_one, eval_mul,
        eval_C, eval_one]
      ring
    | 1 =>
      rw [eigen_one h, moment_C_mul, moment_X, eval_mul, eval_C, eval_X]
      ring
    | k+2 =>
      have eq := recurrence hr hr' h
      rw [ih k (by omega) _ (eigen_lower (eigen_lower h)),
        ih (k+1) (by omega) _ (eigen_lower h), lower_eval, lower_eval] at eq
      apply mul_left_cancel₀ (show r * ((k:ℝ)+1) * (k+2) ≠ 0 by positivity)
      push_cast at eq
      linear_combination eq

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude.Circle.Legendre

import Max.Hypotheses.Electrostatics.KernelLegendrePoissonRecurrence

/-! # Normalized Legendre polynomials for Gram certificates

Raising by one degree preserves the value at the pole. The flux identity
for the raised polynomial gives both the Legendre equation and the
three-term recurrence used to evaluate the Gram form.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Certificate

set_option autoImplicit false
noncomputable section

open Polynomial Latitude.Circle.Legendre

/-- Legendre polynomials normalized to take the value one at one. -/
def poly : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => X * poly n - C (((n:ℝ)+1)⁻¹) * flux (poly n)

theorem poly_zero : poly 0 = 1 := by rw [poly]

theorem poly_first : poly 1 = X := by simp [poly, flux]

theorem poly_one (n : ℕ) : (poly n).eval 1 = 1 := by
  induction n with
  | zero => simp [poly_zero]
  | succ n ih => simp [poly, flux, ih]

theorem poly_degree (n : ℕ) : (poly n).natDegree ≤ n := by
  induction n with
  | zero => simp [poly_zero]
  | succ n ih =>
    cases n with
    | zero => simp [poly_first]
    | succ n =>
      rw [poly]
      refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_)
        ((natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)))
      · rw [natDegree_X]
        omega
      · have : (1-X^2 : ℝ[X]).natDegree ≤ 2 := (natDegree_sub_le _ _).trans (by simp)
        rw [natDegree_derivative]
        omega

private theorem raised (n : ℕ) :
    ((n:ℝ[X])+1) * poly (n+1) = (n+1:ℝ[X]) * (X * poly n) - flux (poly n) := by
  have inv : ((n:ℝ[X])+1) * C (((n:ℝ)+1)⁻¹) = 1 := by
    rw [← map_natCast C, ← map_one C, ← map_add, ← map_mul,
      mul_inv_cancel₀ (by positivity), map_one]
  rw [poly, mul_sub, ← mul_assoc _ (C _) _, inv, one_mul]

private theorem raised_derivative {n : ℕ} (h : Eigen n (poly n)) :
    derivative (poly (n+1)) = X * derivative (poly n) + ((n:ℝ[X])+1) * poly n := by
  have eq := congrArg derivative (raised n)
  unfold Eigen at h
  rw [derivative_mul, map_add, derivative_natCast, derivative_one, map_sub,
    derivative_mul, map_add, derivative_natCast, derivative_one, derivative_mul,
    derivative_X, h] at eq
  apply mul_left_cancel₀ (show (n:ℝ[X])+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
  linear_combination eq

private theorem raised_flux {n : ℕ} (h : Eigen n (poly n)) :
    flux (poly (n+1)) = ((n:ℝ[X])+1) * (poly n - X * poly (n+1)) := by
  rw [flux, raised_derivative h]
  have eq := raised n
  unfold flux at eq
  linear_combination X * eq

theorem poly_eigen (n : ℕ) : Eigen n (poly n) := by
  induction n with
  | zero => simp [Eigen, flux, poly_zero]
  | succ n ih =>
    rw [Eigen, raised_flux ih, derivative_mul, map_add, derivative_natCast, derivative_one,
      map_sub, derivative_mul, derivative_X, raised_derivative ih, Nat.cast_succ]
    have eq := raised n
    unfold flux at eq
    linear_combination ((n:ℝ[X])+1) * eq

theorem poly_step (k : ℕ) (x : ℝ) :
    ((k:ℝ)+2) * (poly (k+2)).eval x =
      (2*k+3)*x*(poly (k+1)).eval x - (k+1)*(poly k).eval x := by
  have eq := raised (k+1)
  rw [raised_flux (poly_eigen k)] at eq
  have ev := congrArg (eval x) eq
  simp only [eval_mul, eval_add, eval_natCast, eval_one, eval_sub, eval_X, Nat.cast_succ] at ev
  linear_combination ev

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Certificate

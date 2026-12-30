import Max.Hypotheses.Electrostatics.PolarGap

/-! # Legendre norms and pointwise bounds

Orthogonality integrates the derivative of `(X+c)p²` exactly. The resulting
endpoint identities normalize the square integral and identify the two
endpoint magnitudes. The Legendre equation bounds the energy between them.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open Polynomial Latitude.Circle.Legendre

variable {d : ℕ} {p : ℝ[X]}

/-- Every polynomial solution inherits the degree bound and orthogonality
of the monic Legendre polynomial, including the zero solution. -/
theorem eigen_spec (hp : Eigen d p) :
    p.natDegree ≤ d ∧ ∀ q : ℝ[X], q.natDegree < d →
      (∫ a in (-1:ℝ)..1, (q*p).eval a) = 0 := by
  obtain ⟨P, deg, monic, eig, orth⟩ := exists_monic d
  obtain ⟨c, rfl⟩ := proportional hp eig (Meridian.Tail.pole_ne_zero eig monic.ne_zero)
  refine ⟨(natDegree_smul_le _ _).trans deg.le, fun q dq => ?_⟩
  simp only [mul_smul_comm, eval_smul, smul_eq_mul, intervalIntegral.integral_const_mul,
    orth q dq, mul_zero]

private theorem shifted_orthogonal (hp : Eigen d p) (c : ℝ) :
    (∫ a in (-1:ℝ)..1, (((X+C c)*derivative p - C (d:ℝ)*p)*p).eval a) = 0 := by
  obtain ⟨deg, orth⟩ := eigen_spec hp
  cases d with
  | zero => simp [derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero deg)]
  | succ n =>
    have dd : (derivative p).natDegree ≤ n := by rw [natDegree_derivative]; omega
    have low : (X + C c).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
    have bound : ((X+C c)*derivative p - C (↑(n+1:ℕ):ℝ)*p).natDegree ≤ n+1 :=
      (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by omega))
        ((natDegree_C_mul_le _ _).trans deg))
    apply orth
    apply Nat.lt_succ_of_le
    apply natDegree_le_pred bound
    rw [add_mul, coeff_sub, coeff_add, coeff_X_mul, coeff_derivative, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le dd), coeff_C_mul, Nat.cast_succ]
    ring

private theorem endpoint_identity (hp : Eigen d p) (c : ℝ) :
    (2*(d:ℝ)+1) * (∫ a in (-1:ℝ)..1, (p*p).eval a) =
      (1+c) * p.eval 1 ^ 2 - (-1+c) * p.eval (-1) ^ 2 := by
  let q := ((X+C c)*derivative p - C (d:ℝ)*p)*p
  let F := (X+C c)*(p*p)
  have deriv (t : ℝ) : (derivative F).eval t =
      (2*(d:ℝ)+1)*(p*p).eval t + 2*q.eval t := by
    simp only [F, derivative_mul, map_add, derivative_X, derivative_C, q, eval_add,
      eval_sub, eval_mul, eval_X, eval_C, eval_one, eval_zero]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1:ℝ)) (b := 1)
    (f := fun t => F.eval t) (fun t _ => F.hasDerivAt t)
    ((derivative F).continuous.intervalIntegrable _ _)
  simp_rw [deriv] at h
  rw [intervalIntegral.integral_add (f := fun t => (2*(d:ℝ)+1)*(p*p).eval t)
    (g := fun t => 2*q.eval t)
    ((continuous_const.mul (p*p).continuous).intervalIntegrable _ _)
    ((continuous_const.mul q.continuous).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    shifted_orthogonal hp c, mul_zero, add_zero] at h
  simpa only [F, eval_mul, eval_add, eval_C, eval_X, sq] using h

/-- The square integral for the uniform probability measure on the interval. -/
theorem eigen_norm (hp : Eigen d p) :
    (∫ a in (-1:ℝ)..1, (p*p).eval a) / 2 = p.eval 1 ^ 2 / (2*(d:ℝ)+1) := by
  rw [div_eq_div_iff (by norm_num) (by positivity)]
  linear_combination endpoint_identity hp 1

private def energy (d : ℕ) (p : ℝ[X]) : ℝ[X] :=
  (d:ℝ[X])*((d:ℝ[X])+1)*(p*p) + (1-X^2)*(derivative p)^2

private theorem energy_deriv (hp : Eigen d p) (t : ℝ) :
    (derivative (energy d p)).eval t = 2*t*((derivative p).eval t)^2 := by
  have h := congrArg (eval t) (show derivative (flux p) = _ from hp)
  simp only [energy, flux, map_add, map_sub, derivative_mul, derivative_natCast, derivative_pow,
    derivative_one, derivative_X, eval_add, eval_sub, eval_mul, eval_natCast, eval_neg,
    eval_X, eval_one, eval_zero, eval_C, eval_pow] at h ⊢
  norm_num at h ⊢
  linear_combination 2 * (derivative p).eval t * h

private theorem energy_le_endpoint (hp : Eigen d p) {a : ℝ} (ha : a ∈ Set.Icc (-1:ℝ) 1) :
    (energy d p).eval a ≤ (energy d p).eval 1 := by
  have diff (b : ℝ) : (energy d p).eval b - (energy d p).eval a =
      ∫ t in a..b, (derivative (energy d p)).eval t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => (energy d p).eval t)
      (fun t _ => (energy d p).hasDerivAt t)
      ((derivative (energy d p)).continuous.intervalIntegrable _ _)).symm
  rcases le_total 0 a with pos | neg
  · rw [← sub_nonneg, diff]
    apply intervalIntegral.integral_nonneg ha.2
    intro t ht
    rw [energy_deriv hp]
    exact mul_nonneg (mul_nonneg (by norm_num) (pos.trans ht.1)) (sq_nonneg _)
  · have ends : p.eval (-1)^2 = p.eval 1^2 := by
      linear_combination (endpoint_identity hp 1 - endpoint_identity hp (-1))/2
    have eq : (energy d p).eval 1 = (energy d p).eval (-1) := by
      simp [energy, ← sq, ends]
    rw [eq, ← sub_nonneg, diff, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg ha.1
    intro t ht
    rw [energy_deriv hp]
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (ht.2.trans neg)) (sq_nonneg _))

/-- A Legendre eigenpolynomial reaches its largest absolute value at the pole. -/
theorem eigen_bound (hp : Eigen d p) {a : ℝ} (ha : a ∈ Set.Icc (-1:ℝ) 1) :
    |p.eval a| ≤ |p.eval 1| := by
  by_cases hd : d = 0
  · subst d
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (eigen_spec hp).1), eval_C, eval_C]
  have pos : 0 < (d:ℝ)*((d:ℝ)+1) := by positivity
  have h := energy_le_endpoint hp ha
  simp only [energy, eval_add, eval_mul, eval_natCast, eval_sub, eval_one, eval_pow, eval_X,
    one_pow, sub_self, zero_mul, add_zero, ← sq] at h
  apply sq_le_sq.mp
  apply le_of_mul_le_mul_left _ pos
  exact (le_add_of_nonneg_right (mul_nonneg (by nlinarith [ha.1, ha.2] : 0 ≤ 1-a^2)
    (sq_nonneg ((derivative p).eval a)))).trans h

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

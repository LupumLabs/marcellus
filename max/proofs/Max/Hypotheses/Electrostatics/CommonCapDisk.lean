import Max.Hypotheses.Electrostatics.CommonCapAnalytic
import Max.Hypotheses.Electrostatics.CommonCapInner
import Max.Hypotheses.Electrostatics.CommonCapPair

/-! # Complex growth of the outer density under radial damping -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open Polynomial Finset

variable {μ ν : ℝ[X] →ₗ[ℝ] ℝ} {D : ℕ}

private theorem disk_in_ellipse {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1)
    {z : ℂ} (hz : ‖z - (x:ℂ)‖ ≤ 1/8) :
    ‖z - 1‖ + ‖z + 1‖ ≤ (7:ℝ)/4 + (7/4:ℝ)⁻¹ := by
  have a := norm_sub_le (z - (x:ℂ)) ((1-x:ℝ):ℂ)
  have b := norm_add_le (z - (x:ℂ)) ((x+1:ℝ):ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.2),
    Complex.ofReal_sub, Complex.ofReal_one, sub_sub_sub_cancel_right] at a
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1] : 0 ≤ x+1),
    Complex.ofReal_add, Complex.ofReal_one, ← add_assoc, sub_add_cancel] at b
  linarith

private theorem mode_disk {z : ℂ}
    (hz : ‖z - 1‖ + ‖z + 1‖ ≤ (7:ℝ)/4 + (7/4:ℝ)⁻¹)
    {d : ℕ} (row : |μ (normalized d)| ≤ (1/2:ℝ)^d) :
    ‖aeval z (mode μ d)‖ ≤ (2*(d:ℝ)+1) * (7/8)^d := by
  have eq : mode μ d = ((2*(d:ℝ)+1) * μ (normalized d)) • normalized d := by
    apply Polynomial.funext
    intro x
    rw [mode_eval, eval_smul, smul_eq_mul]
  have h := norm_aeval_le_ellipse (eigen_spec (normalized_spec d).1).1
    (fun _ hx => normalized_le d hx) (by norm_num) hz
  rw [eq, map_smul, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2*(d:ℝ)+1)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left row (by positivity)) h
    (norm_nonneg _) (by positivity)).trans ?_
  rw [one_mul, mul_assoc, ← mul_pow]
  norm_num

private theorem series_bound (n : ℕ) :
    ∑ d ∈ range n, (2*(d:ℝ)+1) * (7/8:ℝ)^d ≤ 120 := by
  have eq : (∑ d ∈ range n, (2*(d:ℝ)+1) * (7/8:ℝ)^d) +
      (16*(n:ℝ)+120)*(7/8)^n = 120 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, Nat.cast_succ, pow_succ]
      linarith
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ (16*(n:ℝ)+120)*(7/8)^n)).trans eq.le

/-- The radius of each disk and the bound are independent of the degree
and both masses. -/
theorem Completed.half_disk {b : ℝ} (pair : Completed μ ν (1/2) b D) (hb : b ≤ 1)
    (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) (z : ℂ) (hz : ‖z - (x:ℂ)‖ ≤ 1/8) :
    ‖aeval z (density μ D)‖ ≤ 128 := by
  rw [density, map_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun d hd =>
    mode_disk (disk_in_ellipse hx hz)
      (pair.damped (by norm_num) hb d (Nat.le_of_lt_succ (mem_range.mp hd)))).trans ?_)
  exact (series_bound _).trans (by norm_num)

/-- The inner gap gives a lower bound somewhere on the interval. Radial
damping propagates it to a Taylor coefficient at the pole. -/
theorem Completed.half_coeff {h : ℝ} {n m : ℕ} (pair : Completed μ ν (1/2) (1-h) D)
    (hh : 0 < h) (hu : h ≤ 1) (size : 16 ≤ (n:ℝ)^2*h) (hn : 4 ≤ n)
    (budget : 2*n ≤ D) (hm : m = 2^68 * n) :
    (∃ i ≤ m, 1 ≤ (2:ℝ)^m * |((density μ D).comp (1-X)).coeff i|) ∧
      ∀ j, |((density μ D).comp (1-X)).coeff j| ≤ 128 * (8:ℝ)^j :=
  exists_large_pole_coeff (pair.half_disk (by linarith))
    (inner_gap hh hu size hn budget pair.inner pair.mass pair.rows) hn hm

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

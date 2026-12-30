import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalTail

/-! # Derivatives of a signed inverse-cube expansion

The derivative series is summed directly using a telescoping finite
identity. No interchange of a limit with spatial differentiation is
needed. Only real nonnegative defects strictly below one occur here.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesDerivative

open RayRationalSeries Conditioned.InvCube Finset Filter Topology
set_option autoImplicit false
noncomputable section

variable {x : ℝ}

theorem decay (p : 0 ≤ x) (lt : x < 1) :
    Tendsto (fun j => last j x) atTop (𝓝 0) := by
  have large : Tendsto (fun n : ℕ => (5:ℝ) * (n^2 * x^n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one 2 p lt).const_mul 5
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds large
  · exact Eventually.of_forall fun j => mul_nonneg
      (mul_nonneg (by positivity) (coeff_pos j).le) (pow_nonneg p j)
  filter_upwards [eventually_ge_atTop 1] with j hj
  have a : (1:ℝ) ≤ j := by exact_mod_cast hj
  rw [last,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg p j)
  refine (mul_le_mul_of_nonneg_left (RayRationalTail.coefficient j)
    (by positivity : 0 ≤ (j:ℝ)+3/2)).trans ?_
  nlinarith

def change (j : ℕ) (x : ℝ) := coeff (j+1) * ((j:ℝ)+1) * x^j

theorem telescope (N m : ℕ) (x : ℝ) :
    (1-x) * ∑ j ∈ range m, change (j+N) x =
      3/2 * ∑ j ∈ range m, coeff (j+(N+1)) * x^(j+(N+1)) +
        last N x - last (m+N) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ,mul_add,ih]
    rw [show m+(N+1) = m+N+1 by omega,show m+1+N = m+N+1 by omega]
    simp only [change,last,Nat.cast_succ,pow_succ]
    linear_combination (x^(m+N)) * recurrence (m+N)

theorem summed (p : 0 ≤ x) (lt : x < 1) (N : ℕ) :
    HasSum (fun j => change (j+N) x) (deriv (RayRationalSeries.residual N) x) := by
  have h := (slope lt).sub (polynomial lt N)
  have diff : deriv (RayRationalSeries.residual N) x =
      (3/2 * RayRationalSeries.residual N x + last N x)/(1-x) := by
    rw [show RayRationalSeries.residual N = value - truncation (N+1) by rfl,
      h.deriv,Pi.sub_apply]
    ring
  have t := (((tail (N+1) p lt).tendsto_sum_nat.const_mul (3/2)).add_const
    (last N x)).sub ((decay p lt).comp (tendsto_add_atTop_nat N))
  have good (j : ℕ) : 0 ≤ change (j+N) x :=
    mul_nonneg (mul_nonneg (coeff_pos _).le (by positivity)) (pow_nonneg p _)
  rw [hasSum_iff_tendsto_nat_of_nonneg good,diff]
  rw [sub_zero] at t
  refine (t.div_const (1-x)).congr' (Eventually.of_forall fun m => ?_)
  change _ / _ = ∑ j ∈ range m, change (j+N) x
  rw [div_eq_iff (sub_pos.mpr lt).ne']
  exact (telescope N m x).symm.trans (mul_comm ..)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesDerivative

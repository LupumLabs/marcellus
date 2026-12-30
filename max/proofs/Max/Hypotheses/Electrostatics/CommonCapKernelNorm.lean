import Max.Hypotheses.Electrostatics.CommonCapLocalization

/-! # Point evaluation and the squared norm on a short interval -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open Polynomial Finset

private theorem diagonal_le {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) (N : ℕ) :
    (density (leval x) N).eval x ≤ ((N:ℝ)+1)^2 := by
  rw [density, eval_finsetSum, ← Nat.cast_succ, ← sum_mode_weights]
  refine sum_le_sum fun d _ => ?_
  have hp := (basis_spec d).2.2.1
  have ne := Meridian.Tail.pole_ne_zero hp (basis_spec d).2.1.ne_zero
  rw [mode, pair_apply, eigen_norm hp, eval_smul, smul_eq_mul, leval_apply, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  rw [mul_div_cancel₀ _ (by positivity : 2*(d:ℝ)+1 ≠ 0), ← sq]
  exact sq_le_sq.mpr (eigen_bound hp hx)

/-- The reproducing kernel gives the norm of point evaluation on a degree band. -/
theorem cap_eval_sq_le {N : ℕ} {q : ℝ[X]} (deg : q.natDegree ≤ N)
    {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    q.eval x ^ 2 ≤ ((N:ℝ)+1)^2 * mean (q^2) := by
  let K := density (leval x) N
  let c := ((N:ℝ)+1)^2
  have pos : 0 < c := by unfold c; positivity
  have repro (p : ℝ[X]) (dp : p.natDegree ≤ N) : mean (p*K) = p.eval x := by
    rw [mean_apply, ← density_exact (leval x) N p dp, leval_apply]
  have upper : mean (K^2) ≤ c := by
    rw [sq, repro K (density_degree _ _)]
    exact diagonal_le hx N
  have bound : mean ((2*c*q.eval x) • (q*K)) ≤
      mean ((c^2) • q^2 + (q.eval x ^ 2) • K^2) := by
    apply mean_mono
    intro y _
    simp only [eval_add, eval_smul, smul_eq_mul, eval_mul, eval_pow]
    linarith only [sq_nonneg (c*q.eval y - q.eval x*K.eval y)]
  rw [map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    repro q deg] at bound
  change _ ≤ c * _
  apply le_of_mul_le_mul_left _ pos
  linarith only [bound, mul_le_mul_of_nonneg_left upper (sq_nonneg (q.eval x))]

private theorem mean_rescale {h : ℝ} (hh : 0 < h) (p : ℝ[X]) :
    h/512 * mean ((p.comp (C (h/512)*X + C (1-h/512)))^2) =
      (∫ x in (1-h/256)..1, (p^2).eval x) / 2 := by
  have pos : 0 < h/512 := by positivity
  rw [mean_apply, ← pow_comp]
  simp only [eval_comp, eval_add, eval_C, eval_mul, eval_X]
  rw [intervalIntegral.integral_comp_mul_add (fun x => (p^2).eval x) pos.ne',
    show h/512*(-1)+(1-h/512) = 1-h/256 by ring,
    show h/512*1+(1-h/512) = 1 by ring, smul_eq_mul]
  field_simp

/-- On the shorter interval the power of the kernel costs at most a
factor of two per copy. -/
theorem cap_norm_le {h : ℝ} {p H : ℝ[X]} (hh : 0 < h) (hu : h ≤ 1)
    (big : ∀ x ∈ Set.Icc (1-h/256) 1, 1/2 ≤ H.eval x) (k : ℕ) :
    h/512 * mean ((p.comp (C (h/512)*X + C (1-h/512)))^2) ≤
      ((2:ℝ)^k)^2 * mean ((p * H^k)^2) := by
  let A := (p * H^k)^2
  have short : (∫ x in (1-h/256)..1, (p^2).eval x) ≤
      ∫ x in (1-h/256)..1, (2^k:ℝ)^2 * A.eval x := by
    refine intervalIntegral.integral_mono_on (by linarith)
      ((p^2).continuous.intervalIntegrable _ _)
      ((continuous_const.mul A.continuous).intervalIntegrable _ _) fun x hx => ?_
    simp only [A, eval_pow, eval_mul]
    rw [mul_pow (p.eval x), mul_left_comm, ← mul_pow, ← mul_pow (2:ℝ) (H.eval x)]
    apply le_mul_of_one_le_right (sq_nonneg _)
    apply one_le_pow₀
    apply one_le_pow₀
    linarith [big x hx]
  have full : (∫ x in (1-h/256)..1, A.eval x) ≤ ∫ x in (-1:ℝ)..1, A.eval x := by
    refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
      (Filter.Eventually.of_forall fun x => ?_) (A.continuous.intervalIntegrable _ _)
    change 0 ≤ ((p * H^k)^2).eval x
    rw [eval_pow]
    exact sq_nonneg _
  rw [intervalIntegral.integral_const_mul] at short
  rw [mean_rescale hh, mean_apply, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (short.trans (mul_le_mul_of_nonneg_left full (sq_nonneg _))) (by norm_num)

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

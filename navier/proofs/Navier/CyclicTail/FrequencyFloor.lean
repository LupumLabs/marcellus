import Navier.CyclicTail.FrequencyResponse
import Navier.CyclicTail.DynamicMargin

/-! Unconditional frequency windows from the existing cube-five floor and the
stencil norm. No commutator witness or steady inverse enters these estimates. -/

namespace Navier.CyclicTail.Lattice.Relaxation

open scoped InnerProductSpace
open ContinuousLinearMap Navier.Analysis

set_option autoImplicit false
noncomputable section

/-- A negative endpoint rate still gives a useful strip after rescaling. -/
theorem identity_metric : CommonMetric 1 1 1 (-3849 / 100000) := by
  refine ⟨by norm_num, le_rfl, by simp [IsSelfAdjoint],
    fun x => by simp, ?_⟩
  intro a ha x
  have h := five_perturbed_floor 1 a 0 x
  rw [norm_zero, sub_zero, perturbed, one_smul, add_zero] at h
  change 0 ≤ ⟪x, atAmplitude a x - (-3849 / 100000 : ℝ) • x⟫_ℝ
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm, sub_nonneg]
  exact (mul_le_mul_of_nonneg_right (by linarith only [ha]) (sq_nonneg _)).trans h

theorem frequency_floor {a s : ℝ} (ω : ℝ)
    (hd : 0 < 1 - 103849 / 2000000 * |a| + s) :
    ∃ H : Quadratures ≃L[ℝ] Quadratures, H.toContinuousLinearMap = frequencyOperator a s ω ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ (1 - 103849 / 2000000 * |a| + s)⁻¹ := by
  have e : rateAt (-3849 / 100000) a = 1 - 103849 / 2000000 * |a| := by
    unfold rateAt
    ring
  simpa only [e, show metricCosine 1 1 = 1 by norm_num [metricCosine], mul_one] using
    identity_metric.frequency_inverse (a := a) (s := s) ω (by rwa [e])

private theorem rotation (ω : ℝ) (z : Quadratures) :
    ‖frequencyOperator 0 0 ω z‖ = Real.sqrt (1 + ω ^ 2) * ‖z‖ := by
  apply le_antisymm
  all_goals
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    simp [frequencyOperator_apply, atAmplitude, norm_sub_sq_real, norm_add_sq_real,
      real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      real_inner_comm z.snd z.fst]
    linarith

private theorem perturbation (a ω : ℝ) :
    ‖frequencyOperator a 0 ω - frequencyOperator 0 0 ω‖ ≤ 4 / 3 * |a| := by
  have bound (x : Lattice) : ‖(a / 6) • drift x‖ ≤ 4 / 3 * |a| * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have e := (drift.le_opNorm x).trans (mul_le_mul_of_nonneg_right
      DynamicMargin.drift_cap (norm_nonneg x))
    linarith only [mul_le_mul_of_nonneg_left e (abs_nonneg a)]
  refine opNorm_le_bound _ (by positivity) fun z => ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2, mul_add]
  simp only [sub_apply, frequencyOperator_apply, WithLp.sub_fst, WithLp.sub_snd,
    WithLp.toLp_fst, WithLp.toLp_snd, atAmplitude, add_apply, id_apply, smul_apply,
    zero_div, zero_smul, add_zero, sub_sub_sub_cancel_right, add_sub_add_right_eq_sub,
    add_sub_cancel_left]
  rw [← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (bound z.fst) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (bound z.snd) 2)

/-- The high-frequency gain tends to zero, even at amplitudes where the
unweighted energy is indefinite. -/
theorem frequency_far {a ω : ℝ} (hd : 4 / 3 * |a| < Real.sqrt (1 + ω ^ 2)) :
    ∃ H : Quadratures ≃L[ℝ] Quadratures, H.toContinuousLinearMap = frequencyOperator a 0 ω ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ (Real.sqrt (1 + ω ^ 2) - 4 / 3 * |a|)⁻¹ := by
  obtain ⟨U, hu, _⟩ := frequency_floor (a := 0) (s := 0) ω (by norm_num)
  have unit : IsUnit (frequencyOperator 0 0 ω) := by
    rw [← hu, isUnit_iff_bijective]
    exact U.bijective
  have h := (robust_inverse_iff (frequencyOperator 0 0 ω) (sub_pos.mpr hd)
    (by positivity : 0 ≤ 4 / 3 * |a|)).mpr
      ⟨unit, fun z => by rw [sub_add_cancel, rotation]⟩ _ (perturbation a ω)
  rwa [add_sub_cancel] at h

end
end Navier.CyclicTail.Lattice.Relaxation

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.identity_metric' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.identity_metric

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.frequency_floor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.frequency_floor

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.frequency_far' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.frequency_far

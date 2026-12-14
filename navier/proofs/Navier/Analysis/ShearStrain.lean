import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Uniform residual integrals at amplitude 1/625

The initial displacement grows exponentially. The response to the
primal residual starts at zero, saving one unit in the offset integral.
-/

namespace Navier.Shear.Nonlinear

open Real Set MeasureTheory

set_option autoImplicit false
noncomputable section

def strainGrowth (s : ℝ) := exp (29/10 * s)

def strainResponse (ε s : ℝ) := (22 * ε^3) * (strainGrowth s - 1) / (29/10)

variable {t ε x : ℝ}

/-- Use the tangent of the fifth power at 7/10, then complete the square. -/
theorem terminal_strain (hx : x ∈ Icc (0 : ℝ) 1) (hε : ε ∈ Icc (0 : ℝ) (1/625)) :
    √2 * x^2 + 6 * (x - x^2) + 2 * (x^2 - x^5) + 5.2 * ε ≤ 27/10 := by
  have h := one_add_mul_sub_le_pow (show -1 ≤ x / (7/10) by linarith [hx.1]) 5
  norm_num at h
  have h₂ : √2 ≤ 3/2 := by rw [sqrt_le_iff]; norm_num
  linarith only [h, mul_le_mul_of_nonneg_right h₂ (sq_nonneg x), hε.2, hx.1,
    sq_nonneg (x - 18/25)]

private theorem growth_cap (ht : t ≤ 1) : exp (29/10 * t) ≤ 18.2 := by
  refine (exp_le_exp.mpr (show 29/10 * t ≤ 29/10 by linarith)).trans ?_
  have hi := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 3
  have lo := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (add_one_le_exp (1/40)) 4) (exp_pos (29/10)).le
  rw [← exp_nat_mul] at hi
  rw [← exp_nat_mul, ← exp_add] at lo
  norm_num at hi lo
  linarith only [hi, lo]

private theorem growth_integral (ht : t ≤ 1) :
    (∫ s in (0 : ℝ)..t, strainGrowth s) ≤ 6 := by
  unfold strainGrowth
  rw [intervalIntegral.integral_comp_mul_left exp (by norm_num : (29/10 : ℝ) ≠ 0),
    integral_exp, mul_zero, exp_zero, smul_eq_mul]
  linarith only [growth_cap ht]

private theorem excess_integral (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..t, strainGrowth s - 1) ≤ 5 := by
  have hi : IntervalIntegrable strainGrowth volume 0 1 :=
    Continuous.intervalIntegrable (by unfold strainGrowth; fun_prop) _ _
  refine (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_
    (hi.sub (intervalIntegrable_const (c := (1 : ℝ))))).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact sub_nonneg.mpr (one_le_exp_iff.mpr (mul_nonneg (by norm_num) hs.1.le))
  · rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul]
    linarith only [growth_integral (t := 1) le_rfl]

theorem strain_stress (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..t, 27/10 * strainGrowth s^2) ≤ 155 := by
  have eq (s : ℝ) : strainGrowth s^2 = exp (29/5 * s) := by
    rw [strainGrowth, sq, ← exp_add]
    congr 1
    ring
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left exp (by norm_num : (29/5 : ℝ) ≠ 0),
    integral_exp, mul_zero, exp_zero, smul_eq_mul, ← eq]
  unfold strainGrowth
  linarith only [pow_le_pow_left₀ (exp_pos _).le (growth_cap ht.2) 2]

private theorem pair_integral {f g : ℝ → ℝ} {A B C : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hf : Continuous f) (hg : Continuous g)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (cap : (∫ s in (0 : ℝ)..t, g s) ≤ C)
    (point : ∀ s ∈ Icc 0 t, f s ≤ A * (27/10 * strainGrowth s^2) + B * g s) :
    (∫ s in (0 : ℝ)..t, f s) ≤ A * 155 + B * C := by
  have h : IntervalIntegrable (fun s => 27/10 * strainGrowth s^2) volume 0 t :=
    Continuous.intervalIntegrable (by unfold strainGrowth; fun_prop) _ _
  have hi := h.const_mul A
  have hj := (hg.intervalIntegrable (μ := volume) 0 t).const_mul B
  refine (intervalIntegral.integral_mono_on ht.1 (hf.intervalIntegrable _ _) (hi.add hj) point).trans ?_
  rw [intervalIntegral.integral_add hi hj, intervalIntegral.integral_const_mul A,
    intervalIntegral.integral_const_mul B]
  exact add_le_add (mul_le_mul_of_nonneg_left (strain_stress ht) ha)
    (mul_le_mul_of_nonneg_left cap hb)

theorem strain_linear (ht : t ∈ Icc (0 : ℝ) 1) (hε : ε ∈ Icc (0 : ℝ) (1/625)) :
    (∫ s in (0 : ℝ)..t, 2 * (27/10) * strainGrowth s * strainResponse ε s +
      (201/10 * ε^2) * strainGrowth s) ≤ 125 * ε^2 := by
  have ep := hε.1
  refine (pair_integral (A := 2 * 220/29 * ε^3) (B := 201/10 * ε^2) ht
    (by unfold strainResponse strainGrowth; fun_prop) (by unfold strainGrowth; fun_prop)
    (by positivity) (by positivity) (growth_integral ht.2) ?_).trans ?_
  · intro s _
    unfold strainResponse strainGrowth
    linarith only [mul_nonneg (pow_nonneg ep 3) (exp_pos (29/10 * s)).le]
  · linarith only [mul_le_mul_of_nonneg_right hε.2 (sq_nonneg ε), sq_nonneg ε]

theorem strain_offset (ht : t ∈ Icc (0 : ℝ) 1) (hε : ε ∈ Icc (0 : ℝ) (1/625)) :
    (∫ s in (0 : ℝ)..t, 27/10 * strainResponse ε s^2 +
      (201/10 * ε^2) * strainResponse ε s) ≤ 825 * ε^5 := by
  have ep := hε.1
  refine (pair_integral (A := (220/29 * ε^3)^2) (B := 201/10 * 220/29 * ε^5) ht
    (by unfold strainResponse strainGrowth; fun_prop) (by unfold strainGrowth; fun_prop)
    (by positivity) (by positivity) (excess_integral ht) ?_).trans ?_
  · intro s hs
    have h : 1 ≤ strainGrowth s := one_le_exp_iff.mpr (mul_nonneg (by norm_num) hs.1)
    unfold strainResponse
    linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg ep 6), pow_nonneg ep 6]
  · linarith only [mul_le_mul_of_nonneg_right hε.2 (pow_nonneg ep 5), pow_nonneg ep 5]

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.terminal_strain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.terminal_strain

/-- info: 'Navier.Shear.Nonlinear.strain_stress' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.strain_stress

/-- info: 'Navier.Shear.Nonlinear.strain_linear' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.strain_linear

/-- info: 'Navier.Shear.Nonlinear.strain_offset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.strain_offset

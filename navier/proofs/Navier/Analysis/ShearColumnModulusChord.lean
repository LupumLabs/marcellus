import Navier.Analysis.ShearColumnModulus

/-!
# Interpolation across a stirring coordinate

Interpolate the trajectory before taking norms. The endpoint atom
and continuous source together charge one uniform error. Use the
unit ball only for the exact detector, never for its approximation.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Detector

open Set Real MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {T a b c s : ℝ} {W L R : ℝ → Sector}

theorem contract (h : Detector a b c T W) (hs : s ∈ Icc 0 T) : ‖W s‖ ≤ 1 := by
  refine Small.compare (g := fun _ => 1) h.state continuousOn_const ?_
    (fun _ _ => zero_le_one) ?_ hs
  · rw [h.seed, lp.norm_single (by norm_num), norm_one]
  intro t ht _
  obtain ⟨v,hv,row⟩ := h.row t ht
  refine ⟨v,0,hv,hasDerivAt_const _ _,?_⟩
  rw [mul_zero]
  apply hasSum_mono (lp.hasSum_inner (𝕜 := ℝ) (W t) v) (advection_sum (W t) a b c 0 (T-t))
  intro j
  simp only [row,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  linarith only [sq_nonneg ((j:ℝ)*‖W t j‖)]

private theorem mass {x y z : Sector} {l r e : ℝ} (unit : ‖x‖ ≤ 1)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (sum : l+r = 1)
    (err : ‖x - (l • y + r • z)‖ ≤ e) :
    ‖x‖^2 ≤ l*‖y‖^2 + r*‖z‖^2 + 2*e := by
  have diff := (real_inner_le_norm x _).trans
    (mul_le_mul unit err (norm_nonneg _) zero_le_one)
  rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at diff
  have hy := sq_nonneg ‖x-y‖
  have hz := sq_nonneg ‖x-z‖
  rw [norm_sub_sq_real] at hy hz
  linarith only [diff,mul_nonneg hl hy,mul_nonneg hr hz,congrArg (· * ‖x‖^2) sum]

private def mean (W : ℝ → Sector) (t : ℝ) := exp (-t)*‖W t 0‖

private theorem integrable (ht : 0 ≤ T) (h : ContinuousOn W (Icc 0 T)) :
    IntervalIntegrable (mean W) volume 0 T := by
  apply ContinuousOn.intervalIntegrable_of_Icc ht
  exact (show ContinuousOn (fun t : ℝ => exp (-t)) (Icc 0 T) by fun_prop).mul
    (((lp.evalCLM ℝ (fun _ : ℤ => ℂ) 2 0).continuous.comp_continuousOn h).norm)

theorem chord (peak : LinearPeak T) (h : Detector a b c T W)
    (cl : ContinuousOn L (Icc 0 T)) (cr : ContinuousOn R (Icc 0 T))
    {l r e : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (sum : l+r = 1)
    (err : ∀ t ∈ Icc 0 T, ‖W t - (l • L t + r • R t)‖ ≤ e) :
    triangle T W ≤ l*triangle T L + r*triangle T R + 6.713*e := by
  have ht := peak.mem.1
  have endpt := right_mem_Icc.mpr ht
  have pos := (norm_nonneg _).trans (err T endpt)
  have bound (t) (ht : t ∈ Icc 0 T) :
      mean W t ≤ l*mean L t + r*mean R t + e * exp (-t) := by
    have diff := (lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) _ 0).trans (err t ht)
    simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul,
      Pi.smul_apply] at diff
    have tri := norm_add_le (l • L t 0) (r • R t 0)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hl, Real.norm_of_nonneg hr] at tri
    have m : ‖W t 0‖ ≤ l*‖L t 0‖ + r*‖R t 0‖ + e := by
      linarith only [tri,diff,norm_sub_norm_le (W t 0) (l • L t 0 + r • R t 0)]
    unfold mean
    linarith only [mul_le_mul_of_nonneg_left m (exp_pos (-t)).le]
  have i := (integrable ht cl).const_mul l
  have j := (integrable ht cr).const_mul r
  have k : IntervalIntegrable (fun t : ℝ => exp (-t)) volume 0 T :=
    (by fun_prop : Continuous (fun t : ℝ => exp (-t))).intervalIntegrable _ _
  have wave := intervalIntegral.integral_mono_on ht (integrable ht h.state)
    ((i.add j).add (k.const_mul e)) bound
  have calcExp : (∫ t in (0:ℝ)..T, exp (-t)) = 1 - exp (-T) := by
    have z := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -exp (-t))
      (fun x _ => by exact (hasDerivAt_id' x).neg.exp.neg.congr_deriv (by simp)) k
    simpa [sub_eq_add_neg,add_comm] using z
  rw [intervalIntegral.integral_add (i.add j) (k.const_mul e), intervalIntegral.integral_add i j,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, calcExp] at wave
  have sq := mass (h.contract endpt) hl hr sum (err T endpt)
  have q := pow_le_pow_left₀ (exp_pos _).le peak.coordinate.2.le 2
  have endpoint := bound T endpt
  unfold mean at wave endpoint
  unfold triangle
  norm_num only [div_eq_mul_inv]
  linarith! only [wave,endpoint,mul_le_mul_of_nonneg_left sq (sq_nonneg (exp (-T))),
    mul_le_mul_of_nonneg_right q pos, pos]

/-- A coordinate with integrated multiplier norm A and half-width h
has state chord error at most A² λ(1-λ)(2h)²/2. -/
theorem axis {x y p h l r A fee cap : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (sum : l+r = 1)
    (cost : 6.713*A^2/2 + 0.192 ≤ fee)
    (left : x - 0.192*(p-h)^2 ≤ cap) (right : y - 0.192*(p+h)^2 ≤ cap)
    {v : ℝ} (bound : v ≤ l*x+r*y + 6.713*A^2*l*r*2*h^2) :
    v - 0.192*(p+(r-l)*h)^2 ≤ cap + fee*h^2 := by
  have variance : l*(p-h)^2 + r*(p+h)^2 - (p+(r-l)*h)^2 = 4*l*r*h^2 := by
    linear_combination (p^2-(r+l)*h^2)*sum
  have sign : 0 ≤ fee := by nlinarith only [sq_nonneg A, cost]
  have w : 4*l*r ≤ 1 := by nlinarith only [sq_nonneg (l-r),congrArg (· ^ 2) sum]
  linarith only [variance,bound,mul_le_mul_of_nonneg_right cost (mul_nonneg (mul_nonneg hl hr) (sq_nonneg h)),
    mul_le_mul_of_nonneg_left left hl, mul_le_mul_of_nonneg_left right hr,
    mul_le_mul_of_nonneg_right w (mul_nonneg sign (sq_nonneg h)),congrArg (· * cap) sum]

theorem rates (peak : LinearPeak T) :
    6.713*(2*(1-exp (-T)))^2/2 + 0.192 ≤ 3.26 ∧
    6.713*((1-exp (-4*T))/2)^2/2 + 0.192 ≤ 0.92 := by
  have q : exp (-T) ≤ 1 := by linarith only [peak.coordinate.2]
  have lower : 0.5229 ≤ exp (-T) := by linarith only [peak.coordinate.1]
  have e : exp (-4*T) = exp (-T)^4 := by rw [← exp_nat_mul]; norm_num
  rw [e]
  constructor
  · nlinarith only [lower,q]
  have lo := pow_le_pow_left₀ (by norm_num) lower 4
  have hi := pow_le_pow_left₀ (exp_pos _).le q 4
  nlinarith only [lo,hi]

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Detector

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Detector.contract' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Detector.contract

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Detector.chord' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Detector.chord

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Detector.axis' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Detector.axis

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Detector.rates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Detector.rates
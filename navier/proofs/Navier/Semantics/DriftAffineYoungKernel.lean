import Navier.Semantics.DriftStepEvolution
import Mathlib.Analysis.Real.Pi.Bounds

/-! Young-age survival and moment bounds for the finite-slab impulse in diffusion time. -/

namespace Navier.Semantics.DriftAffineYoungKernel

open Real Set DriftStepProfile Erfc ErfcIntegrals
open FreeSurfaceModeFamily DriftPort

set_option autoImplicit false

noncomputable section

/-- Unit incident impulse at diffusion age `s`, with dimensionless depth `x` from the surface. -/
def impulse (s x : ℝ) : ℝ :=
  let R := 1 / Real.sqrt s
  R / Real.sqrt π * slabCurve R (R * x)

def survival (s : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, impulse s x

def moment (s : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, x * impulse s x ^ 2

private def gaussian (R x : ℝ) : ℝ := R / Real.sqrt π * exp (-(R * x / 2) ^ 2)

private def primitive (R x : ℝ) : ℝ :=
  1 - erfc (R * x / 2) + erfc (R + R * x / 2) - erfc (R - R * x / 2)

private theorem hasDerivAt_primitive (R x : ℝ) :
    HasDerivAt (primitive R)
      (R / Real.sqrt π * (exp (-(R * x / 2) ^ 2) - gaussBracket R (R * x) 0)) x := by
  have scaled := ((hasDerivAt_id' x).const_mul R).div_const 2
  have h₀ := (Erfc.hasDerivAt_erfc (R * x / 2)).comp x scaled
  have plus := (Erfc.hasDerivAt_erfc (R + R * x / 2)).comp x (scaled.const_add R)
  have minus := (Erfc.hasDerivAt_erfc (R - R * x / 2)).comp x (scaled.const_sub R)
  refine (((h₀.const_sub 1).add plus).sub minus).congr_deriv ?_
  simp only [gaussBracket, Nat.cast_zero, zero_add, one_mul, mul_one]
  ring

private theorem impulse_continuousOn {s : ℝ} (age : 0 < s) :
    ContinuousOn (impulse s) (Icc 0 1) := by
  let R := 1 / Real.sqrt s
  have pos : 0 < R := by positivity
  have maps : MapsTo (fun x => R * x) (Icc (0 : ℝ) 1) (Icc 0 R) := fun x hx =>
    ⟨mul_nonneg pos.le hx.1, by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.2 pos.le⟩
  exact continuousOn_const.mul ((slabCurve_continuousOn pos.le).comp
    (continuous_const.mul continuous_id).continuousOn maps)

/-- The first alternating image bracket controls total surviving momentum. -/
theorem survival_ge_erfc {s : ℝ} (age : 0 < s) :
    1 - 2 * erfc (1 / (2 * Real.sqrt s)) ≤ survival s := by
  let R := 1 / Real.sqrt s
  have pos : 0 < R := by positivity
  let f (x : ℝ) := R / Real.sqrt π * (exp (-(R * x / 2) ^ 2) - gaussBracket R (R * x) 0)
  have intf : IntervalIntegrable f MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold f gaussBracket
    fun_prop
  have integral : (∫ x in (0 : ℝ)..1, f x) = primitive R 1 - primitive R 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_primitive R x) intf
  have lower : ∫ x in (0 : ℝ)..1, f x ≤ survival s := by
    unfold survival
    refine intervalIntegral.integral_mono_on zero_le_one intf
      ((impulse_continuousOn age).intervalIntegrable_of_Icc zero_le_one) fun x hx => ?_
    have bound := (slabCurve_bracket pos (mul_nonneg pos.le hx.1)
      (by nlinarith [mul_le_mul_of_nonneg_left hx.2 pos.le])).1
    exact mul_le_mul_of_nonneg_left bound (by positivity)
  rw [integral, primitive, primitive, mul_one, mul_zero, zero_div, add_zero, sub_zero,
    erfc_zero, sub_self, zero_add, sub_self, sub_zero] at lower
  rw [show 1 / (2 * Real.sqrt s) = R / 2 by unfold R; ring]
  rw [show R - R / 2 = R / 2 by ring] at lower
  linarith [erfc_nonneg (R + R / 2)]

private theorem gauss_squared (R x : ℝ) :
    gaussian R x ^ 2 = R ^ 2 / π * exp (-(R * x) ^ 2 / 2) := by
  unfold gaussian
  rw [mul_pow, div_pow, Real.sq_sqrt pi_nonneg, pow_two (exp _), ← exp_add]
  congr 2
  ring

private theorem gaussian_moment (R : ℝ) :
    (∫ x in (0 : ℝ)..1, x * gaussian R x ^ 2) = (1 - exp (-R ^ 2 / 2)) / π := by
  have derivative (x : ℝ) :
      HasDerivAt (fun x => -(exp (-(R * x) ^ 2 / 2)) / π) (x * gaussian R x ^ 2) x := by
    have exponent : HasDerivAt (fun x => -(R * x) ^ 2 / 2) (-(R ^ 2 * x)) x := by
      refine ((((hasDerivAt_id' x).const_mul R).pow 2).neg.div_const 2).congr_deriv ?_
      norm_num
      ring
    have h := exponent.exp.neg.div_const π
    refine h.congr_deriv ?_
    rw [gauss_squared]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => derivative x)
    (by apply Continuous.intervalIntegrable; unfold gaussian; fun_prop)]
  simp only [mul_one, mul_zero, zero_pow two_ne_zero, neg_zero, zero_div, exp_zero]
  ring

/-- At every positive age the image kernel is dominated in weighted square by the half-line
Gaussian. Retaining the bed cutoff gives a sharper upper than the full half-line moment. -/
theorem moment_le_gaussian {s : ℝ} (age : 0 < s) :
    moment s ≤ (1 - exp (-1 / (2 * s))) / π := by
  let R := 1 / Real.sqrt s
  have pos : 0 < R := by positivity
  have sq : R ^ 2 = 1 / s := by simp [R, Real.sq_sqrt age.le]
  have ht : ContinuousOn (fun x => x * impulse s x ^ 2) (Icc 0 1) :=
    continuousOn_id.mul ((impulse_continuousOn age).pow 2)
  have hg : Continuous fun x => x * gaussian R x ^ 2 := by
    unfold gaussian
    fun_prop
  calc
    moment s ≤ ∫ x in (0 : ℝ)..1, x * gaussian R x ^ 2 := by
      unfold moment
      refine intervalIntegral.integral_mono_on zero_le_one (ht.intervalIntegrable_of_Icc zero_le_one)
        (hg.intervalIntegrable _ _) fun x hx => ?_
      have bound := abs_slabCurve_le pos (mul_nonneg pos.le hx.1)
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.2 pos.le)
      have abs_bound : |impulse s x| ≤ gaussian R x := by
        change |R / Real.sqrt π * slabCurve R (R * x)| ≤ gaussian R x
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ R / Real.sqrt π)]
        exact mul_le_mul_of_nonneg_left bound (by positivity)
      have square := pow_le_pow_left₀ (abs_nonneg _) abs_bound 2
      rw [sq_abs] at square
      exact mul_le_mul_of_nonneg_left square hx.1
    _ = (1 - exp (-1 / (2 * s))) / π := by
      rw [gaussian_moment, sq]
      congr 2
      field_simp

theorem moment_le_one_div_pi {s : ℝ} (age : 0 < s) : moment s ≤ 1 / π :=
  (moment_le_gaussian age).trans
    (div_le_div_of_nonneg_right (sub_le_self _ (exp_pos _).le) pi_nonneg)

/-- Within the entire young-age interval, survival is at least `49/50`. -/
theorem survival_ge_young {s : ℝ} (age : 0 < s) (young : s ≤ 1 / 20) :
    49 / 50 ≤ survival s := by
  let a := 1 / (2 * Real.sqrt s)
  have a0 : 0 ≤ a := by positivity
  have sq : a ^ 2 = 1 / (4 * s) := by
    simp [a, mul_pow, Real.sq_sqrt age.le]
    norm_num
  have a5 : 5 ≤ a ^ 2 := by
    rw [sq, le_div_iff₀ (by positivity : 0 < 4 * s)]
    linarith
  have e : (100 : ℝ) ≤ exp 5 :=
    le_trans (show (100 : ℝ) ≤ ∑ i ∈ Finset.range 7, (5 : ℝ) ^ i / i.factorial by
      norm_num [Finset.sum_range_succ, Nat.factorial]) (sum_le_exp_of_nonneg (by norm_num) 7)
  have small : erfc a ≤ 1 / 100 := by
    refine (erfc_le_exp a0).trans ((exp_le_exp.mpr (neg_le_neg a5)).trans ?_)
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) e
  have bound := survival_ge_erfc age
  change 1 - 2 * erfc a ≤ survival s at bound
  linarith

/-- The affine envelope on the young image branch, with the directed intercept and slope. -/
theorem sqrt_moment_le_affine_young {s : ℝ} (age : 0 < s) (young : s ≤ 1 / 20) :
    Real.sqrt (moment s) ≤ 115817705300 / 10 ^ 12 + (462522886962 / 10 ^ 12) * survival s := by
  have root : Real.sqrt (1 / π) ≤ 283 / 500 := by
    refine (Real.sqrt_le_left (by norm_num)).2 ?_
    rw [div_le_iff₀ pi_pos]
    linarith [Real.pi_gt_d6]
  have later := mul_le_mul_of_nonneg_left (survival_ge_young age young)
    (show 0 ≤ (462522886962 / 10 ^ 12 : ℝ) by norm_num)
  exact ((Real.sqrt_le_sqrt (moment_le_one_div_pi age)).trans root).trans (by linarith)

/-- The normalized image impulse is the physical unit-flux step's time derivative scaled
by depth. The normalization takes age `ν t / h²` and depth measured from the surface. -/
theorem hasDerivAt_normalized_unit_step (p : Point) {t x : ℝ} (time : 0 < t)
    (inside : x ∈ Icc 0 1) :
    HasDerivAt (fun t => p.1.depth * stepSpeed p (1 / kinematic p) t (1 - x))
      (impulse (kinematic p * t / p.1.depth ^ 2) x) t := by
  have native : 1 - x ∈ Icc 0 1 := ⟨by linarith [inside.2], by linarith [inside.1]⟩
  have viscous : 0 < kinematic p := div_pos p.2.viscosity p.2.density
  have ratio : 1 / Real.sqrt (kinematic p * t / p.1.depth ^ 2) = stepRatio p t := by
    rw [Real.sqrt_div (mul_nonneg viscous.le time.le), Real.sqrt_sq_eq_abs, abs_of_pos p.2.depth]
    unfold stepRatio stepScale
    field_simp [(Real.sqrt_pos.2 (mul_pos viscous time)).ne', p.2.depth.ne']
  refine ((hasDerivAt_stepSpeed_time p (1 / kinematic p) time native).const_mul p.1.depth).congr_deriv ?_
  unfold impulse
  rw [ratio, stepCurve, stepDepth, clamp_eq native, sub_sub_cancel]
  unfold stepRatio
  field_simp [viscous.ne', (stepScale_pos p time).ne', (Real.sqrt_pos.2 pi_pos).ne']

end

end Navier.Semantics.DriftAffineYoungKernel

/-- info: 'Navier.Semantics.DriftAffineYoungKernel.survival_ge_erfc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAffineYoungKernel.survival_ge_erfc

/-- info: 'Navier.Semantics.DriftAffineYoungKernel.moment_le_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAffineYoungKernel.moment_le_gaussian

/-- info: 'Navier.Semantics.DriftAffineYoungKernel.survival_ge_young' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAffineYoungKernel.survival_ge_young

/-- info: 'Navier.Semantics.DriftAffineYoungKernel.sqrt_moment_le_affine_young' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAffineYoungKernel.sqrt_moment_le_affine_young

/-- info: 'Navier.Semantics.DriftAffineYoungKernel.hasDerivAt_normalized_unit_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAffineYoungKernel.hasDerivAt_normalized_unit_step

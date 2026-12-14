import Navier.Semantics.FreeSurfaceModeFamily
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Real horizontal denotation on the physical `2π × 2π` patch.
The two real coefficients belong to one sign pair, with unit mean-square quadratures.
No evolution or producer certificate at a new frequency is inferred here. -/

namespace Navier.Semantics.FreeSurfaceHorizontalRealization

open MeasureTheory Set FreeSurfaceCellCertificate FreeSurfaceModeFamily
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

abbrev Horizontal := Fin 2 → ℝ
abbrev Wavevector := Fin 2 → ℤ

def period : ℝ := 2 * Real.pi

theorem period_pos : 0 < period := mul_pos (by norm_num) Real.pi_pos

def angle (k : Wavevector) (x : Horizontal) : ℝ :=
  (k 0 : ℝ) * x 0 + (k 1 : ℝ) * x 1

def directionFactor (k : Wavevector) (d : Horizontal) : ℝ := angle k d

def quadrature (k : Wavevector) (x : Horizontal) : PhaseVector :=
  WithLp.toLp 2 ![Real.sqrt 2 * Real.cos (angle k x), Real.sqrt 2 * Real.sin (angle k x)]

def height (k : Wavevector) (a : PhaseVector) (x : Horizontal) : ℝ :=
  inner ℝ (quadrature k x) a

def slope (k : Wavevector) (a : PhaseVector) (d x : Horizontal) : ℝ :=
  Real.sqrt 2 * directionFactor k d *
    (-a 0 * Real.sin (angle k x) + a 1 * Real.cos (angle k x))

theorem height_apply (k : Wavevector) (a : PhaseVector) (x : Horizontal) :
    height k a x = Real.sqrt 2 *
      (a 0 * Real.cos (angle k x) + a 1 * Real.sin (angle k x)) := by
  simp [height, quadrature, PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem quadrature_norm (k : Wavevector) (x : Horizontal) : ‖quadrature k x‖ = Real.sqrt 2 := by
  have h : ‖quadrature k x‖ ^ 2 = 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [quadrature, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [Real.cos_sq_add_sin_sq (angle k x)]
  nlinarith [norm_nonneg (quadrature k x), Real.sqrt_nonneg (2 : ℝ),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem height_bound (k : Wavevector) (a : PhaseVector) (x : Horizontal) :
    |height k a x| ≤ Real.sqrt 2 * ‖a‖ := by
  simpa only [height, Real.norm_eq_abs, quadrature_norm] using
    norm_inner_le_norm (𝕜 := ℝ) (quadrature k x) a

def rotate (a : PhaseVector) : PhaseVector := WithLp.toLp 2 ![a 1, -a 0]

theorem rotate_norm (a : PhaseVector) : ‖rotate a‖ = ‖a‖ := by
  have h : ‖rotate a‖ ^ 2 = ‖a‖ ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, rotate, Fin.sum_univ_two, add_comm]
  nlinarith [norm_nonneg a, norm_nonneg (rotate a)]

theorem slope_eq_height (k : Wavevector) (a : PhaseVector) (d x : Horizontal) :
    slope k a d x = directionFactor k d * height k (rotate a) x := by
  simp [slope, height_apply, rotate]
  ring

theorem slope_bound (k : Wavevector) (a : PhaseVector) (d x : Horizontal) :
    |slope k a d x| ≤ Real.sqrt 2 * |directionFactor k d| * ‖a‖ := by
  rw [slope_eq_height, abs_mul]
  calc
    _ ≤ |directionFactor k d| * (Real.sqrt 2 * ‖rotate a‖) :=
      mul_le_mul_of_nonneg_left (height_bound k (rotate a) x) (abs_nonneg _)
    _ = _ := by rw [rotate_norm]; ring

theorem height_hasDerivAt (k : Wavevector) (a : PhaseVector) (d x : Horizontal) :
    HasDerivAt (fun s : ℝ => height k a (x + s • d)) (slope k a d x) 0 := by
  have ha : HasDerivAt (fun s : ℝ => angle k (x + s • d)) (directionFactor k d) 0 := by
    convert! (((hasDerivAt_id (0 : ℝ)).mul_const (d 0)).const_add (x 0)).const_mul (k 0 : ℝ) |>.add
      ((((hasDerivAt_id (0 : ℝ)).mul_const (d 1)).const_add (x 1)).const_mul (k 1 : ℝ)) using 1
    simp [directionFactor, angle]
  convert! ((ha.cos.const_mul (a 0)).add (ha.sin.const_mul (a 1))).const_mul (Real.sqrt 2) using 1
  · funext s
    exact height_apply k a (x + s • d)
  · simp [slope, angle, directionFactor]
    ring

theorem height_periodic (k : Wavevector) (a : PhaseVector) (x : Horizontal) (i : Fin 2) :
    height k a (x + period • Pi.single i 1) = height k a x := by
  have shift : angle k (x + period • Pi.single i 1) = angle k x + (k i : ℝ) * (2 * Real.pi) := by
    fin_cases i <;> simp [angle, period] <;> ring
  rw [height_apply, shift, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
    ← height_apply]

def patchMean (f : Horizontal → ℝ) : ℝ :=
  period⁻¹ * ∫ u in (0 : ℝ)..period, period⁻¹ * ∫ v in (0 : ℝ)..period, f ![u, v]

private theorem inner_continuous {f : Horizontal → ℝ} (hf : Continuous f) :
    Continuous (fun u : ℝ => period⁻¹ * ∫ v in (0 : ℝ)..period, f ![u, v]) := by
  apply Continuous.const_mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hf.comp (by fun_prop)

theorem patchMean_add {f g : Horizontal → ℝ} (hf : Continuous f) (hg : Continuous g) :
    patchMean (f + g) = patchMean f + patchMean g := by
  have inner (u : ℝ) :
      (period⁻¹ * ∫ v in (0 : ℝ)..period, (f + g) ![u, v]) =
        period⁻¹ * (∫ v in (0 : ℝ)..period, f ![u, v]) +
        period⁻¹ * (∫ v in (0 : ℝ)..period, g ![u, v]) := by
    have hfi : IntervalIntegrable (fun v : ℝ => f ![u, v]) volume 0 period :=
      (hf.comp (by fun_prop : Continuous (fun v : ℝ => ![u, v]))).intervalIntegrable _ _
    have hgi : IntervalIntegrable (fun v : ℝ => g ![u, v]) volume 0 period :=
      (hg.comp (by fun_prop : Continuous (fun v : ℝ => ![u, v]))).intervalIntegrable _ _
    change (period⁻¹ * ∫ v in (0 : ℝ)..period, f ![u, v] + g ![u, v]) = _
    rw [intervalIntegral.integral_add hfi hgi, mul_add]
  unfold patchMean
  simp_rw [inner]
  rw [intervalIntegral.integral_add ((inner_continuous hf).intervalIntegrable _ _)
    ((inner_continuous hg).intervalIntegrable _ _), mul_add]

theorem patchMean_smul (c : ℝ) (f : Horizontal → ℝ) :
    patchMean (c • f) = c * patchMean f := by
  simp only [patchMean, Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
  simp_rw [mul_left_comm (period⁻¹) c]

theorem patchMean_const (c : ℝ) : patchMean (fun _ => c) = c := by
  simp only [patchMean, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [period_pos.ne']

private theorem integral_cos_integer (n : ℤ) (b : ℝ) :
    (∫ x in (0 : ℝ)..period, Real.cos ((n : ℝ) * x + b)) =
      if n = 0 then period * Real.cos b else 0 := by
  by_cases hn : n = 0
  · simp [hn, intervalIntegral.integral_const, smul_eq_mul]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [intervalIntegral.integral_comp_mul_add _ hn', integral_cos]
    simp only [if_neg hn, mul_zero, zero_add, smul_eq_mul]
    have shift : (n : ℝ) * period + b = b + n * (2 * Real.pi) := by unfold period; ring
    rw [shift, Real.sin_add_int_mul_two_pi, sub_self, mul_zero]

private theorem integral_sin_integer (n : ℤ) (b : ℝ) :
    (∫ x in (0 : ℝ)..period, Real.sin ((n : ℝ) * x + b)) =
      if n = 0 then period * Real.sin b else 0 := by
  by_cases hn : n = 0
  · simp [hn, intervalIntegral.integral_const, smul_eq_mul]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [intervalIntegral.integral_comp_mul_add _ hn', integral_sin]
    simp only [if_neg hn, mul_zero, zero_add, smul_eq_mul]
    have shift : (n : ℝ) * period + b = b + n * (2 * Real.pi) := by unfold period; ring
    rw [shift, Real.cos_add_int_mul_two_pi, sub_self, mul_zero]

theorem patchMean_cos (k : Wavevector) :
    patchMean (fun x => Real.cos (angle k x)) = if k = 0 then 1 else 0 := by
  unfold patchMean angle
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have rearrange (u v : ℝ) : (k 0 : ℝ) * u + (k 1 : ℝ) * v = (k 1 : ℝ) * v + (k 0 : ℝ) * u := by ring
  simp_rw [rearrange, integral_cos_integer]
  by_cases h1 : k 1 = 0
  · simp only [h1, if_pos, ← mul_assoc, inv_mul_cancel₀ period_pos.ne', one_mul]
    have zero : ∀ u : ℝ, Real.cos ((k 0 : ℝ) * u) = Real.cos ((k 0 : ℝ) * u + 0) := by simp
    simp_rw [zero, integral_cos_integer]
    by_cases h0 : k 0 = 0
    · have hk : k = 0 := by funext i; fin_cases i <;> simp [h0, h1]
      simp [hk, period_pos.ne']
    · have hk : k ≠ 0 := fun h => h0 (congrFun h 0)
      simp [h0, hk]
  · have hk : k ≠ 0 := fun h => h1 (congrFun h 1)
    simp [h1, hk]

theorem patchMean_sin (k : Wavevector) : patchMean (fun x => Real.sin (angle k x)) = 0 := by
  unfold patchMean angle
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have rearrange (u v : ℝ) : (k 0 : ℝ) * u + (k 1 : ℝ) * v = (k 1 : ℝ) * v + (k 0 : ℝ) * u := by ring
  simp_rw [rearrange, integral_sin_integer]
  by_cases h1 : k 1 = 0
  · simp only [h1, if_pos, ← mul_assoc, inv_mul_cancel₀ period_pos.ne', one_mul]
    have zero : ∀ u : ℝ, Real.sin ((k 0 : ℝ) * u) = Real.sin ((k 0 : ℝ) * u + 0) := by simp
    simp_rw [zero, integral_sin_integer]
    split_ifs <;> simp
  · simp [h1]

theorem angle_add (k l : Wavevector) (x : Horizontal) : angle (k + l) x = angle k x + angle l x := by
  dsimp [angle]
  push_cast
  ring

theorem angle_sub (k l : Wavevector) (x : Horizontal) : angle (k - l) x = angle k x - angle l x := by
  dsimp [angle]
  push_cast
  ring

@[fun_prop] theorem height_continuous (k : Wavevector) (a : PhaseVector) : Continuous (height k a) := by
  change Continuous (fun x => height k a x)
  simp only [height_apply]
  unfold angle
  fun_prop

@[fun_prop] theorem slope_continuous (k : Wavevector) (a : PhaseVector) (d : Horizontal) :
    Continuous (slope k a d) := by
  change Continuous (fun x => slope k a d x)
  simp only [slope_eq_height]
  exact (height_continuous k (rotate a)).const_mul _

theorem height_product (k l : Wavevector) (a b : PhaseVector) (x : Horizontal) :
    height k a x * height l b x =
      (a 0 * b 0 + a 1 * b 1) * Real.cos (angle (k - l) x) +
      (a 0 * b 0 - a 1 * b 1) * Real.cos (angle (k + l) x) +
      (a 1 * b 0 + a 0 * b 1) * Real.sin (angle (k + l) x) +
      (a 1 * b 0 - a 0 * b 1) * Real.sin (angle (k - l) x) := by
  rw [height_apply, height_apply, angle_add, angle_sub, Real.cos_add, Real.cos_sub,
    Real.sin_add, Real.sin_sub]
  ring_nf
  simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem patchMean_height_product (k l : Wavevector) (a b : PhaseVector) :
    patchMean (fun x => height k a x * height l b x) =
      (if k = l then inner ℝ a b else 0) +
      (if k = -l then a 0 * b 0 - a 1 * b 1 else 0) := by
  have hc (m : Wavevector) : Continuous (fun x => Real.cos (angle m x)) := by unfold angle; fun_prop
  have hs (m : Wavevector) : Continuous (fun x => Real.sin (angle m x)) := by unfold angle; fun_prop
  let f0 : Horizontal → ℝ := (a 0 * b 0 + a 1 * b 1) • (fun x => Real.cos (angle (k - l) x))
  let f1 : Horizontal → ℝ := (a 0 * b 0 - a 1 * b 1) • (fun x => Real.cos (angle (k + l) x))
  let f2 : Horizontal → ℝ := (a 1 * b 0 + a 0 * b 1) • (fun x => Real.sin (angle (k + l) x))
  let f3 : Horizontal → ℝ := (a 1 * b 0 - a 0 * b 1) • (fun x => Real.sin (angle (k - l) x))
  have representation : (fun x => height k a x * height l b x) =
      f0 + f1 + f2 + f3 := by
    funext x
    exact height_product k l a b x
  have h0 : Continuous f0 := by exact (hc (k - l)).const_mul (a 0 * b 0 + a 1 * b 1)
  have h1 : Continuous f1 := by exact (hc (k + l)).const_mul (a 0 * b 0 - a 1 * b 1)
  have h2 : Continuous f2 := by exact (hs (k + l)).const_mul (a 1 * b 0 + a 0 * b 1)
  have h3 : Continuous f3 := by exact (hs (k - l)).const_mul (a 1 * b 0 - a 0 * b 1)
  rw [representation, patchMean_add ((h0.add h1).add h2) h3,
    patchMean_add (h0.add h1) h2, patchMean_add h0 h1]
  dsimp only [f0, f1, f2, f3]
  simp only [patchMean_smul, patchMean_cos, patchMean_sin, mul_zero, add_zero,
    sub_eq_zero, add_eq_zero_iff_eq_neg, PiLp.inner_apply, Fin.sum_univ_two]
  split_ifs <;> simp_all [mul_comm]

/-- The band owns one nonzero representative of each real sign pair. -/
structure Band (ι : Type*) where
  frequency : ι → Frequency
  distinct : Function.Injective (fun i => (frequency i).wavevector)
  noOpposite : ∀ i j, (frequency i).wavevector ≠ -(frequency j).wavevector

section FiniteBand
variable {ι : Type*} [Fintype ι] (band : Band ι)

def bandHeight (a : ι → PhaseVector) (x : Horizontal) : ℝ :=
  ∑ i, height (band.frequency i).wavevector (a i) x

def bandSlope (a : ι → PhaseVector) (d x : Horizontal) : ℝ :=
  ∑ i, slope (band.frequency i).wavevector (a i) d x

-- Twice the linearized gravitational/capillary potential energy per normalized area.
-- This is the surface energy norm squared, not nonlinear graph area energy.
def surfaceEnergy (p : Point) (a : ι → PhaseVector) : ℝ :=
  ∑ i, restoringWeight p (band.frequency i) * ‖a i‖ ^ 2

theorem bandHeight_continuous (a : ι → PhaseVector) : Continuous (bandHeight band a) := by
  exact continuous_finsetSum _ fun i _ => height_continuous _ _

theorem bandSlope_continuous (a : ι → PhaseVector) (d : Horizontal) :
    Continuous (bandSlope band a d) := by
  exact continuous_finsetSum _ fun i _ => slope_continuous _ _ _

theorem bandHeight_hasDerivAt (a : ι → PhaseVector) (d x : Horizontal) :
    HasDerivAt (fun s : ℝ => bandHeight band a (x + s • d)) (bandSlope band a d x) 0 := by
  exact HasDerivAt.fun_sum fun i _ => height_hasDerivAt _ _ _ _

theorem patchMean_sum (f : ι → Horizontal → ℝ) (hf : ∀ i, Continuous (f i)) :
    patchMean (fun x => ∑ i, f i x) = ∑ i, patchMean (f i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using patchMean_const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    change patchMean (f i + fun x => ∑ j ∈ s, f j x) = _
    rw [patchMean_add (hf i) (continuous_finsetSum _ fun j _ => hf j), ih]

theorem bandHeight_inner (a b : ι → PhaseVector) :
    patchMean (fun x => bandHeight band a x * bandHeight band b x) = ∑ i, inner ℝ (a i) (b i) := by
  classical
  have expand : (fun x => bandHeight band a x * bandHeight band b x) =
      (fun x => ∑ i, ∑ j, height (band.frequency i).wavevector (a i) x *
        height (band.frequency j).wavevector (b j) x) := by
    funext x
    unfold bandHeight
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [expand, patchMean_sum
    (fun i x => ∑ j, height (band.frequency i).wavevector (a i) x *
      height (band.frequency j).wavevector (b j) x)
    (fun i => continuous_finsetSum _ fun j _ =>
      (height_continuous _ _).mul (height_continuous _ _))]
  have rows (i : ι) := patchMean_sum
    (fun j x => height (band.frequency i).wavevector (a i) x *
      height (band.frequency j).wavevector (b j) x)
    (fun j => (height_continuous _ _).mul (height_continuous _ _))
  simp_rw [rows]
  simp only [patchMean_height_product, band.distinct.eq_iff, band.noOpposite, if_false, add_zero]
  simp

theorem bandHeight_mean_square (a : ι → PhaseVector) :
    patchMean (fun x => bandHeight band a x ^ 2) = ∑ i, ‖a i‖ ^ 2 := by
  simpa only [pow_two, real_inner_self_eq_norm_sq] using bandHeight_inner band a a

def slopeCoefficients (a : ι → PhaseVector) (d : Horizontal) (i : ι) : PhaseVector :=
  directionFactor (band.frequency i).wavevector d • rotate (a i)

theorem bandSlope_eq_height (a : ι → PhaseVector) (d : Horizontal) :
    bandSlope band a d = bandHeight band (slopeCoefficients band a d) := by
  funext x
  apply Finset.sum_congr rfl
  intro i _
  simp [slopeCoefficients, slope_eq_height, height, real_inner_smul_right]

theorem bandSlope_mean_square (a : ι → PhaseVector) (d : Horizontal) :
    patchMean (fun x => bandSlope band a d x ^ 2) =
      ∑ i, directionFactor (band.frequency i).wavevector d ^ 2 * ‖a i‖ ^ 2 := by
  rw [bandSlope_eq_height, bandHeight_mean_square]
  apply Finset.sum_congr rfl
  intro i _
  simp [slopeCoefficients, norm_smul, mul_pow, rotate_norm, Real.norm_eq_abs, sq_abs]

theorem surfaceEnergy_physical (p : Point) (a : ι → PhaseVector) :
    surfaceEnergy band p a =
      p.1.density * p.1.gravity * patchMean (fun x => bandHeight band a x ^ 2) +
      p.1.surfaceTension * (patchMean (fun x => bandSlope band a ![1, 0] x ^ 2) +
        patchMean (fun x => bandSlope band a ![0, 1] x ^ 2)) := by
  rw [bandHeight_mean_square, bandSlope_mean_square, bandSlope_mean_square]
  simp only [surfaceEnergy, restoringWeight, waveNumber_sq, waveSquare, directionFactor, angle,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end FiniteBand

end
end Navier.Semantics.FreeSurfaceHorizontalRealization

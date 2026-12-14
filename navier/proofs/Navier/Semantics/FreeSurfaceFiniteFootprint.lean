import Navier.Semantics.FreeSurfaceHorizontalRealization

/-! Fixed finite rectangular footprints, actual moments, and finite-band observation bounds.
Spatial normalization is by the original rectangle area. No infinite tail is inferred. -/

namespace Navier.Semantics.FreeSurfaceFiniteFootprint

open MeasureTheory Set FreeSurfaceCellCertificate FreeSurfaceModeFamily
  FreeSurfaceHorizontalRealization
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

structure Rectangle where
  lower : Horizontal
  upper : Horizontal
  positive : ∀ i, lower i < upper i

def Rectangle.mean (r : Rectangle) (f : Horizontal → ℝ) : ℝ :=
  (r.upper 0 - r.lower 0)⁻¹ * ∫ u in r.lower 0..r.upper 0,
    (r.upper 1 - r.lower 1)⁻¹ * ∫ v in r.lower 1..r.upper 1, f ![u, v]

theorem Rectangle.mean_const (r : Rectangle) (c : ℝ) : r.mean (fun _ => c) = c := by
  simp only [Rectangle.mean, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [(sub_pos.mpr (r.positive 0)).ne', (sub_pos.mpr (r.positive 1)).ne']

private theorem rectangle_inner_continuous (r : Rectangle) {f : Horizontal → ℝ} (hf : Continuous f) :
    Continuous (fun u : ℝ => (r.upper 1 - r.lower 1)⁻¹ *
      ∫ v in r.lower 1..r.upper 1, f ![u, v]) := by
  apply Continuous.const_mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hf.comp (by fun_prop)

theorem Rectangle.mean_add (r : Rectangle) {f g : Horizontal → ℝ}
    (hf : Continuous f) (hg : Continuous g) : r.mean (f + g) = r.mean f + r.mean g := by
  have inner (u : ℝ) :
      ((r.upper 1 - r.lower 1)⁻¹ * ∫ v in r.lower 1..r.upper 1, (f + g) ![u, v]) =
        (r.upper 1 - r.lower 1)⁻¹ * (∫ v in r.lower 1..r.upper 1, f ![u, v]) +
        (r.upper 1 - r.lower 1)⁻¹ * (∫ v in r.lower 1..r.upper 1, g ![u, v]) := by
    have hfi : IntervalIntegrable (fun v : ℝ => f ![u, v]) volume (r.lower 1) (r.upper 1) :=
      (hf.comp (by fun_prop : Continuous (fun v : ℝ => ![u, v]))).intervalIntegrable _ _
    have hgi : IntervalIntegrable (fun v : ℝ => g ![u, v]) volume (r.lower 1) (r.upper 1) :=
      (hg.comp (by fun_prop : Continuous (fun v : ℝ => ![u, v]))).intervalIntegrable _ _
    change (_ * ∫ v in r.lower 1..r.upper 1, f ![u, v] + g ![u, v]) = _
    rw [intervalIntegral.integral_add hfi hgi, mul_add]
  unfold Rectangle.mean
  simp_rw [inner]
  rw [intervalIntegral.integral_add ((rectangle_inner_continuous r hf).intervalIntegrable _ _)
    ((rectangle_inner_continuous r hg).intervalIntegrable _ _), mul_add]

theorem Rectangle.mean_smul (r : Rectangle) (c : ℝ) (f : Horizontal → ℝ) :
    r.mean (c • f) = c * r.mean f := by
  simp only [Rectangle.mean, Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
  ring

theorem Rectangle.mean_sum {ι : Type*} (r : Rectangle) (s : Finset ι)
    (f : ι → Horizontal → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    r.mean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, r.mean (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using r.mean_const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    change r.mean (f i + fun x => ∑ j ∈ s, f j x) = _
    rw [r.mean_add (hf i (Finset.mem_insert_self _ _))
      (continuous_finsetSum _ fun j hj => hf j (Finset.mem_insert_of_mem hj)), ih]
    exact fun j hj => hf j (Finset.mem_insert_of_mem hj)

def cosWindow (n : ℤ) (a b : ℝ) : ℝ :=
  (b - a)⁻¹ * ∫ x in a..b, Real.cos ((n : ℝ) * x)

def sinWindow (n : ℤ) (a b : ℝ) : ℝ :=
  (b - a)⁻¹ * ∫ x in a..b, Real.sin ((n : ℝ) * x)

theorem cosWindow_zero {a b : ℝ} (h : a < b) : cosWindow 0 a b = 1 := by
  simp [cosWindow, intervalIntegral.integral_const, smul_eq_mul, (sub_pos.mpr h).ne']

theorem sinWindow_zero (a b : ℝ) : sinWindow 0 a b = 0 := by simp [sinWindow]

theorem cosWindow_nonzero (n : ℤ) (hn : n ≠ 0) (a b : ℝ) :
    cosWindow n a b = (Real.sin ((n : ℝ) * b) - Real.sin ((n : ℝ) * a)) /
      ((b - a) * (n : ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [cosWindow, intervalIntegral.integral_comp_mul_left _ hn', integral_cos]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
  ring

theorem sinWindow_nonzero (n : ℤ) (hn : n ≠ 0) (a b : ℝ) :
    sinWindow n a b = (Real.cos ((n : ℝ) * a) - Real.cos ((n : ℝ) * b)) /
      ((b - a) * (n : ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [sinWindow, intervalIntegral.integral_comp_mul_left _ hn', integral_sin]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
  ring

def moment (r : Rectangle) (k : Wavevector) : PhaseVector :=
  let c0 := cosWindow (k 0) (r.lower 0) (r.upper 0)
  let s0 := sinWindow (k 0) (r.lower 0) (r.upper 0)
  let c1 := cosWindow (k 1) (r.lower 1) (r.upper 1)
  let s1 := sinWindow (k 1) (r.lower 1) (r.upper 1)
  WithLp.toLp 2 ![Real.sqrt 2 * (c0 * c1 - s0 * s1), Real.sqrt 2 * (s0 * c1 + c0 * s1)]

private theorem mean_product (r : Rectangle) (f g : ℝ → ℝ) :
    r.mean (fun x => f (x 0) * g (x 1)) =
      ((r.upper 0 - r.lower 0)⁻¹ * ∫ u in r.lower 0..r.upper 0, f u) *
      ((r.upper 1 - r.lower 1)⁻¹ * ∫ v in r.lower 1..r.upper 1, g v) := by
  simp only [Rectangle.mean, Matrix.cons_val_zero, Matrix.cons_val_one,
    intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_mul_const]
  ring

theorem mean_cos (r : Rectangle) (k : Wavevector) :
    r.mean (fun x => Real.cos (angle k x)) =
      cosWindow (k 0) (r.lower 0) (r.upper 0) * cosWindow (k 1) (r.lower 1) (r.upper 1) -
      sinWindow (k 0) (r.lower 0) (r.upper 0) * sinWindow (k 1) (r.lower 1) (r.upper 1) := by
  have h : (fun x => Real.cos (angle k x)) =
      ((fun x => Real.cos ((k 0 : ℝ) * x 0) * Real.cos ((k 1 : ℝ) * x 1)) +
      (-1 : ℝ) • (fun x => Real.sin ((k 0 : ℝ) * x 0) * Real.sin ((k 1 : ℝ) * x 1))) := by
    funext x
    simp [angle, Real.cos_add]
    ring
  have hc : Continuous (fun x : Horizontal => Real.cos ((k 0 : ℝ) * x 0) *
      Real.cos ((k 1 : ℝ) * x 1)) := by fun_prop
  have hs : Continuous ((-1 : ℝ) • (fun x : Horizontal => Real.sin ((k 0 : ℝ) * x 0) *
      Real.sin ((k 1 : ℝ) * x 1))) := by
    exact (show Continuous (fun x : Horizontal => Real.sin ((k 0 : ℝ) * x 0) *
      Real.sin ((k 1 : ℝ) * x 1)) by fun_prop).const_mul (-1)
  rw [h, r.mean_add hc hs, r.mean_smul,
    mean_product r (fun u => Real.cos ((k 0 : ℝ) * u)) (fun v => Real.cos ((k 1 : ℝ) * v)),
    mean_product r (fun u => Real.sin ((k 0 : ℝ) * u)) (fun v => Real.sin ((k 1 : ℝ) * v))]
  simp only [cosWindow, sinWindow]
  ring

theorem mean_sin (r : Rectangle) (k : Wavevector) :
    r.mean (fun x => Real.sin (angle k x)) =
      sinWindow (k 0) (r.lower 0) (r.upper 0) * cosWindow (k 1) (r.lower 1) (r.upper 1) +
      cosWindow (k 0) (r.lower 0) (r.upper 0) * sinWindow (k 1) (r.lower 1) (r.upper 1) := by
  have h : (fun x => Real.sin (angle k x)) =
      ((fun x => Real.sin ((k 0 : ℝ) * x 0) * Real.cos ((k 1 : ℝ) * x 1)) +
      (fun x => Real.cos ((k 0 : ℝ) * x 0) * Real.sin ((k 1 : ℝ) * x 1))) := by
    funext x
    exact Real.sin_add _ _
  have hc : Continuous (fun x : Horizontal => Real.sin ((k 0 : ℝ) * x 0) *
      Real.cos ((k 1 : ℝ) * x 1)) := by fun_prop
  have hs : Continuous (fun x : Horizontal => Real.cos ((k 0 : ℝ) * x 0) *
      Real.sin ((k 1 : ℝ) * x 1)) := by fun_prop
  rw [h, r.mean_add hc hs,
    mean_product r (fun u => Real.sin ((k 0 : ℝ) * u)) (fun v => Real.cos ((k 1 : ℝ) * v)),
    mean_product r (fun u => Real.cos ((k 0 : ℝ) * u)) (fun v => Real.sin ((k 1 : ℝ) * v))]
  rfl

def heightFunctional (r : Rectangle) (k : Wavevector) : PhaseVector →L[ℝ] ℝ :=
  innerSL ℝ (moment r k)

def slopeMoment (r : Rectangle) (k : Wavevector) (d : Horizontal) : PhaseVector :=
  directionFactor k d • (-rotate (moment r k))

def slopeFunctional (r : Rectangle) (k : Wavevector) (d : Horizontal) : PhaseVector →L[ℝ] ℝ :=
  innerSL ℝ (slopeMoment r k d)

theorem mean_height (r : Rectangle) (k : Wavevector) (a : PhaseVector) :
    r.mean (height k a) = heightFunctional r k a := by
  have h : height k a = Real.sqrt 2 •
      ((a 0) • (fun x => Real.cos (angle k x)) +
        (a 1) • (fun x => Real.sin (angle k x))) := by
    funext x
    exact height_apply k a x
  have hc : Continuous ((a 0) • fun x => Real.cos (angle k x)) := by
    change Continuous (fun x => a 0 * Real.cos (angle k x))
    unfold angle
    fun_prop
  have hs : Continuous ((a 1) • fun x => Real.sin (angle k x)) := by
    change Continuous (fun x => a 1 * Real.sin (angle k x))
    unfold angle
    fun_prop
  rw [h, r.mean_smul, r.mean_add hc hs, r.mean_smul, r.mean_smul, mean_cos, mean_sin]
  simp [heightFunctional, moment, PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem slopeFunctional_apply (r : Rectangle) (k : Wavevector) (d : Horizontal) (a : PhaseVector) :
    slopeFunctional r k d a = directionFactor k d * heightFunctional r k (rotate a) := by
  simp [slopeFunctional, heightFunctional, slopeMoment, rotate, PiLp.inner_apply,
    Fin.sum_univ_two]
  ring

theorem mean_slope (r : Rectangle) (k : Wavevector) (a : PhaseVector) (d : Horizontal) :
    r.mean (slope k a d) = slopeFunctional r k d a := by
  rw [show slope k a d = directionFactor k d • height k (rotate a) from funext
    (fun x => slope_eq_height k a d x), r.mean_smul, mean_height, slopeFunctional_apply]

theorem heightFunctional_bound (r : Rectangle) (k : Wavevector) (a : PhaseVector) :
    |heightFunctional r k a| ≤ ‖moment r k‖ * ‖a‖ := by
  simpa only [heightFunctional, innerSL_apply_apply, Real.norm_eq_abs] using
    norm_inner_le_norm (𝕜 := ℝ) (moment r k) a

theorem slopeMoment_norm (r : Rectangle) (k : Wavevector) (d : Horizontal) :
    ‖slopeMoment r k d‖ = |directionFactor k d| * ‖moment r k‖ := by
  simp [slopeMoment, norm_smul, Real.norm_eq_abs, rotate_norm]

theorem slopeFunctional_bound (r : Rectangle) (k : Wavevector) (d : Horizontal) (a : PhaseVector) :
    |slopeFunctional r k d a| ≤ |directionFactor k d| * ‖moment r k‖ * ‖a‖ := by
  simpa only [slopeFunctional, innerSL_apply_apply, Real.norm_eq_abs, slopeMoment_norm] using
    norm_inner_le_norm (𝕜 := ℝ) (slopeMoment r k d) a

section FiniteBand
variable {ι : Type*} [Fintype ι] (band : Band ι)

def rowValue (rows a : ι → PhaseVector) : ℝ := ∑ i, inner ℝ (rows i) (a i)

def rowRadius (p : Point) (rows : ι → PhaseVector) : ℝ :=
  Real.sqrt (∑ i, ‖rows i‖ ^ 2 / restoringWeight p (band.frequency i))

theorem rowRadius_nonneg (p : Point) (rows : ι → PhaseVector) : 0 ≤ rowRadius band p rows :=
  Real.sqrt_nonneg _

theorem rowRadius_sq (p : Point) (rows : ι → PhaseVector) :
    rowRadius band p rows ^ 2 = ∑ i, ‖rows i‖ ^ 2 / restoringWeight p (band.frequency i) := by
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (restoringWeight_pos _ _).le)

theorem rowValue_bound (p : Point) (rows a : ι → PhaseVector) :
    |rowValue rows a| ≤ rowRadius band p rows * Real.sqrt (surfaceEnergy band p a) := by
  let q : PiLp 2 (fun _ : ι => PhaseVector) := WithLp.toLp 2
    (fun i => (Real.sqrt (restoringWeight p (band.frequency i)))⁻¹ • rows i)
  let z : PiLp 2 (fun _ : ι => PhaseVector) := WithLp.toLp 2
    (fun i => Real.sqrt (restoringWeight p (band.frequency i)) • a i)
  have roots (i : ι) : 0 < Real.sqrt (restoringWeight p (band.frequency i)) :=
    Real.sqrt_pos.2 (restoringWeight_pos _ _)
  have pairing : inner ℝ q z = rowValue rows a := by
    rw [PiLp.inner_apply]
    change (∑ i, inner ℝ ((Real.sqrt (restoringWeight p (band.frequency i)))⁻¹ • rows i)
      (Real.sqrt (restoringWeight p (band.frequency i)) • a i)) = rowValue rows a
    simp only [real_inner_smul_left, real_inner_smul_right, rowValue]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [(roots i).ne']
  have qsq : ‖q‖ ^ 2 = ∑ i, ‖rows i‖ ^ 2 / restoringWeight p (band.frequency i) := by
    rw [PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro i _
    simp only [q, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
      Real.sq_sqrt (restoringWeight_pos p (band.frequency i)).le]
    ring
  have zsq : ‖z‖ ^ 2 = surfaceEnergy band p a := by
    rw [PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro i _
    simp only [z, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.sq_sqrt (restoringWeight_pos p (band.frequency i)).le]
  have qnorm : ‖q‖ = rowRadius band p rows := by
    rw [← Real.sqrt_sq (norm_nonneg q), qsq]
    rfl
  have znorm : ‖z‖ = Real.sqrt (surfaceEnergy band p a) := by
    rw [← Real.sqrt_sq (norm_nonneg z), zsq]
  simpa only [pairing, qnorm, znorm, Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) q z

/-- The finite row radius is attained; it is not a sum of modal scalar error squares. -/
theorem rowRadius_attained (p : Point) (rows : ι → PhaseVector) :
    ∃ a : ι → PhaseVector, rowValue rows a = rowRadius band p rows ^ 2 ∧
      surfaceEnergy band p a = rowRadius band p rows ^ 2 := by
  let a : ι → PhaseVector := fun i => (restoringWeight p (band.frequency i))⁻¹ • rows i
  refine ⟨a, ?_, ?_⟩
  · rw [rowRadius_sq]
    apply Finset.sum_congr rfl
    intro i _
    simp [a, real_inner_smul_right, div_eq_mul_inv, mul_comm]
  · rw [rowRadius_sq]
    apply Finset.sum_congr rfl
    intro i _
    simp only [a, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
    field_simp [(restoringWeight_pos p (band.frequency i)).ne']

theorem band_mean_height (r : Rectangle) (a : ι → PhaseVector) :
    r.mean (bandHeight band a) = rowValue (fun i => moment r (band.frequency i).wavevector) a := by
  change r.mean (fun x => ∑ i, height (band.frequency i).wavevector (a i) x) = _
  rw [r.mean_sum Finset.univ _ (fun i _ => height_continuous _ _)]
  simp only [mean_height, heightFunctional, innerSL_apply_apply, rowValue]

theorem band_mean_slope (r : Rectangle) (a : ι → PhaseVector) (d : Horizontal) :
    r.mean (bandSlope band a d) =
      rowValue (fun i => slopeMoment r (band.frequency i).wavevector d) a := by
  change r.mean (fun x => ∑ i, slope (band.frequency i).wavevector (a i) d x) = _
  rw [r.mean_sum Finset.univ _ (fun i _ => slope_continuous _ _ _)]
  simp only [mean_slope, slopeFunctional, innerSL_apply_apply, rowValue]

theorem band_height_observation_bound (p : Point) (r : Rectangle) (a : ι → PhaseVector) :
    |r.mean (bandHeight band a)| ≤
      rowRadius band p (fun i => moment r (band.frequency i).wavevector) *
        Real.sqrt (surfaceEnergy band p a) := by
  rw [band_mean_height]
  exact rowValue_bound band p _ a

theorem band_slope_observation_bound (p : Point) (r : Rectangle) (a : ι → PhaseVector) (d : Horizontal) :
    |r.mean (bandSlope band a d)| ≤
      rowRadius band p (fun i => slopeMoment r (band.frequency i).wavevector d) *
        Real.sqrt (surfaceEnergy band p a) := by
  rw [band_mean_slope]
  exact rowValue_bound band p _ a

def retain [DecidableEq ι] (s : Finset ι) (a : ι → PhaseVector) (i : ι) : PhaseVector :=
  if i ∈ s then a i else 0

theorem rowValue_retained_difference [DecidableEq ι] (s : Finset ι) (rows a : ι → PhaseVector) :
    rowValue rows a - rowValue rows (retain s a) =
      rowValue (fun i => if i ∈ s then 0 else rows i) a := by
  rw [rowValue, rowValue, ← Finset.sum_sub_distrib, rowValue]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [retain, hi]

theorem omitted_observation_bound [DecidableEq ι] (p : Point) (s : Finset ι)
    (rows a : ι → PhaseVector) :
    |rowValue rows a - rowValue rows (retain s a)| ≤
      rowRadius band p (fun i => if i ∈ s then 0 else rows i) * Real.sqrt (surfaceEnergy band p a) := by
  rw [rowValue_retained_difference]
  exact rowValue_bound band p _ a

end FiniteBand

end
end Navier.Semantics.FreeSurfaceFiniteFootprint

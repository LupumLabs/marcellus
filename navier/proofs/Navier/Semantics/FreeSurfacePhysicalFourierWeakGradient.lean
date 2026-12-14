import Navier.Semantics.FreeSurfacePhysicalFourierFinite
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The synthesized slope is the periodic distributional gradient of the physical height. -/

namespace Navier.Semantics.FreeSurfacePhysicalFourier

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceHorizontalRealization FreeSurfaceModeIndex FreeSurfaceModeStateSpace
open FreeSurfaceGlobalStateSpace
open scoped Topology ENNReal BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- Continuous periodic tests with their actual continuous coordinate derivatives. -/
structure PeriodicTest where
  value : Horizontal → ℝ
  coordinateDerivative : Fin 2 → Horizontal → ℝ
  continuous : Continuous value
  derivative_continuous : ∀ j, Continuous (coordinateDerivative j)
  derivative : ∀ j x t, HasDerivAt (fun s : ℝ => value (x + s • Pi.single j 1))
    (coordinateDerivative j (x + t • Pi.single j 1)) t
  periodic : ∀ j x, value (x + period • Pi.single j 1) = value x

def PeriodicTest.ofFDeriv (value : Horizontal → ℝ)
    (differential : Horizontal → Horizontal →L[ℝ] ℝ)
    (derivative : ∀ x, HasFDerivAt value (differential x) x)
    (continuousDifferential : Continuous differential)
    (periodic : ∀ j x, value (x + period • Pi.single j 1) = value x) : PeriodicTest where
  value := value
  coordinateDerivative := fun j x => differential x (Pi.single j 1)
  continuous := continuous_iff_continuousAt.mpr (fun x => (derivative x).continuousAt)
  derivative_continuous := fun _ => continuousDifferential.clm_apply continuous_const
  derivative := fun j x t => by
    have line := ((hasDerivAt_id t).smul_const (Pi.single j (1 : ℝ))).const_add x
    simpa only [one_smul, Function.comp_apply, id_eq] using!
      (derivative (x + t • Pi.single j 1)).comp_hasDerivAt t line
  periodic := periodic

theorem height_line_hasDerivAt (k : Wavevector) (a : PhaseVector) (d x : Horizontal) (t : ℝ) :
    HasDerivAt (fun s : ℝ => height k a (x + s • d))
      (FreeSurfaceHorizontalRealization.slope k a d (x + t • d)) t := by
  have ha : HasDerivAt (fun s : ℝ => angle k (x + s • d)) (directionFactor k d) t := by
    convert! (((hasDerivAt_id t).mul_const (d 0)).const_add (x 0)).const_mul (k 0 : ℝ) |>.add
      ((((hasDerivAt_id t).mul_const (d 1)).const_add (x 1)).const_mul (k 1 : ℝ)) using 1
    simp [directionFactor, angle]
  convert! ((ha.cos.const_mul (a 0)).add (ha.sin.const_mul (a 1))).const_mul (Real.sqrt 2) using 1
  · funext s
    exact height_apply k a (x + s • d)
  · simp [FreeSurfaceHorizontalRealization.slope, angle, directionFactor]
    ring

def modeTest (k : Wavevector) (a : PhaseVector) : PeriodicTest where
  value := height k a
  coordinateDerivative := fun j => FreeSurfaceHorizontalRealization.slope k a (Pi.single j 1)
  continuous := height_continuous _ _
  derivative_continuous := fun _ => slope_continuous _ _ _
  derivative := fun j x t => height_line_hasDerivAt k a (Pi.single j 1) x t
  periodic := fun j x => height_periodic k a x j

theorem mode_axis_integration_by_parts (k : Wavevector) (a : PhaseVector)
    (test : PeriodicTest) (j : Fin 2) (x : Horizontal) :
    (∫ s in (0 : ℝ)..period, height k a (x + s • Pi.single j 1) *
      test.coordinateDerivative j (x + s • Pi.single j 1)) =
      -(∫ s in (0 : ℝ)..period,
        FreeSurfaceHorizontalRealization.slope k a (Pi.single j 1) (x + s • Pi.single j 1) *
          test.value (x + s • Pi.single j 1)) := by
  have lineContinuous : Continuous (fun s : ℝ => x + s • Pi.single j 1) := by fun_prop
  have identity := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := period)
    ((height_continuous k a).comp lineContinuous).continuousOn
    (test.continuous.comp lineContinuous).continuousOn
    (fun t _ => height_line_hasDerivAt k a (Pi.single j 1) x t)
    (fun t _ => test.derivative j x t)
    (((slope_continuous k a (Pi.single j 1)).comp lineContinuous).intervalIntegrable _ _)
    (((test.derivative_continuous j).comp lineContinuous).intervalIntegrable _ _)
  simpa only [Function.comp_apply, height_periodic, test.periodic, zero_smul, add_zero,
    sub_self, zero_sub] using identity

private theorem area_patchMean_swap {f : Horizontal → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂area) = period⁻¹ * ∫ v in (0 : ℝ)..period,
      period⁻¹ * ∫ u in (0 : ℝ)..period, f ![u, v] := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  let g : ℝ × ℝ → ℝ := fun z => f ![z.1, z.2]
  have preserving : MeasurePreserving e area (axisMeasure.prod axisMeasure) :=
    measurePreserving_piFinTwo (fun _ : Fin 2 => axisMeasure)
  have comp : g ∘ e = f := by
    funext x
    have eta : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
    simp only [Function.comp_apply, g, e, MeasurableEquiv.piFinTwo_apply, eta]
  have integrableG : Integrable g (axisMeasure.prod axisMeasure) := by
    apply (preserving.integrable_comp_emb e.measurableEmbedding).mp
    simpa only [comp] using continuous_integrable hf
  calc
    (∫ x, f x ∂area) = ∫ x, g (e x) ∂area :=
      congrArg (fun h : Horizontal → ℝ => ∫ x, h x ∂area) comp.symm
    _ = ∫ z, g z ∂(axisMeasure.prod axisMeasure) := preserving.integral_comp' g
    _ = ∫ v, ∫ u, f ![u, v] ∂axisMeasure ∂axisMeasure := integral_prod_symm g integrableG
    _ = _ := by simp only [integral_axis]

theorem mode_integration_by_parts (k : Wavevector) (a : PhaseVector)
    (test : PeriodicTest) (j : Fin 2) :
    (∫ x, height k a x * test.coordinateDerivative j x ∂area) =
      -(∫ x, FreeSurfaceHorizontalRealization.slope k a (Pi.single j 1) x * test.value x ∂area) := by
  have leftContinuous : Continuous (fun x => height k a x * test.coordinateDerivative j x) :=
    (height_continuous k a).mul (test.derivative_continuous j)
  have rightContinuous : Continuous (fun x =>
      FreeSurfaceHorizontalRealization.slope k a (Pi.single j 1) x * test.value x) :=
    (slope_continuous k a (Pi.single j 1)).mul test.continuous
  fin_cases j
  · change (∫ x, height k a x * test.coordinateDerivative 0 x ∂area) =
      -(∫ x, FreeSurfaceHorizontalRealization.slope k a (Pi.single 0 1) x * test.value x ∂area)
    change Continuous (fun x => height k a x * test.coordinateDerivative 0 x) at leftContinuous
    change Continuous (fun x =>
      FreeSurfaceHorizontalRealization.slope k a (Pi.single 0 1) x * test.value x) at rightContinuous
    rw [area_patchMean_swap leftContinuous, area_patchMean_swap rightContinuous]
    have line (u v : ℝ) : ![0, v] + u • Pi.single (0 : Fin 2) 1 = ![u, v] := by
      funext i
      fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply]
    have each (v : ℝ) :
        (∫ u in (0 : ℝ)..period, height k a ![u, v] * test.coordinateDerivative 0 ![u, v]) =
        -(∫ u in (0 : ℝ)..period,
          FreeSurfaceHorizontalRealization.slope k a (Pi.single 0 1) ![u, v] * test.value ![u, v]) := by
      simpa only [line] using mode_axis_integration_by_parts k a test 0 ![0, v]
    simp_rw [each]
    simp only [mul_neg, intervalIntegral.integral_neg]
  · change (∫ x, height k a x * test.coordinateDerivative 1 x ∂area) =
      -(∫ x, FreeSurfaceHorizontalRealization.slope k a (Pi.single 1 1) x * test.value x ∂area)
    change Continuous (fun x => height k a x * test.coordinateDerivative 1 x) at leftContinuous
    change Continuous (fun x =>
      FreeSurfaceHorizontalRealization.slope k a (Pi.single 1 1) x * test.value x) at rightContinuous
    rw [area_patchMean leftContinuous, area_patchMean rightContinuous]
    unfold patchMean
    have line (u v : ℝ) : ![u, 0] + v • Pi.single (1 : Fin 2) 1 = ![u, v] := by
      funext i
      fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply]
    have each (u : ℝ) :
        (∫ v in (0 : ℝ)..period, height k a ![u, v] * test.coordinateDerivative 1 ![u, v]) =
        -(∫ v in (0 : ℝ)..period,
          FreeSurfaceHorizontalRealization.slope k a (Pi.single 1 1) ![u, v] * test.value ![u, v]) := by
      simpa only [line] using mode_axis_integration_by_parts k a test 1 ![u, 0]
    simp_rw [each]
    simp only [mul_neg, intervalIntegral.integral_neg]

def testDerivativeL2 (test : PeriodicTest) (j : Fin 2) : HeightL2 :=
  toL2 (test.coordinateDerivative j) (test.derivative_continuous j)

def axisVector (j : Fin 2) : SlopeVector := EuclideanSpace.single j 1

def testVectorL2 (test : PeriodicTest) (j : Fin 2) : SlopeL2 :=
  toL2 (fun x => test.value x • axisVector j) (test.continuous.smul continuous_const)

theorem axisVector_inner (j : Fin 2) (v : SlopeVector) : inner ℝ (axisVector j) v = v j := by
  simp [axisVector, EuclideanSpace.inner_single_left]

def IsPeriodicWeakGradient (h : HeightL2) (g : SlopeL2) : Prop :=
  ∀ test : PeriodicTest, ∀ j : Fin 2,
    inner ℝ (testDerivativeL2 test j) h = -inner ℝ (testVectorL2 test j) g

theorem mode_weakGradient (i : Index) (a : PhaseVector) :
    IsPeriodicWeakGradient (heightMode i a) (gradientL2 i a) := by
  intro test j
  change inner ℝ (toL2 (test.coordinateDerivative j) (test.derivative_continuous j))
    (toL2 (height i.1 a) (height_continuous _ _)) =
      -inner ℝ (toL2 (fun x => test.value x • axisVector j) _)
        (toL2 (gradient i.1 a) (gradient_continuous _ _))
  rw [toL2_inner, toL2_inner]
  simp only [RCLike.inner_apply', conj_trivial, real_inner_smul_left, axisVector_inner, gradient_apply]
  rw [← area_patchMean (f := fun x => test.coordinateDerivative j x * height i.1 a x)
      ((test.derivative_continuous j).mul (height_continuous _ _)),
    ← area_patchMean (f := fun x => test.value x *
      FreeSurfaceHorizontalRealization.slope i.1 a (Pi.single j 1) x)
      (test.continuous.mul (slope_continuous _ _ _))]
  simpa only [mul_comm] using mode_integration_by_parts i.1 a test j

/-- The conclusion follows from actual modal derivatives and genuine L2 completion. -/
theorem slopeL2_is_weakGradient (p : Point) (x : State p) :
    IsPeriodicWeakGradient (heightL2 p x) (slopeL2 p x) := by
  intro test j
  have h := (heightL2_hasSum p x).mapL (innerSL ℝ (testDerivativeL2 test j))
  have g := ((slopeL2_hasSum p x).mapL (innerSL ℝ (testVectorL2 test j))).neg
  have same : HasSum
      (fun i => -inner ℝ (testVectorL2 test j) (gradientL2 i (physicalHeight p (frequency i) (x i))))
      (inner ℝ (testDerivativeL2 test j) (heightL2 p x)) :=
    h.congr_fun (fun i => (mode_weakGradient i (physicalHeight p (frequency i) (x i)) test j).symm)
  exact same.unique g

theorem weak_gradient_integral (p : Point) (x : State p) (test : PeriodicTest) (j : Fin 2) :
    (∫ z, heightL2 p x z * test.coordinateDerivative j z ∂area) =
      -(∫ z, slopeL2 p x z j * test.value z ∂area) := by
  have h := slopeL2_is_weakGradient p x test j
  rw [L2.inner_def, L2.inner_def] at h
  have left : (∫ z, inner ℝ (testDerivativeL2 test j z) (heightL2 p x z) ∂area) =
      ∫ z, heightL2 p x z * test.coordinateDerivative j z ∂area := by
    apply integral_congr_ae
    filter_upwards [toL2_ae (test.coordinateDerivative j) (test.derivative_continuous j)] with z hz
    simp only [testDerivativeL2, hz, RCLike.inner_apply', conj_trivial, mul_comm]
  have right : (∫ z, inner ℝ (testVectorL2 test j z) (slopeL2 p x z) ∂area) =
      ∫ z, slopeL2 p x z j * test.value z ∂area := by
    apply integral_congr_ae
    filter_upwards [toL2_ae (fun z => test.value z • axisVector j)
      (test.continuous.smul continuous_const)] with z hz
    simp only [testVectorL2, hz, real_inner_smul_left, axisVector_inner, mul_comm]
  rwa [left, right] at h

theorem patchMean_height_zero (i : Index) (a : PhaseVector) : patchMean (height i.1 a) = 0 := by
  have cosContinuous : Continuous (fun x : Horizontal => Real.cos (angle i.1 x)) := by
    unfold angle
    fun_prop
  have sinContinuous : Continuous (fun x : Horizontal => Real.sin (angle i.1 x)) := by
    unfold angle
    fun_prop
  have representation : height i.1 a =
      (Real.sqrt 2 * a 0) • (fun x => Real.cos (angle i.1 x)) +
      (Real.sqrt 2 * a 1) • (fun x => Real.sin (angle i.1 x)) := by
    funext x
    rw [height_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have cosScaled : Continuous ((Real.sqrt 2 * a 0) • (fun x => Real.cos (angle i.1 x))) := by
    change Continuous (fun x => (Real.sqrt 2 * a 0) * Real.cos (angle i.1 x))
    exact cosContinuous.const_mul _
  have sinScaled : Continuous ((Real.sqrt 2 * a 1) • (fun x => Real.sin (angle i.1 x))) := by
    change Continuous (fun x => (Real.sqrt 2 * a 1) * Real.sin (angle i.1 x))
    exact sinContinuous.const_mul _
  rw [representation, patchMean_add
    (f := (Real.sqrt 2 * a 0) • (fun x => Real.cos (angle i.1 x)))
    (g := (Real.sqrt 2 * a 1) • (fun x => Real.sin (angle i.1 x)))
    cosScaled sinScaled,
    patchMean_smul, patchMean_smul, patchMean_cos, patchMean_sin,
    if_neg (positive_nonzero i.2)]
  ring

def constantOneL2 : HeightL2 := toL2 (fun _ => (1 : ℝ)) continuous_const

theorem heightMode_zero_mean (i : Index) (a : PhaseVector) :
    inner ℝ constantOneL2 (heightMode i a) = 0 := by
  change inner ℝ (toL2 (fun _ => (1 : ℝ)) continuous_const)
    (toL2 (height i.1 a) (height_continuous _ _)) = 0
  rw [toL2_inner]
  simp only [RCLike.inner_apply', conj_trivial, one_mul]
  exact patchMean_height_zero i a

/-- The nonzero canonical index reconstructs zero-mean height; no mean mode is inserted. -/
theorem heightL2_zero_mean (p : Point) (x : State p) : (∫ z, heightL2 p x z ∂area) = 0 := by
  have h := (heightL2_hasSum p x).mapL (innerSL ℝ constantOneL2)
  have zeros : HasSum (fun _ : Index => (0 : ℝ)) 0 := hasSum_zero
  have mean : inner ℝ constantOneL2 (heightL2 p x) = 0 :=
    h.unique (zeros.congr_fun (fun i => heightMode_zero_mean i (physicalHeight p (frequency i) (x i))))
  rw [L2.inner_def] at mean
  have same : (∫ z, inner ℝ (constantOneL2 z) (heightL2 p x z) ∂area) =
      ∫ z, heightL2 p x z ∂area := by
    apply integral_congr_ae
    filter_upwards [toL2_ae (fun _ => (1 : ℝ)) continuous_const] with z hz
    simp only [constantOneL2, hz, RCLike.inner_apply', conj_trivial, one_mul]
  rwa [same] at mean

end
end Navier.Semantics.FreeSurfacePhysicalFourier

import Navier.Semantics.FreeSurfaceModeTractionResponseRegressions
import Navier.Semantics.FreeSurfaceFiniteFootprintRegressions
import Navier.Semantics.FreeSurfaceSourceSpatialObservation

/-! Exact quarter-patch height observations of the admitted traction histories.
The footprint and its quadrature gain are real semantic objects, not rounded
runtime rectangles. Shutters retain the existing original-mass normalization. -/

namespace Navier.Semantics.FreeSurfaceModeTractionObservation

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open FreeSurfaceModeTraction FreeSurfaceModeTractionEvolution FreeSurfaceModeTractionContinuous
open FreeSurfaceModeContinuousKinematicsRegressions FreeSurfaceModeTractionResponseRegressions
open FreeSurfaceModeTractionContinuousProjectionRegressions
open FreeSurfaceHorizontalRealization FreeSurfaceFiniteFootprint FreeSurfaceFiniteFootprintRegressions
open FreeSurfaceSourceHeightExposure (originalMass)
open FreeSurfaceSourceSpatialObservation
open scoped Topology ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def quarterGain : ℝ := 2 * Real.sqrt 2 / Real.pi

theorem quarterGain_pos : 0 < quarterGain := by
  unfold quarterGain
  positivity

def heightMean (a : PhaseVector) : ℝ := quarterPatch.mean (realization .height a)

theorem heightMean_eq (a : PhaseVector) :
    heightMean a = quarterGain * inner ℝ bothMovingPhases a := by
  have momentEq : moment quarterPatch primaryWavevector =
      WithLp.toLp 2 ![quarterGain, quarterGain] := by
    simpa only [primaryWavevector, FreeSurfaceModeFamilyRegressions.unitX, quarterGain] using
      quarter_rectangle_actual_phase_moments.1
  unfold heightMean
  rw [observation_denotes]
  change inner ℝ (moment quarterPatch primaryWavevector) a = _
  rw [momentEq]
  simp only [PiLp.inner_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, bothMovingPhases, Real.inner_apply]
  ring

theorem heightMean_zero : heightMean 0 = 0 := by
  rw [heightMean_eq, inner_zero_right, mul_zero]

def boxDensity (s T t : ℝ) : ℝ := (Ioc s T).indicator (fun _ => 1) t

theorem box_mass {s T : ℝ} (ordered : s ≤ T) :
    originalMass (boxDensity s T) = T - s := by
  unfold originalMass boxDensity
  rw [MeasureTheory.integral_indicator measurableSet_Ioc]
  simp only [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ordered), smul_eq_mul, mul_one]

private theorem box_integral (s T : ℝ) (ordered : s ≤ T) (f : ℝ → ℝ) :
    (∫ t, boxDensity s T t * f t) = ∫ t in s..T, f t := by
  have same : (fun t => boxDensity s T t * f t) = (Ioc s T).indicator f := by
    funext t
    by_cases inside : t ∈ Ioc s T <;> simp [boxDensity, inside]
  rw [same, MeasureTheory.integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le ordered]

def boxExposure (r : Rectangle) (s T : ℝ) (coefficients : ℝ → PhaseVector) : ℝ :=
  spatialExposure r .height (boxDensity s T) (boxDensity s T) coefficients

theorem box_exposure_eq (r : Rectangle) {s T : ℝ} (ordered : s ≤ T)
    (coefficients : ℝ → PhaseVector) :
    boxExposure r s T coefficients =
      (T - s)⁻¹ * ∫ t in s..T, r.mean (realization .height (coefficients t)) := by
  unfold boxExposure spatialExposure
  rw [box_mass ordered, box_integral s T ordered]

theorem scaled_box_exposure_eq (r : Rectangle) (original retained : ℝ) {s T : ℝ}
    (ordered : s ≤ T) (coefficients : ℝ → PhaseVector) :
    spatialExposure r .height (fun t => original * boxDensity s T t)
      (fun t => retained * boxDensity s T t) coefficients =
        (original * (T - s))⁻¹ * retained *
          ∫ t in s..T, r.mean (realization .height (coefficients t)) := by
  have mass : originalMass (fun t => original * boxDensity s T t) = original * (T - s) := by
    rw [originalMass, MeasureTheory.integral_const_mul]
    exact congrArg (fun value => original * value) (box_mass ordered)
  have same : (fun t => retained * boxDensity s T t *
      r.mean (realization .height (coefficients t))) =
      (fun t => retained * (boxDensity s T t * r.mean (realization .height (coefficients t)))) := by
    funext t
    ring
  unfold spatialExposure
  rw [mass, same, MeasureTheory.integral_const_mul, box_integral s T ordered]
  ring

theorem normal_mean_response (p : FreeSurfaceModeFamily.Point)
    {u : ℝ → W p primaryFrequency} (U : ℝ → X p primaryFrequency)
    (hu : MemLp u 2 (timeMeasure 0 2))
    (weak : HasWeakTimeDerivative p primaryFrequency 0 2 u
      (evolutionRhs p primaryFrequency
        (physicalLoad p primaryFrequency normalPulse (fun _ => 0) (fun _ => 0)) u))
    (continuousU : ContinuousOn U (Icc 0 2))
    (aeU : U =ᵐ[timeMeasure 0 2] fun t => stateInclusion p primaryFrequency (u t))
    (initial : U 0 = 0) :
    ∀ t ∈ Ioc (0 : ℝ) 1,
      heightMean (physicalHeight p primaryFrequency (U t)) =
        quarterGain * normalAccumulatedWork p primaryFrequency u t ∧
      0 < heightMean (physicalHeight p primaryFrequency (U t)) := by
  intro t inside
  obtain ⟨positive, work, _⟩ :=
    normal_pulse_response p primaryFrequency U hu weak continuousU aeU initial t inside
  rw [heightMean_eq, ← work]
  exact ⟨rfl, mul_pos quarterGain_pos positive⟩

private theorem mean_continuousOn (p : FreeSurfaceModeFamily.Point)
    (U : ℝ → X p primaryFrequency) (continuousU : ContinuousOn U (Icc 0 2)) :
    ContinuousOn (fun t => heightMean (physicalHeight p primaryFrequency (U t))) (Icc 0 2) := by
  have same : (fun t => heightMean (physicalHeight p primaryFrequency (U t))) =
      (fun t => observation quarterPatch .height (physicalHeight p primaryFrequency (U t))) := by
    funext t
    exact observation_denotes _ _ _
  rw [same]
  exact (observation quarterPatch .height).continuous.comp_continuousOn
    ((physicalHeight p primaryFrequency).continuous.comp_continuousOn continuousU)

theorem normal_box_response (p : FreeSurfaceModeFamily.Point)
    {u : ℝ → W p primaryFrequency} (U : ℝ → X p primaryFrequency)
    (hu : MemLp u 2 (timeMeasure 0 2))
    (weak : HasWeakTimeDerivative p primaryFrequency 0 2 u
      (evolutionRhs p primaryFrequency
        (physicalLoad p primaryFrequency normalPulse (fun _ => 0) (fun _ => 0)) u))
    (continuousU : ContinuousOn U (Icc 0 2))
    (aeU : U =ᵐ[timeMeasure 0 2] fun t => stateInclusion p primaryFrequency (u t))
    (initial : U 0 = 0) {s T : ℝ} (start : 0 ≤ s) (duration : s < T) (upper : T ≤ 1) :
    boxExposure quarterPatch s T (fun t => physicalHeight p primaryFrequency (U t)) =
      quarterGain / (T - s) * ∫ t in s..T, normalAccumulatedWork p primaryFrequency u t ∧
    0 < boxExposure quarterPatch s T (fun t => physicalHeight p primaryFrequency (U t)) := by
  have mean := normal_mean_response p U hu weak continuousU aeU initial
  have inside (t : ℝ) (ht : t ∈ Ioo s T) : t ∈ Ioc (0 : ℝ) 1 :=
    ⟨start.trans_lt ht.1, ht.2.le.trans upper⟩
  constructor
  · rw [box_exposure_eq quarterPatch duration.le]
    have same : (∫ t in s..T, quarterPatch.mean
        (realization .height (physicalHeight p primaryFrequency (U t)))) =
        ∫ t in s..T, quarterGain * normalAccumulatedWork p primaryFrequency u t :=
      intervalIntegral.integral_congr_Ioo_of_le duration.le (fun t ht => (mean t (inside t ht)).1)
    rw [same, intervalIntegral.integral_const_mul]
    simp only [div_eq_mul_inv]
    ring
  · have subinterval : Icc s T ⊆ Icc (0 : ℝ) 2 := Icc_subset_Icc start
      (upper.trans (by norm_num))
    have continuousMean := (mean_continuousOn p U continuousU).mono subinterval
    have positiveIntegral : 0 < ∫ t in s..T, heightMean (physicalHeight p primaryFrequency (U t)) :=
      intervalIntegral.intervalIntegral_pos_of_pos_on
        (continuousMean.intervalIntegrable_of_Icc duration.le)
        (fun t ht => (mean t (inside t ht)).2) duration
    rw [box_exposure_eq quarterPatch duration.le]
    exact mul_pos (inv_pos.mpr (sub_pos.mpr duration)) positiveIntegral

theorem transverse_box_exposure_zero (p : FreeSurfaceModeFamily.Point)
    {u : ℝ → W p primaryFrequency} (U : ℝ → X p primaryFrequency)
    (hu : MemLp u 2 (timeMeasure 0 2))
    (weak : HasWeakTimeDerivative p primaryFrequency 0 2 u
      (evolutionRhs p primaryFrequency
        (physicalLoad p primaryFrequency (fun _ => 0) (fun _ => 0) transversePulse) u))
    (continuousU : ContinuousOn U (Icc 0 2))
    (aeU : U =ᵐ[timeMeasure 0 2] fun t => stateInclusion p primaryFrequency (u t))
    (initial : U 0 = 0) (r : Rectangle) {s T : ℝ}
    (start : 0 ≤ s) (ordered : s ≤ T) (upper : T ≤ 2) :
    boxExposure r s T (fun t => physicalHeight p primaryFrequency (U t)) = 0 := by
  have zeroHeight := (transverse_pulse_response p primaryFrequency U hu weak continuousU aeU initial).2.2.1
  rw [box_exposure_eq r ordered]
  have same : (∫ t in s..T, r.mean (realization .height
      (physicalHeight p primaryFrequency (U t)))) = ∫ _t in s..T, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le ordered
    intro t ht
    change r.mean (realization .height (physicalHeight p primaryFrequency (U t))) = 0
    rw [zeroHeight t ⟨start.trans ht.1.le, ht.2.le.trans upper⟩]
    rw [observation_denotes]
    exact map_zero (observation r .height)
  rw [same]
  simp

end
end Navier.Semantics.FreeSurfaceModeTractionObservation

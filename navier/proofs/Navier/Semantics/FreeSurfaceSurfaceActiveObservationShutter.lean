import Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial
import Navier.Semantics.FreeSurfaceModeTractionObservation

/-! Box exposures retain the original shutter mass under restriction. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter

open Set MeasureTheory FreeSurfaceCellCertificate
open FreeSurfaceSurfaceActiveObservationSpatial
open FreeSurfaceSourceHeightExposure (originalMass)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

abbrev boxDensity := FreeSurfaceModeTractionObservation.boxDensity

def exposure (shutter observed : ℝ → ℝ) (a : ℝ → Fin 2 → PhaseVector) : ℝ :=
  (originalMass shutter)⁻¹ * ∫ t, observed t * observation (a t)

def boxExposure (s T : ℝ) (a : ℝ → Fin 2 → PhaseVector) : ℝ :=
  exposure (boxDensity s T) (boxDensity s T) a

def coveredBoxExposure (s T u v : ℝ) (a : ℝ → Fin 2 → PhaseVector) : ℝ :=
  exposure (boxDensity s T) (boxDensity u v) a

theorem box_mass {s T : ℝ} (ordered : s ≤ T) : originalMass (boxDensity s T) = T - s :=
  FreeSurfaceModeTractionObservation.box_mass ordered

private theorem box_integral {s T : ℝ} (ordered : s ≤ T) (f : ℝ → ℝ) :
    (∫ t, boxDensity s T t * f t) = ∫ t in s..T, f t := by
  have same : (fun t => boxDensity s T t * f t) = (Ioc s T).indicator f := by
    funext t
    by_cases inside : t ∈ Ioc s T <;>
      simp [boxDensity, FreeSurfaceModeTractionObservation.boxDensity, inside]
  rw [same, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le ordered]

theorem box_exposure_eq {s T : ℝ} (ordered : s ≤ T) (a : ℝ → Fin 2 → PhaseVector) :
    boxExposure s T a = (T - s)⁻¹ * ∫ t in s..T, observation (a t) := by
  unfold boxExposure exposure
  rw [box_mass ordered, box_integral ordered]

theorem zero_start_box_exposure {T : ℝ} (positive : 0 < T) (a : ℝ → Fin 2 → PhaseVector) :
    boxExposure 0 T a = T⁻¹ * ∫ t in (0 : ℝ)..T, observation (a t) := by
  simpa only [sub_zero] using box_exposure_eq positive.le a

theorem covered_box_exposure_eq {s T u v : ℝ} (original : s ≤ T) (retained : u ≤ v)
    (a : ℝ → Fin 2 → PhaseVector) :
    coveredBoxExposure s T u v a = (T - s)⁻¹ * ∫ t in u..v, observation (a t) := by
  unfold coveredBoxExposure exposure
  rw [box_mass original, box_integral retained]

theorem covered_constant {s T u v : ℝ} (original : s ≤ T) (retained : u ≤ v)
    (a : Fin 2 → PhaseVector) :
    coveredBoxExposure s T u v (fun _ => a) = (v - u) / (T - s) * observation a := by
  rw [covered_box_exposure_eq original retained, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem observation_continuousOn {s T : ℝ} (a : ℝ → Fin 2 → PhaseVector)
    (continuous : ∀ i, ContinuousOn (fun t => a t i) (Icc s T)) :
    ContinuousOn (fun t => observation (a t)) (Icc s T) := by
  simp_rw [observation_formula]
  exact continuousOn_const.mul
    ((((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0) : PhaseVector →L[ℝ] ℝ).continuous.comp_continuousOn (continuous 0)).add
      (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0) : PhaseVector →L[ℝ] ℝ).continuous.comp_continuousOn (continuous 1)))

theorem covered_difference_bound {s T u v : ℝ} (positive : s < T) (retained : u ≤ v)
    (inside : Icc u v ⊆ Icc s T) (a b : ℝ → Fin 2 → PhaseVector)
    (continuousA : ∀ i, ContinuousOn (fun t => a t i) (Icc s T))
    (continuousB : ∀ i, ContinuousOn (fun t => b t i) (Icc s T))
    (e : Fin 2 → ℝ → ℝ) (continuousE : ∀ i, ContinuousOn (e i) (Icc s T))
    (error : ∀ i, ∀ t ∈ Icc s T, ‖a t i - b t i‖ ≤ e i t) :
    |coveredBoxExposure s T u v a - coveredBoxExposure s T u v b| ≤
      gain / (T - s) * ∫ t in u..v, e 0 t + e 1 t := by
  have intA := ((observation_continuousOn a continuousA).mono inside).intervalIntegrable_of_Icc (μ := volume) retained
  have intB := ((observation_continuousOn b continuousB).mono inside).intervalIntegrable_of_Icc (μ := volume) retained
  have intE := (((continuousE 0).add (continuousE 1)).mono inside).intervalIntegrable_of_Icc (μ := volume) retained
  have compare : (∫ t in u..v, |observation (a t) - observation (b t)|) ≤
      ∫ t in u..v, gain * (e 0 t + e 1 t) := by
    apply intervalIntegral.integral_mono_on retained (intA.sub intB).abs (intE.const_mul gain)
    intro t ht
    exact (observation_difference_bound (a t) (b t)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (error 0 t (inside ht)) (error 1 t (inside ht))) gain_pos.le)
  have bound : |∫ t in u..v, observation (a t) - observation (b t)| ≤
      gain * ∫ t in u..v, e 0 t + e 1 t := by
    have normBound := intervalIntegral.norm_integral_le_integral_norm retained
      (μ := volume) (f := fun t => observation (a t) - observation (b t))
    rw [intervalIntegral.integral_const_mul] at compare
    simpa only [Real.norm_eq_abs] using normBound.trans compare
  rw [covered_box_exposure_eq positive.le retained, covered_box_exposure_eq positive.le retained,
    ← mul_sub, ← intervalIntegral.integral_sub intA intB,
    abs_mul, abs_of_pos (inv_pos.mpr (sub_pos.mpr positive))]
  have scaled := mul_le_mul_of_nonneg_left bound (inv_nonneg.mpr (sub_pos.mpr positive).le)
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using scaled

theorem box_difference_bound {s T : ℝ} (positive : s < T) (a b : ℝ → Fin 2 → PhaseVector)
    (continuousA : ∀ i, ContinuousOn (fun t => a t i) (Icc s T))
    (continuousB : ∀ i, ContinuousOn (fun t => b t i) (Icc s T))
    (e : Fin 2 → ℝ → ℝ) (continuousE : ∀ i, ContinuousOn (e i) (Icc s T))
    (error : ∀ i, ∀ t ∈ Icc s T, ‖a t i - b t i‖ ≤ e i t) :
    |boxExposure s T a - boxExposure s T b| ≤ gain / (T - s) * ∫ t in s..T, e 0 t + e 1 t := by
  exact covered_difference_bound positive positive.le (Subset.refl _) a b continuousA continuousB e continuousE error

end
end Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter

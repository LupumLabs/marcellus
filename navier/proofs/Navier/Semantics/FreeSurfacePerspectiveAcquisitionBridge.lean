import Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullback
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Measure.Sub

/-! Squared primary displacement over supplied correlated label measures and
conditional sensor kernels. Each admitted label supplies its actual optical
state and aperture. There is one division by the full original mass, and no
independence, disintegration, normal, or radiance conclusion. -/

namespace Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridge

open Set MeasureTheory ProbabilityTheory TractionCapBoundary FreeSurfaceOpticalHeight
  FreeSurfacePerspectivePullback FreeSurfacePerspectivePullbackCells
  FreeSurfacePerspectiveLocalErrorPullback
open scoped NNReal ENNReal BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- One admitted label's actual and candidate state, actual aperture, physical
cover, and conditional sensor-density ceiling. Time/exposure correlations
belong to the supplied label measure, rather than an independence premise. -/
structure OpticalFiber where
  eta : Horizontal → ℝ
  zeta : Horizontal → ℝ
  gradientEta : Horizontal → Horizontal
  gradientZeta : Horizontal → Horizontal
  pEta : ℝ≥0
  pZeta : ℝ≥0
  lowerEta : ℝ
  upperEta : ℝ
  lowerZeta : ℝ
  upperZeta : ℝ
  distance : ℝ
  length : ℝ
  length_pos : 0 < length
  actual : GraphData eta gradientEta pEta lowerEta upperEta distance
  candidate : GraphData zeta gradientZeta pZeta lowerZeta upperZeta distance
  sensor : SensorRegion pEta distance
  candidate_contraction : (sensor.a0:ℝ)*(pZeta:ℝ) < 1
  centers : Finset Horizontal
  cover : CellCover length centers (selected sensor.aperture distance eta sensor.region)
  periodic : PeriodicPhysical length (fun X => (eta X-zeta X)^2)
  densityCeiling : ℝ≥0

namespace OpticalFiber

def squaredError (f : OpticalFiber) (u : Horizontal) : ℝ :=
  ‖surfacePoint f.actual f.sensor u -
    surfacePoint f.candidate (candidateSensor f.sensor f.candidate_contraction) u‖^2

theorem squaredError_measurable (f : OpticalFiber) : Measurable f.squaredError :=
  ((surfacePoint_measurable f.actual f.sensor).sub
    (surfacePoint_measurable f.candidate
      (candidateSensor f.sensor f.candidate_contraction))).norm.pow_const 2

/-- `geometryFactor` already contains the position, Jacobian, cell-count,
and physical-area factors. Each of them occurs once in this bound. -/
def bound (f : OpticalFiber) : ℝ :=
  (f.densityCeiling:ℝ) * geometryFactor f.pEta f.pZeta f.upperEta f.distance
    f.sensor.a0 f.length f.centers *
      (∫ x, (f.eta (physicalPoint f.length x)-f.zeta (physicalPoint f.length x))^2
        ∂TractionCapStationaryMoments.area)

theorem squaredError_integrable (f : OpticalFiber) (ν : Measure Horizontal)
    (density : ν ≤ f.densityCeiling • volume.restrict f.sensor.region) :
    Integrable f.squaredError ν :=
  squared_error_integrable f.length_pos f.actual f.candidate f.sensor
    f.candidate_contraction f.centers f.cover ν f.densityCeiling density

theorem squaredError_integral_le (f : OpticalFiber) (ν : Measure Horizontal)
    (density : ν ≤ f.densityCeiling • volume.restrict f.sensor.region) :
    (∫ u, f.squaredError u ∂ν) ≤ f.bound :=
  squared_error_integral_le f.length_pos f.actual f.candidate f.sensor
    f.candidate_contraction f.centers f.cover f.periodic ν f.densityCeiling density

end OpticalFiber

/-- Integrate conditional bounds over the actual label law. The supplied
kernel need not be a probability kernel; retained fiber masses are preserved. -/
theorem integral_compProd_le
    {Ξ : Type*} [MeasurableSpace Ξ] (σ : Measure Ξ) [SFinite σ]
    (κ : Kernel Ξ Horizontal) [IsSFiniteKernel κ]
    (e : Ξ × Horizontal → ℝ) (b : Ξ → ℝ)
    (joint : Integrable e (σ.compProd κ)) (budget : Integrable b σ)
    (conditional : ∀ᵐ ξ ∂σ, (∫ u, e (ξ,u) ∂κ ξ) ≤ b ξ) :
    (∫ z, e z ∂σ.compProd κ) ≤ ∫ ξ, b ξ ∂σ := by
  rw [Measure.integral_compProd joint]
  exact integral_mono_ae joint.integral_compProd budget conditional

/-- Unnormalized optical bound for the supplied correlated acquisition law.
This can be transported to a larger original acquisition without changing
that acquisition's global denominator. -/
theorem squared_error_compProd_le
    {Ξ : Type*} [MeasurableSpace Ξ] (σ : Measure Ξ) [SFinite σ]
    (κ : Kernel Ξ Horizontal) [IsSFiniteKernel κ]
    (f : Ξ → OpticalFiber)
    (density : ∀ᵐ ξ ∂σ,
      κ ξ ≤ (f ξ).densityCeiling • volume.restrict (f ξ).sensor.region)
    (joint : Integrable (fun z : Ξ × Horizontal => (f z.1).squaredError z.2)
      (σ.compProd κ))
    (budget : Integrable (fun ξ => (f ξ).bound) σ) :
    (∫ z, (f z.1).squaredError z.2 ∂σ.compProd κ) ≤
      ∫ ξ, (f ξ).bound ∂σ := by
  apply integral_compProd_le σ κ _ _ joint budget
  filter_upwards [density] with ξ hξ
  exact (f ξ).squaredError_integral_le (κ ξ) hξ

/-- Only admitted labels belong to this theorem's label type. Conditional
density is required at each compared label, including any retained atoms. -/
theorem original_normalized_squared_error_le
    {Ξ : Type*} [MeasurableSpace Ξ] (σ : Measure Ξ) [SFinite σ]
    (κ0 κ : Kernel Ξ Horizontal) [IsSFiniteKernel κ0] [IsSFiniteKernel κ]
    [IsFiniteMeasure (σ.compProd κ0)]
    (originalPositive : 0 < (σ.compProd κ0).real univ)
    (_retained : σ.compProd κ ≤ σ.compProd κ0)
    (f : Ξ → OpticalFiber)
    (density : ∀ᵐ ξ ∂σ,
      κ ξ ≤ (f ξ).densityCeiling • volume.restrict (f ξ).sensor.region)
    (joint : Integrable (fun z : Ξ × Horizontal => (f z.1).squaredError z.2)
      (σ.compProd κ))
    (budget : Integrable (fun ξ => (f ξ).bound) σ) :
    (∫ z, (f z.1).squaredError z.2 ∂σ.compProd κ) /
        (σ.compProd κ0).real univ ≤
      (∫ ξ, (f ξ).bound ∂σ) / (σ.compProd κ0).real univ :=
  div_le_div_of_nonneg_right
    (squared_error_compProd_le σ κ f density joint budget) originalPositive.le

/-- Assemble an actual error with a separately bounded omitted component.
Agreement with the optical compared error is needed only under retained
mass. In particular an omitted endpoint or sensor atom needs no optical
state evidence: its actual error remains in the explicit charge. -/
theorem original_normalized_with_charge_le
    {Ω : Type*} [MeasurableSpace Ω]
    (original retained : Measure Ω) [IsFiniteMeasure original]
    (positive : 0 < original.real univ) (le_original : retained ≤ original)
    (actualError comparedError : Ω → ℝ)
    (actual_integrable : Integrable actualError original)
    (agreement : actualError =ᵐ[retained] comparedError)
    (bound charge : ℝ)
    (compared_bound : (∫ z, comparedError z ∂retained) ≤ bound)
    (omitted_charge : (∫ z, actualError z ∂(original-retained)) ≤ charge) :
    (∫ z, actualError z ∂original) / original.real univ ≤
      (bound+charge) / original.real univ := by
  letI : IsFiniteMeasure retained :=
    ⟨lt_of_le_of_lt (le_original univ) (measure_lt_top original univ)⟩
  have retained_integrable := actual_integrable.mono_measure le_original
  have omitted_integrable := actual_integrable.mono_measure
    (Measure.sub_le : original-retained ≤ original)
  have split : original-retained+retained = original := Measure.sub_add_cancel_of_le le_original
  have total : (∫ z, actualError z ∂original) =
      (∫ z, actualError z ∂(original-retained)) +
        (∫ z, comparedError z ∂retained) := by
    calc
      _ = ∫ z, actualError z ∂(original-retained+retained) := by rw [split]
      _ = _ := by rw [integral_add_measure omitted_integrable retained_integrable,
        integral_congr_ae agreement]
  apply div_le_div_of_nonneg_right _ positive.le
  rw [total]
  linarith

end
end Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridge

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridge.OpticalFiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridge.OpticalFiber

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridge.OpticalFiber.squaredError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridge.OpticalFiber.squaredError

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridge.OpticalFiber.squaredError_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridge.OpticalFiber.squaredError_measurable

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridge.OpticalFiber.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridge.OpticalFiber.bound

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridge.OpticalFiber.squaredError_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridge.OpticalFiber.squaredError_integrable

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridge.OpticalFiber.squaredError_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridge.OpticalFiber.squaredError_integral_le

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridge.integral_compProd_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridge.integral_compProd_le

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridge.squared_error_compProd_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridge.squared_error_compProd_le

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridge.original_normalized_squared_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridge.original_normalized_squared_error_le

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridge.original_normalized_with_charge_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridge.original_normalized_with_charge_le

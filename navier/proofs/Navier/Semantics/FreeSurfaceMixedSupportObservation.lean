import Navier.Semantics.FreeSurfaceVisibilityCoverage

/-! Exact-time diffuse response control inside an arbitrary original acquisition.
The camera describes the retained measure only. Physical gradient identification
and the response discrepancy on that same support remain explicit premises. -/

namespace Navier.Semantics.FreeSurfaceMixedSupportObservation

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceHorizontalRealization FreeSurfaceGlobalStateSpace FreeSurfaceGlobalEvolution
open FreeSurfaceCamera FreeSurfaceWeightedObservationMeasure FreeSurfaceVisibilityCoverage
open scoped Topology NNReal ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ}

/-- Domination is required only on the retained acquisition. The time and hit
maps are those of the original observation, rather than a replacement sensor. -/
structure RetainedCamera (o : Observation Ω a b) where
  camera : Camera Ω a b
  original_eq : camera.original = o.retained
  time_eq : camera.time = o.time
  hit_eq : camera.hit = o.hit

namespace RetainedCamera

variable {o : Observation Ω a b} (d : RetainedCamera o)

theorem mass_eq : d.camera.mass = o.retained.real univ := by
  rw [Camera.mass, d.original_eq]

include d in
theorem retained_positive : 0 < o.retained.real univ := d.mass_eq ▸ d.camera.mass_pos

/-- A full diffuse camera is already a retained camera, with no omitted mass. -/
def full (c : Camera Ω a b) : RetainedCamera (Observation.ofCamera c (Coverage.full c)) where
  camera := c
  original_eq := rfl
  time_eq := rfl
  hit_eq := rfl

/-- The existing positive-mass camera is intentionally unavailable at zero retention. -/
theorem no_camera_of_zero (empty : o.retained = 0) : IsEmpty (RetainedCamera o) := by
  refine ⟨fun candidate => ?_⟩
  have positive := candidate.retained_positive
  simp [empty] at positive

variable {p : Point} (ordered : a < b)
  {f g : FreeSurfaceGlobalTraction.Input p a b} {x y : State p}
  (u : Solution f x) (v : Solution g y)

/-- This is the actual camera field, constructed from the two weak solutions. -/
def slopeError : Ω → FreeSurfacePhysicalFourier.SlopeVector :=
  fun z => (sampleSlope d.camera ordered u (Coverage.full d.camera) -
    sampleSlope d.camera ordered v (Coverage.full d.camera)) z

/-- The normalized energy expression from the existing camera theorem. Its
denominator is the retained camera mass; final outputs use the original mass. -/
def energyAverage : ℝ :=
  (1 / (d.camera.mass * p.1.surfaceTension)) *
    ∫ t, (d.camera.beta t : ℝ) * ‖u.trace t - v.trace t‖ ^ 2 ∂d.camera.timeMarginal

include ordered

theorem energyAverage_nonnegative : 0 ≤ energyAverage d u v := by
  exact (E2_nonnegative d.camera ordered u v (Coverage.full d.camera)).trans
    (E2_weighted_time d.camera ordered u v (Coverage.full d.camera))

theorem slopeError_integrable : Integrable (fun z => ‖slopeError d ordered u v z‖) o.retained := by
  rw [← d.original_eq]
  exact (Lp.memLp (sampleSlope d.camera ordered u (Coverage.full d.camera) -
    sampleSlope d.camera ordered v (Coverage.full d.camera))).norm.integrable (by norm_num)

/-- Unnormalize the actual camera L1 estimate before composing it with the
original acquisition. No division by retained mass survives in this numerator. -/
theorem retained_integral_bound :
    (∫ z, ‖slopeError d ordered u v z‖ ∂o.retained) ≤
      d.camera.mass * Real.sqrt (energyAverage d u v) := by
  have holder := E1_sq_le_retained_E2 d.camera ordered u v (Coverage.full d.camera)
  have fraction : (Coverage.full d.camera).fraction = 1 := by
    change d.camera.mass / d.camera.mass = 1
    exact div_self d.camera.mass_pos.ne'
  rw [fraction, one_mul] at holder
  have square := holder.trans (E2_weighted_time d.camera ordered u v (Coverage.full d.camera))
  have root : E1 d.camera ordered u v (Coverage.full d.camera) ≤ Real.sqrt (energyAverage d u v) := by
    apply (sq_le_sq₀ (E1_nonnegative _ _ _ _ _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (energyAverage_nonnegative d ordered u v)]
    exact square
  rw [← d.original_eq]
  calc
    _ = d.camera.mass * E1 d.camera ordered u v (Coverage.full d.camera) := by
      simp only [E1, Coverage.full, slopeError]
      field_simp [d.camera.mass_pos.ne']
    _ ≤ d.camera.mass * Real.sqrt (energyAverage d u v) :=
      mul_le_mul_of_nonneg_left root d.camera.mass_pos.le

/-- The local response premise must identify the actual sampled physical
gradient discrepancy on the retained support. It supplies no optical geometry. -/
theorem response_bound {first second : Ω → ℝ}
    (firstIntegrable : Integrable first o.original)
    (secondIntegrable : Integrable second o.original) {gain oscillation : ℝ}
    (gainNonnegative : 0 ≤ gain) (oscillationNonnegative : 0 ≤ oscillation)
    (range : ∀ᵐ z ∂o.original, |second z - first z| ≤ oscillation)
    (response : ∀ᵐ z ∂o.retained,
      |second z - first z| ≤ gain * ‖slopeError d ordered u v z‖) :
    |output o second - output o first| ≤
      (gain * (d.camera.mass * Real.sqrt (energyAverage d u v)) +
        oscillation * o.omitted.real univ) / o.mass := by
  apply retained_omitted_bound o firstIntegrable secondIntegrable oscillationNonnegative range
    ((slopeError_integrable d ordered u v).const_mul gain) response
    (chargedBound := le_rfl)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (retained_integral_bound d ordered u v) gainNonnegative

/-- A separately supplied finite radius is checked against the actual energy
expression. This premise is not the final response bound. -/
theorem response_bound_of_radius {first second : Ω → ℝ}
    (firstIntegrable : Integrable first o.original)
    (secondIntegrable : Integrable second o.original) {gain oscillation radius : ℝ}
    (gainNonnegative : 0 ≤ gain) (oscillationNonnegative : 0 ≤ oscillation)
    (radiusNonnegative : 0 ≤ radius) (energy : energyAverage d u v ≤ radius ^ 2)
    (range : ∀ᵐ z ∂o.original, |second z - first z| ≤ oscillation)
    (response : ∀ᵐ z ∂o.retained,
      |second z - first z| ≤ gain * ‖slopeError d ordered u v z‖) :
    |output o second - output o first| ≤
      (gain * (d.camera.mass * radius) + oscillation * o.omitted.real univ) / o.mass := by
  have root : Real.sqrt (energyAverage d u v) ≤ radius := by
    exact (Real.sqrt_le_sqrt energy).trans_eq (Real.sqrt_sq radiusNonnegative)
  exact (response_bound d ordered u v firstIntegrable secondIntegrable
    gainNonnegative oscillationNonnegative range response).trans
    (div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left root d.camera.mass_pos.le)
        gainNonnegative) le_rfl) o.mass_pos.le)

/-- A Lipschitz response can consume the constructed sampled gradients
directly. Identification of both physical responses is still required on the
same retained acquisition. -/
theorem lipschitz_response_bound {first second : Ω → ℝ}
    (firstIntegrable : Integrable first o.original)
    (secondIntegrable : Integrable second o.original)
    (response : FreeSurfacePhysicalFourier.SlopeVector → ℝ) {gain : ℝ≥0}
    (lipschitz : LipschitzWith gain response) {oscillation : ℝ}
    (oscillationNonnegative : 0 ≤ oscillation)
    (range : ∀ᵐ z ∂o.original, |second z - first z| ≤ oscillation)
    (firstMeaning : first =ᵐ[o.retained] fun z =>
      response (sampleSlope d.camera ordered u (Coverage.full d.camera) z))
    (secondMeaning : second =ᵐ[o.retained] fun z =>
      response (sampleSlope d.camera ordered v (Coverage.full d.camera) z)) :
    |output o second - output o first| ≤
      ((gain : ℝ) * (d.camera.mass * Real.sqrt (energyAverage d u v)) +
        oscillation * o.omitted.real univ) / o.mass := by
  apply response_bound d ordered u v firstIntegrable secondIntegrable
    gain.property oscillationNonnegative range
  have subtraction : slopeError d ordered u v =ᵐ[o.retained] fun z =>
      sampleSlope d.camera ordered u (Coverage.full d.camera) z -
        sampleSlope d.camera ordered v (Coverage.full d.camera) z := by
    rw [← d.original_eq]
    exact Lp.coeFn_sub _ _
  filter_upwards [firstMeaning, secondMeaning, subtraction] with z firstEq secondEq subEq
  rw [firstEq, secondEq]
  have bound := lipschitz.dist_le_mul
    (sampleSlope d.camera ordered v (Coverage.full d.camera) z)
    (sampleSlope d.camera ordered u (Coverage.full d.camera) z)
  rw [Real.dist_eq, dist_eq_norm, norm_sub_rev, ← subEq] at bound
  exact bound

end RetainedCamera

/-- No positive-mass diffuse camera is needed when nothing is retained. All
unresolved original mass is charged using the original normalized output. -/
theorem zero_retention_bound (o : Observation Ω a b) (empty : o.retained = 0)
    {first second : Ω → ℝ}
    (firstIntegrable : Integrable first o.original)
    (secondIntegrable : Integrable second o.original) {oscillation : ℝ}
    (oscillationNonnegative : 0 ≤ oscillation)
    (range : ∀ᵐ z ∂o.original, |second z - first z| ≤ oscillation) :
    |output o second - output o first| ≤
      (0 + oscillation * o.omitted.real univ) / o.mass := by
  apply retained_omitted_bound o firstIntegrable secondIntegrable oscillationNonnegative range
    (error := fun _ => 0) (common := 0) (chargedBound := le_rfl)
  · rw [empty]
    simp
  · rw [empty]
    simp
  · simp

/-- Area-null spatial changes remain invisible on the retained camera, even
when the original acquisition has a spatial atom on that same null set. -/
theorem retained_null_spatial_changes {o : Observation Ω a b} (d : RetainedCamera o)
    (N : Set Horizontal) (null : FreeSurfacePhysicalFourier.area N = 0)
    {F G : ℝ × Horizontal → FreeSurfacePhysicalFourier.SlopeVector}
    (same : ∀ t x, x ∉ N → F (t, x) = G (t, x)) :
    (fun z => F (o.time z, o.hit z)) =ᵐ[o.retained] fun z => G (o.time z, o.hit z) := by
  rw [← d.original_eq, ← d.time_eq, ← d.hit_eq]
  apply pullback_ae d.camera (Coverage.full d.camera)
  have avoid : ∀ᵐ x ∂FreeSurfacePhysicalFourier.area, x ∉ N := by
    simpa only [ae_iff, not_not, setOf_mem_eq] using null
  have productAvoid : ∀ᵐ z ∂d.camera.product, z.2 ∉ N :=
    (Measure.quasiMeasurePreserving_snd
      (μ := d.camera.weightedTime) (ν := FreeSurfacePhysicalFourier.area)).tendsto_ae.eventually avoid
  exact productAvoid.mono (fun z hz => same z.1 z.2 hz)

end
end Navier.Semantics.FreeSurfaceMixedSupportObservation

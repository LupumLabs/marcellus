import Navier.Semantics.FreeSurfaceWeightedObservation

/-! Identification with the accepted density-admitted camera field. -/

namespace Navier.Semantics.FreeSurfaceWeightedCameraCompatibility

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceHorizontalRealization FreeSurfacePhysicalFourier FreeSurfaceModeIndex
open FreeSurfaceWeightedStateSpace FreeSurfaceWeightedEvolution FreeSurfaceWeightedObservationMeasure
open FreeSurfaceWeightedPointSlope FreeSurfaceWeightedPointSlopeEvolution FreeSurfaceWeightedObservation
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {p : Point} {a b : ℝ}
variable (c : FreeSurfaceCamera.Camera Ω a b) (v : FreeSurfaceCamera.Coverage c) (ordered : a < b)
variable {f : Input p a b} {initial : State p} (solution : Solution f initial)

theorem physical_sections : ∀ᵐ t ∂c.timeMarginal,
    ∃ h : MemLp (fun x => jointField solution (t, x)) 2 area,
      h.toLp (fun x => jointField solution (t, x)) =
        slopeL2 p ((erasedSolution solution).trace t) := by
  filter_upwards [c.time_inside_ae] with t ht
  refine ⟨continuous_memLp (slopeTrace solution (FreeSurfaceCamera.clip a b t)).continuous, ?_⟩
  rw [← physical_slope_class solution t]
  apply Lp.ext
  filter_upwards [(continuous_memLp (slopeTrace solution (FreeSurfaceCamera.clip a b t)).continuous).coeFn_toLp,
    toL2_ae (slopeTrace solution t) (slopeTrace solution t).continuous] with x hx hy
  exact hx.trans ((jointField_eq solution ht x).trans hy.symm)

theorem sampledSlope_eq_camera :
    sampledSlope solution (Observation.ofCamera c v) ordered =
      FreeSurfaceCamera.sampleSlope c ordered (erasedSolution solution) v := by
  let hG := jointField_memLp solution ordered c.product
  calc
    _ = FreeSurfaceCamera.sample c v (hG.toLp (jointField solution)) := by
      rw [FreeSurfaceCamera.sample_toLp]
      apply MemLp.toLp_congr
      exact (ae_mono v.le_original) (sampleField_ae solution (Observation.ofCamera c v))
    _ = _ := FreeSurfaceCamera.sampleSlope_representative_independent c ordered
      (erasedSolution solution) hG (physical_sections c solution) v

theorem finiteSample_eq_camera (R : ℕ) :
    finiteSample solution (Observation.ofCamera c v) ordered R =
      FreeSurfaceCamera.finiteSample c ordered (erasedSolution solution) v
        (FreeSurfaceWeightedSquareBand.squareBand R) := rfl

end
end Navier.Semantics.FreeSurfaceWeightedCameraCompatibility

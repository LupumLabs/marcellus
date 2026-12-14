import Navier.Semantics.FreeSurfaceWeakFTC
import Navier.Semantics.FreeSurfaceWeakIntervalRegressions

/-! The general weak FTC admits a genuine corner and ignores arbitrary
pointwise endpoint changes. Zero bottom refers to the canonical trace.
-/
namespace Navier.Semantics.FreeSurfaceWeakFTCRegressions
open Set MeasureTheory FreeSurfaceWeakInterval FreeSurfaceWeakTrace FreeSurfaceWeakPrimitive
open FreeSurfaceWeakFTC FreeSurfaceWeakIntervalRegressions
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

theorem rough_pair_weak_ftc : ramp =ᵐ[depthMeasure] representative ramp rampSlope :=
  weak_ftc ramp_h1

def changedEndpoint : ℝ → ℝ := Function.update ramp 0 7

theorem changedEndpoint_ae : changedEndpoint =ᵐ[volume] ramp := by
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with r hr
  simp only [changedEndpoint, Function.update_of_ne hr]

theorem changedEndpoint_raw_bottom : changedEndpoint 0 = 7 := by simp [changedEndpoint]

theorem changedEndpoint_h1 : IsH1Pair changedEndpoint rampSlope := by
  have sameSlope : rampSlope =ᵐ[volume] rampSlope := Filter.Eventually.of_forall (fun _ => rfl)
  have rampMemLp : MemLp ramp 2 (volume.restrict (Icc (0:ℝ) 1)) := ramp_h1.1
  exact ⟨(memLp_congr_ae (ae_mono Measure.restrict_le_self changedEndpoint_ae.symm)).mp rampMemLp,
    ramp_h1.2.1, ramp_weakDerivative.congr_ae changedEndpoint_ae.symm sameSlope⟩

theorem changedEndpoint_bottom_trace : bottomFormula changedEndpoint rampSlope = 0 := by
  rw [bottomFormula_congr_ae changedEndpoint_ae
    (Filter.Eventually.of_forall (fun _ => rfl)), ramp_bottom_trace]

theorem changedEndpoint_top_trace : topFormula changedEndpoint rampSlope = 1/2 := by
  rw [topFormula_congr_ae changedEndpoint_ae
    (Filter.Eventually.of_forall (fun _ => rfl)), ramp_top_trace]

theorem changedEndpoint_zero_bottom : HasZeroBottom changedEndpoint rampSlope :=
  changedEndpoint_bottom_trace

theorem changedEndpoint_canonical_bottom : representative changedEndpoint rampSlope 0 = 0 := by
  rw [representative_bottom, changedEndpoint_bottom_trace]

theorem changedEndpoint_zero_bottom_ftc : changedEndpoint =ᵐ[depthMeasure] primitive rampSlope :=
  weak_ftc_zero_bottom changedEndpoint_h1 changedEndpoint_zero_bottom

theorem pointwise_endpoint_is_not_trace :
    changedEndpoint 0 ≠ representative changedEndpoint rampSlope 0 := by
  rw [changedEndpoint_raw_bottom, changedEndpoint_canonical_bottom]
  norm_num

end
end Navier.Semantics.FreeSurfaceWeakFTCRegressions

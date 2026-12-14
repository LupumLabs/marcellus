import Navier.Semantics.FreeSurfaceWeightedTemporal
import Navier.Semantics.FreeSurfaceWeightedObservation

/-! Fixed-hit temporal slope comparisons retain the original observation mass.
No moving-hit or nonlinear optical regularity is asserted. -/

namespace Navier.Semantics.FreeSurfaceWeightedTemporalObservation

open Set Filter MeasureTheory FreeSurfaceModeFamily FreeSurfaceModeIndex FreeSurfaceWeightedStateSpace
open FreeSurfaceWeightedEvolution FreeSurfaceWeightedPointSlope FreeSurfaceWeightedPointSlopeEvolution
open FreeSurfaceWeightedTemporal FreeSurfaceWeightedObservation FreeSurfaceWeightedObservationMeasure
open scoped Topology ENNReal BigOperators BoundedContinuousFunction

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {p : Point} {a b : ℝ}
variable {f : Input p a b} {initial : State p} (solution : Solution f initial) (o : Observation Ω a b)

def fixedHitIncrement (s t : ℝ) : Ω → FreeSurfacePhysicalFourier.SlopeVector :=
  fun z => (slopeTrace solution t - slopeTrace solution s) (o.hit z)

theorem fixedHitIncrement_memLp (s t : ℝ) :
    MemLp (fixedHitIncrement solution o s t) 2 o.retained := by
  apply MemLp.of_bound
    (((slopeTrace solution t - slopeTrace solution s).continuous.measurable.comp o.hit_measurable).aestronglyMeasurable)
    ‖slopeTrace solution t - slopeTrace solution s‖
  exact Eventually.of_forall (fun z => (slopeTrace solution t - slopeTrace solution s).norm_coe_le_norm (o.hit z))

theorem fixedHit_E1 (ordered : a < b) (R : ℕ) (positive : 1 ≤ R) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    E1 o (fixedHitIncrement solution o s t) ≤ o.fraction * radius solution R s t := by
  apply E1_le_cap o (fixedHitIncrement_memLp solution o s t)
  exact Eventually.of_forall (fun z =>
    ((slopeTrace solution t - slopeTrace solution s).norm_coe_le_norm (o.hit z)).trans
      (slope_increment_le solution ordered R positive hs ht))

theorem fixedHit_E2 (ordered : a < b) (R : ℕ) (positive : 1 ≤ R) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    E2 o (fixedHitIncrement solution o s t) ≤ o.fraction * radius solution R s t ^ 2 := by
  apply E2_le_cap o (fixedHitIncrement_memLp solution o s t)
  exact Eventually.of_forall (fun z => pow_le_pow_left₀ (norm_nonneg _)
    (((slopeTrace solution t - slopeTrace solution s).norm_coe_le_norm (o.hit z)).trans
      (slope_increment_le solution ordered R positive hs ht)) 2)

theorem fixedHit_same_time (s : ℝ) :
    E1 o (fixedHitIncrement solution o s s) = 0 ∧ E2 o (fixedHitIncrement solution o s s) = 0 := by
  simp [fixedHitIncrement, E1, E2]

end
end Navier.Semantics.FreeSurfaceWeightedTemporalObservation

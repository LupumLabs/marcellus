import Navier.FreeSurfaceResponse.Temporal
import Navier.Semantics.RadauEndpointMemory

/-! Scalar homogeneous decay observed through the free-surface stage rate rows. -/

namespace Navier.FreeSurfaceResponse.Temporal

open Navier.Semantics.RadauEndpointMemory

set_option autoImplicit false

theorem decayStep_iff_stageRates {dt rate old first last : ℝ} (nonzero : dt ≠ 0) :
    DecayStep (dt * rate) old first last ↔
      stageRate dt old first last 0 = -rate * first ∧
      stageRate dt old first last 1 = -rate * last := by
  simpa [stageRate] using
    (decayStep_iff_rates (rate := rate) (initial := old) (first := first) (endpoint := last) nonzero)

/-- An exact homogeneous mode with nonzero initial amplitude exposes its
stiffness through the two stored stages. -/
theorem stiffness_of_stageRates {dt rate old first last : ℝ} (stepPositive : 0 < dt)
    (rateNonnegative : 0 ≤ rate) (signal : old ≠ 0)
    (firstRate : stageRate dt old first last 0 = -rate * first)
    (lastRate : stageRate dt old first last 1 = -rate * last) :
    3 * (first - last) / (first + last) = dt * rate :=
  ((decayStep_iff_stageRates stepPositive.ne').mpr ⟨firstRate, lastRate⟩).recover
    (mul_nonneg stepPositive.le rateNonnegative) signal

/-- info: 'Navier.FreeSurfaceResponse.Temporal.stiffness_of_stageRates' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stiffness_of_stageRates

end Navier.FreeSurfaceResponse.Temporal

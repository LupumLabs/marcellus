import Navier.FreeSurfaceGeometrySource.Flow

/-! Successful endpoint expansion retains the stated absolute error budget.
The budget is represented, checked, and applied to the actual returned box. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Expansion

open free_surface.geometry Arithmetic Flow

theorem expand_encloses {interval returned : Interval} {radius : I128} {value other : ℝ}
    (inside : Contains interval value) (distance : |other-value| * scale ≤ radius.val)
    (called : fixed.Enclosure.expand interval radius = ok (.Ok returned)) :
    Contains returned other := by
  by_cases refused : radius < 0#i128
  · simp [fixed.Enclosure.expand, refused] at called
  · simp only [fixed.Enclosure.expand, if_neg refused, lift, bind_tc_ok] at called
    obtain ⟨lower, lowerCall, tail⟩ := continued called (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at tail
    obtain ⟨upper, upperCall, tail⟩ := continued tail (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
    simp only [bind_tc_ok, Result.ok.injEq, core.result.Result.Ok.injEq] at tail
    cases tail
    have lowerValue := checked_sub_value (checked_success lowerCall)
    have upperValue := checked_add_value (checked_success upperCall)
    have absolute : |(other-value)*scale| ≤ radius.val := by
      simpa only [abs_mul, abs_of_pos scale_pos] using distance
    have close := abs_le.mp absolute
    unfold Contains
    dsimp only
    rw [lowerValue, upperValue]
    push_cast
    constructor <;> nlinarith [inside.1, inside.2, close.1, close.2]

theorem width_value {interval : Interval} {returned : I128}
    (called : fixed.Enclosure.width interval = ok (.Ok returned)) :
    returned.val = interval.upper.val-interval.lower.val := by
  simp only [fixed.Enclosure.width, lift, bind_tc_ok] at called
  exact checked_sub_value (checked_success called)

#print axioms expand_encloses
#print axioms width_value

end Navier.FreeSurfaceGeometrySource.Expansion

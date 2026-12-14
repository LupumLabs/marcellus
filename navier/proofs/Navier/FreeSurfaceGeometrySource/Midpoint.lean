import Navier.FreeSurfaceGeometrySource.Expansion
import Navier.FreeSurfaceGeometrySource.SearchMeaning

/-! The actual integer midpoint and the actual selected endpoint radius. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Midpoint

open free_surface.geometry Arithmetic Flow SearchMeaning

theorem midpoint_between {interval : Interval} {returned : I128}
    (ordered : interval.lower.val ≤ interval.upper.val)
    (called : fixed.Enclosure.midpoint interval = ok (.Ok returned)) :
    interval.lower.val ≤ returned.val ∧ returned.val ≤ interval.upper.val := by
  simp only [fixed.Enclosure.midpoint] at called
  obtain ⟨width, widthCall, tail⟩ := continued called (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  have widthValue := Expansion.width_value widthCall
  have widthNonnegative : 0 ≤ width.val := by omega
  obtain ⟨half, halfCall, halfValue⟩ := spec_imp_exists
    (I128.div_spec (x := width) (y := 2#i128) (by scalar_tac) (by scalar_tac))
  simp only [core.result.Result.Insts.CoreOpsTry.branch, halfCall, lift, bind_tc_ok] at tail
  have returnedValue := checked_add_value (checked_success tail)
  have valueMeaning : half.val = width.val / 2 := by
    simpa only [show (2#i128).val = 2 from rfl, Int.tdiv_eq_ediv_of_nonneg widthNonnegative] using halfValue
  omega

private theorem subtraction_value {first second returned : I128}
    (called : (first-second : Result I128) = ok returned) : returned.val = first.val-second.val := by
  have specification := IScalar.sub_equiv first second
  rw [called] at specification
  exact specification.2.1

theorem selected_radius {interval : Interval} {middle first last radius : I128} {parameter : ℝ}
    (middleBetween : interval.lower.val ≤ middle.val ∧ middle.val ≤ interval.upper.val)
    (firstCall : (middle-interval.lower : Result I128) = ok first)
    (lastCall : (interval.upper-middle : Result I128) = ok last)
    (radiusCall : fixed.maximum first last = ok radius)
    (inside : In interval parameter) :
    0 ≤ radius.val ∧ |parameter-real middle| * scale ≤ radius.val := by
  have firstValue := subtraction_value firstCall
  have lastValue := subtraction_value lastCall
  obtain ⟨chosen, chosenCall, chosenValue⟩ := maximum_value first last
  rw [radiusCall] at chosenCall
  cases chosenCall
  have radiusValue : radius.val = max (middle.val-interval.lower.val) (interval.upper.val-middle.val) := by
    simpa only [firstValue, lastValue] using chosenValue
  have firstBound : middle.val-interval.lower.val ≤ radius.val := by
    rw [radiusValue]
    exact le_max_left _ _
  have lastBound : interval.upper.val-middle.val ≤ radius.val := by
    rw [radiusValue]
    exact le_max_right _ _
  have firstBoundReal : (middle.val : ℝ)-interval.lower.val ≤ radius.val := by exact_mod_cast firstBound
  have lastBoundReal : (interval.upper.val : ℝ)-middle.val ≤ radius.val := by exact_mod_cast lastBound
  have lower : (interval.lower.val : ℝ) ≤ parameter*scale := (div_le_iff₀ scale_pos).mp inside.1
  have upper : parameter*scale ≤ (interval.upper.val : ℝ) := (le_div_iff₀ scale_pos).mp inside.2
  refine ⟨by omega, ?_⟩
  rw [← abs_of_pos scale_pos, ← abs_mul]
  apply abs_le.mpr
  have represented : (parameter-real middle)*scale = parameter*scale-middle.val := by
    unfold real
    field_simp [ne_of_gt scale_pos]
  rw [represented]
  constructor <;> linarith only [firstBoundReal, lastBoundReal, lower, upper]

#print axioms midpoint_between
#print axioms selected_radius

end Navier.FreeSurfaceGeometrySource.Midpoint

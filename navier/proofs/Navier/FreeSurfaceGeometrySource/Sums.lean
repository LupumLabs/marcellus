import Navier.FreeSurfaceGeometrySource.Flow

/-! Exact successful checked three-term sums used by admission and rate bounds. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true

namespace Navier.FreeSurfaceGeometrySource.Sums

open free_surface.geometry Arithmetic Flow

theorem add3_value {first second third returned : I128}
    (called : fixed.add3 first second third = ok (.Ok returned)) :
    returned.val = first.val+second.val+third.val := by
  simp only [fixed.add3, lift, bind_tc_ok] at called
  obtain ⟨intermediate, partialCall, tail⟩ := continued called (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at tail
  have firstValue := checked_add_value (checked_success partialCall)
  have lastValue := checked_add_value (checked_success tail)
  omega

#print axioms add3_value

end Navier.FreeSurfaceGeometrySource.Sums

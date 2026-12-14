import Navier.FreeSurfaceGeometrySource.TotalFlow

/-! Total evaluations of the literal Boolean expressions in advance. These
equations carry no root authority; FlagCalls supplies that separate meaning. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true

namespace Navier.FreeSurfaceGeometrySource.FlagTotal

open free_surface.geometry Arithmetic

theorem zero_total (interval : Interval) : ∃ returned,
    (if interval.lower = 0#i128 then ok (decide (interval.upper = 0#i128)) else ok false) =
      (ok returned : Result Bool) := by
  split <;> exact ⟨_, rfl⟩

theorem crossing_total (first last : Interval) : ∃ returned,
    (if first.lower > 0#i128 then
      if last.upper <= 0#i128 then ok true
      else if first.upper < 0#i128 then ok (decide (last.lower >= 0#i128)) else ok false
      else if first.upper < 0#i128 then ok (decide (last.lower >= 0#i128)) else ok false) =
        (ok returned : Result Bool) := by
  repeat' first | exact ⟨_, rfl⟩ | split

theorem joined_total (first last middle crossed : Bool) : ∃ returned,
    (if first then ok true else if last then ok true else if middle then ok true else ok crossed) =
      (ok returned : Result Bool) := by
  cases first <;> cases last <;> cases middle <;> exact ⟨_, rfl⟩

theorem saved_total (established : Bool) (interval : Interval) (previous : Option Interval) :
    ∃ returned, (if established then ok (some interval) else ok previous) = (ok returned : Result (Option Interval)) := by
  cases established <;> exact ⟨_, rfl⟩

#print axioms zero_total
#print axioms crossing_total
#print axioms joined_total
#print axioms saved_total

end Navier.FreeSurfaceGeometrySource.FlagTotal

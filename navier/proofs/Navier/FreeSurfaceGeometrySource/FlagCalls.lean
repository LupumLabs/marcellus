import Navier.FreeSurfaceGeometrySource.Existence

/-! Five actual Boolean-call equations compose into the checked existence
predicate. These are source evaluations, not caller-supplied validity flags. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.FlagCalls

open free_surface.geometry Arithmetic SearchMeaning

theorem establishes {query : Query} {interval first last middle : Interval} {parameter : I128}
    {firstZero lastZero middleZero crossed established : Bool}
    (ordered : interval.lower.val ≤ interval.upper.val)
    (between : interval.lower.val ≤ parameter.val ∧ parameter.val ≤ interval.upper.val)
    (firstInside : Contains first (Meaning.clearance query.graph query.words (real interval.lower)))
    (lastInside : Contains last (Meaning.clearance query.graph query.words (real interval.upper)))
    (middleInside : Contains middle (Meaning.clearance query.graph query.words (real parameter)))
    (firstCall : (if first.lower = 0#i128 then ok (decide (first.upper = 0#i128)) else ok false) = (ok firstZero : Result Bool))
    (lastCall : (if last.lower = 0#i128 then ok (decide (last.upper = 0#i128)) else ok false) = (ok lastZero : Result Bool))
    (middleCall : (if middle.lower = 0#i128 then ok (decide (middle.upper = 0#i128)) else ok false) = (ok middleZero : Result Bool))
    (crossingCall : (if first.lower > 0#i128 then
      if last.upper <= 0#i128 then ok true
      else if first.upper < 0#i128 then ok (decide (last.lower >= 0#i128)) else ok false
      else if first.upper < 0#i128 then ok (decide (last.lower >= 0#i128)) else ok false) = (ok crossed : Result Bool))
    (joinedCall : (if firstZero then ok true else if lastZero then ok true else if middleZero then ok true else ok crossed) =
      (ok established : Result Bool)) : established = true → Exists query interval := by
  apply Existence.flags_establish (query := query) (interval := interval) (first := first) (last := last)
    (middle := middle) (parameter := parameter) (returned := established) ordered between firstInside lastInside middleInside
  rw [firstCall, bind_tc_ok, lastCall, bind_tc_ok, middleCall, bind_tc_ok, crossingCall, bind_tc_ok]
  exact joinedCall

theorem saved_value {choice : Bool} {interval : Interval} {previous saved : Option Interval}
    (called : (if choice then ok (some interval) else ok previous) = (ok saved : Result (Option Interval))) :
    saved = if choice then some interval else previous := by
  cases choice with
  | false =>
    change (ok previous : Result (Option Interval)) = ok saved at called
    change saved = previous
    exact (Result.ok.inj called).symm
  | true =>
    change (ok (some interval) : Result (Option Interval)) = ok saved at called
    change saved = some interval
    exact (Result.ok.inj called).symm

#print axioms establishes
#print axioms saved_value

end Navier.FreeSurfaceGeometrySource.FlagCalls

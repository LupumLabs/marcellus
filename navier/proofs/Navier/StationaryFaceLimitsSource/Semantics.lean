import Navier.StationaryFaceLimits.Dynamics
import Navier.StationaryFaceLimitsSource.Kernel

/-! Interpretation of the checked signs in the real trajectory model. -/

namespace Navier.StationaryFaceLimitsSource

open Aeneas Aeneas.Std Result
open NavierStationaryFaceLimitsSource.stationary_face_limits
open NavierStationaryFaceLimitsSource.stationary_face_limits.words

def analyticSide : FaceGermSide → Navier.StationaryFaceLimits.Side
  | .Lower => .below
  | .Upper => .above

@[simp] theorem analyticSide_orient (side : FaceGermSide) (z : ℝ) :
    (analyticSide side).orient z = sideValue side z := by cases side <;> rfl

/-- With the checked axial conditions, the extracted endpoint test supplies
the duration and normal-side premises of a valid analytic arc. -/
theorem checked_arc_valid (arc : Navier.StationaryFaceLimits.Arc) {side : FaceGermSide}
    (side_eq : arc.side = analyticSide side)
    (left : arc.panel.left ≤ arc.start.x) (right : arc.finish.x ≤ arc.panel.right)
    (axial : 0 < (arc.panel.axial arc.side).rate arc.start.x)
    {duration entry exit : FacePolynomialSign} (dur : HasSign duration arc.duration)
    (start : HasSign entry arc.start.z) (finish : HasSign exit arc.finish.z)
    (accepted : open_segment side duration entry exit = ok true) : arc.Valid := by
  obtain ⟨positive, weakStart, weakFinish, strict⟩ := open_segment_endpoints dur start finish accepted
  refine ⟨positive, left, right, axial, ?_, ?_, ?_⟩
  · simpa only [side_eq, analyticSide_orient] using weakStart
  · simpa only [side_eq, analyticSide_orient] using weakFinish
  · have nonzero {z : ℝ} (h : 0 < sideValue side z) : z ≠ 0 := by
      intro zero
      rw [zero] at h
      cases side <;> simp [sideValue] at h
    exact strict.imp nonzero nonzero

def analyticLabel : StationaryFaceLimitLabel → Navier.StationaryFaceLimits.Label
  | .Deadline => .deadline
  | .Hit => .hit
  | .Low => .low
  | .High => .high

theorem analytic_terminalLabel (deadline lower upper time lateral : ℝ) :
    analyticLabel (terminalLabel deadline lower upper time lateral) =
      Navier.StationaryFaceLimits.classify deadline lower upper time lateral := by
  unfold terminalLabel Navier.StationaryFaceLimits.classify
  split_ifs <;> rfl

theorem checked_label_matches {clock below above : FacePolynomialSign} {label : StationaryFaceLimitLabel}
    {deadline lower upper time lateral : ℝ}
    (clockSign : HasSign clock (time - deadline)) (lowerSign : HasSign below (lateral - lower))
    (upperSign : HasSign above (lateral - upper))
    (checked : classify clock below above = ok label) :
    analyticLabel label = Navier.StationaryFaceLimits.classify deadline lower upper time lateral := by
  have decoded := Result.ok.inj (checked.symm.trans (classify_decodes clockSign lowerSign upperSign))
  rw [decoded, analytic_terminalLabel]

end Navier.StationaryFaceLimitsSource

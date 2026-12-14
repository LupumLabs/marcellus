import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.Report

/-! The origin enclosure as a difference of two full solves driven by the
same prescribed successor loads. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea

open Continuation Projection
open Wake (CheckedCell CheckedWake seed coefficientSurface coefficientSurface_sub)

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The same receipts fix both the affine traction and the temporal method. -/
def RealForcedWake (old : RealState) {cells : List CheckedCell} (path : RealPath cells) : Prop :=
  match path with
  | .nil => True
  | @RealPath.cons cell _ stages rest =>
    RealForced cell.wind old stages ∧ RealForcedWake (realEndState cell.wind stages) rest

def RealPath.sub {cells : List CheckedCell} (a b : RealPath cells) : RealPath cells :=
  match a, b with
  | .nil, .nil => .nil
  | .cons a restA, .cons b restB => .cons (fun j => a j - b j) (restA.sub restB)

theorem RealPath.take_sub {cells : List CheckedCell} (a b : RealPath cells) (n : ℕ) :
    (a.sub b).take n = (a.take n).sub (b.take n) := by
  induction a generalizing n with
  | nil => cases b; cases n <;> rfl
  | @cons cell tail a restA ih =>
    cases b with
    | cons b restB =>
      cases n with
      | zero => rfl
      | succ n =>
        change RealPath.cons (cell := cell) (fun j => a j - b j) ((restA.sub restB).take n) = _
        rw [ih restB n]
        rfl

theorem RealForcedWake.sub {cells : List CheckedCell} {a b : RealPath cells} {oldA oldB : RealState}
    (fitA : RealForcedWake oldA a) (fitB : RealForcedWake oldB b) :
    RealWake (oldA - oldB) (a.sub b) := by
  induction a generalizing oldA oldB with
  | nil => cases b; exact trivial
  | @cons cell tail a restA ih =>
    cases b with
    | cons b restB =>
      exact ⟨real_forced_sub fitA.1 fitB.1, ih fitA.2 fitB.2⟩

theorem realFinalState_sub {cells : List CheckedCell} (a b : RealPath cells) (oldA oldB : RealState) :
    realFinalState (oldA - oldB) (a.sub b) = realFinalState oldA a - realFinalState oldB b := by
  induction a generalizing oldA oldB with
  | nil => cases b; rfl
  | @cons cell tail a restA ih =>
    cases b with
    | cons b restB => exact ih restB (realEndState cell.wind a) (realEndState cell.wind b)

/-- The signed readout bounds corrected-minus-uncorrected elevation for any
two full real solves of the original wind, joined to their respective
source endpoints. -/
theorem source_wake_report_same_wind {c : Trajectory} (inverse : CheckedInverse c.parametersQ c.order)
    (native : NativeSamples c) (a b : Rate) (checked : native.Matches) (solved : native.Solved a b)
    (u : RealRate) (trueSolved : TrueSolve c u) {cells : List CheckedCell}
    (cubic : CheckedWake c.receipt (seed a b) cells) {corrected baseline : RealPath cells}
    (trueFits : RealForcedWake (trueSourceState c u) corrected)
    (baseFits : RealForcedWake (sourceBase c.receipt).coefficients baseline) (elapsed : ℕ) :
    (originReport c inverse a b cells elapsed).Valid c
      (coefficientSurface c.parameters (realFinalState (trueSourceState c u) (corrected.take elapsed)) 0 -
        coefficientSurface c.parameters (realFinalState (sourceBase c.receipt).coefficients (baseline.take elapsed)) 0) := by
  have old : trueSourceState c u - (sourceBase c.receipt).coefficients = impulseState u := by
    rw [trueSourceState, add_sub_cancel_left]
  have difference := trueFits.sub baseFits
  rw [old] at difference
  have result := successful_source_true_area_wake inverse native a b checked solved
    u trueSolved cubic difference elapsed
  rw [show trueWakeSurface c u (corrected.sub baseline) elapsed 0 =
      coefficientSurface c.parameters (realFinalState (trueSourceState c u) (corrected.take elapsed)) 0 -
        coefficientSurface c.parameters (realFinalState (sourceBase c.receipt).coefficients (baseline.take elapsed)) 0 by
      unfold trueWakeSurface
      rw [← old, RealPath.take_sub, realFinalState_sub, coefficientSurface_sub]] at result
  exact result

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea

import Navier.RadauClockAdmissionCapture.Meaning
import Navier.RadauPreparedReturnCapture.Meaning

/-! The admitted clock can be attached to the same accepted prepared
return, with the enclosing solver-to-constructor calls explicit. -/

namespace Navier.RadauClockAdmissionCapture

open Aeneas Aeneas.Std Result
open NavierRadauClockAdmissionCapture.cartesian.stokes3.radau.clock (admitted_times)
open NavierRadauClockSeamCapture (ClockOperations)
open NavierRadauClockDiscrepancyCapture (DiscrepancyOperations)
open NavierRadauClockDiscrepancyCapture.cartesian.stokes3.radau.clock (difference)
open Navier.RadauClockDiscrepancyCapture (LimitAdmitted WordLaws seconds)
open NavierRadauPreparedReturnCapture.cartesian.stokes3
  (FaceVelocity3 KinematicPressure3 Stokes3Budget)
open NavierRadauPreparedReturnCapture.cartesian.stokes3.radau
  (RadauTransport3Receipt RadauTransport3ReceiptParts)
open NavierRadauEndpointLimitCapture.cartesian.stokes3 (StokesState3)
open NavierRadauEndpointLimitCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open Navier.RadauPreparedReturnCapture
  (AcceptedReturn ConvergenceCall converged_fields_successful prepared_time_from_return)
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- The actual compound clock call on the source and the retained
constructor's original duration and limits supplies both clock bounds and
time words of that accepted return. -/
theorem retained_clock_admitted (primitive : ClockOperations) (operations : DiscrepancyOperations)
    (words : WordLaws operations) (linked : primitive.difference = difference operations)
    (converges : ConvergenceCall) (source : StokesState3)
    (velocity : FaceVelocity3 × FaceVelocity3) (pressure : KinematicPressure3 × KinematicPressure3)
    (parts : RadauTransport3ReceiptParts) (start : U64) (budget : Stokes3Budget)
    (p : PreparedRadauTransport3)
    (accepted : AcceptedReturn converges source velocity pressure parts start budget p)
    (admitted : LimitAdmitted parts.limits.stage_time_error)
    (actual : admitted_times primitive operations source.current.time parts.timestep parts.limits =
      ok (.Ok parts.times)) :
    p.candidate.time.bits = p.receipt.times.endpoint.bits ∧
    p.receipt.one_third.time.bits = p.receipt.times.one_third.bits ∧
    p.candidate.step = p.receipt.step ∧
    primitive.addDelta p.source.current.time p.receipt.timestep = ok p.candidate.time ∧
    |seconds p.receipt.times.one_third.bits p.source.current.time.bits p.receipt.timestep.bits 3#u64| ≤
      rationalWord p.receipt.limits.stage_time_error.bits ∧
    |seconds p.receipt.times.endpoint.bits p.source.current.time.bits p.receipt.timestep.bits 1#u64| ≤
      rationalWord p.receipt.limits.stage_time_error.bits := by
  obtain ⟨rows, clocked, firstBound, lastBound⟩ :=
    (admitted_times_exact primitive operations words linked source.current.time parts.timestep
      parts.limits parts.times admitted).mp actual
  obtain ⟨endpoint, first, step, added⟩ := prepared_time_from_return primitive converges source
    velocity pressure parts start budget p accepted rows clocked
  have built := converged_fields_successful velocity pressure parts start budget p.candidate p.receipt
    accepted.fields
  have sameTime := congrArg (fun receipt : RadauTransport3Receipt => receipt.times) built.receiptFields
  have sameDuration := congrArg (fun receipt : RadauTransport3Receipt => receipt.timestep) built.receiptFields
  have sameLimits := congrArg (fun receipt : RadauTransport3Receipt => receipt.limits) built.receiptFields
  refine ⟨endpoint, first, step, ?_, ?_, ?_⟩
  · simpa only [accepted.sourceBorrow, sameDuration] using added
  · simpa only [accepted.sourceBorrow, sameTime, sameDuration, sameLimits] using firstBound
  · simpa only [accepted.sourceBorrow, sameTime, sameDuration, sameLimits] using lastBound

end
end Navier.RadauClockAdmissionCapture

/-- info: 'Navier.RadauClockAdmissionCapture.retained_clock_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauClockAdmissionCapture.retained_clock_admitted

import Navier.RadauClockAdmissionCapture.Funs
import Navier.RadauClockDiscrepancyCapture.Gate
import Navier.RadauClockSeamCapture.Meaning

/-! The actual compound Radau admission uses the two discrepancies in
clock order, both against the original stage-time limit word. -/

namespace Navier.RadauClockAdmissionCapture

open Aeneas Aeneas.Std Result
open NavierRadauClockAdmissionCapture.cartesian.stokes3.radau.clock (admitted_times)
open NavierRadauClockSeamCapture (ClockOperations F64)
open NavierRadauClockSeamCapture.cartesian.stokes3.radau
  (RadauTransport3Error RadauTransport3Times RadauTransport3Stage)
open NavierRadauClockSeamCapture.cartesian.stokes3.radau.clock (Discrepancy times)
open NavierRadauEndpointLimitCapture.cartesian.stokes3.radau (RadauTransport3Limits)
open NavierRadauClockDiscrepancyCapture (DiscrepancyOperations)
open NavierRadauClockDiscrepancyCapture.cartesian.stokes3.radau.clock (difference)
open NavierRadauClockDiscrepancyCapture.cartesian.stokes3.radau.clock.Discrepancy (gate)
open Navier.RadauClockSeamCapture (times_successful)
open Navier.RadauClockDiscrepancyCapture (LimitAdmitted WordLaws seconds
  radau_difference_successful radau_gate_call exceeds_total exceeds_successful)
open Navier.PeriodicPatchTractionSource.SharedArithmetic (bind_success)
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- A clock construction refusal is returned before either stage gate. -/
theorem constructor_refusal (primitive : ClockOperations) (operations : DiscrepancyOperations)
    (source dt : F64) (limits : RadauTransport3Limits) (error : RadauTransport3Error)
    (clocked : times primitive source dt = ok (.Err error)) :
    admitted_times primitive operations source dt limits = ok (.Err error) := by
  unfold admitted_times
  change (do
    let r ← times primitive source dt
    _) = _
  rw [clocked]
  rfl

/-- The one-third refusal wins without a premise on the endpoint. The
original endpoint result is used only after one-third admission. -/
theorem ordered_gates (primitive : ClockOperations) (operations : DiscrepancyOperations)
    (source dt : F64) (limits : RadauTransport3Limits)
    (stored : RadauTransport3Times) (first last : Discrepancy)
    (clocked : times primitive source dt = ok (.Ok (stored, Array.make 2#usize [first, last]))) :
    admitted_times primitive operations source dt limits = (do
      let firstResult ← gate operations first .OneThird limits.stage_time_error
      match firstResult with
      | .Err error => ok (.Err error)
      | .Ok _ =>
        let lastResult ← gate operations last .Endpoint limits.stage_time_error
        match lastResult with
        | .Err error => ok (.Err error)
        | .Ok _ => ok (.Ok stored)) := by
  have firstSlot : Array.index_usize (Array.make 2#usize [first, last]) 0#usize = ok first := rfl
  have lastSlot : Array.index_usize (Array.make 2#usize [first, last]) 1#usize = ok last := rfl
  unfold admitted_times
  change (do
    let status ← times primitive source dt
    _) = _
  rw [clocked, bind_tc_ok]
  change (do
    let first ← Array.index_usize (Array.make 2#usize [first, last]) 0#usize
    _) = _
  rw [firstSlot, bind_tc_ok]
  change (do
    let firstResult ← gate operations first .OneThird limits.stage_time_error
    _) = _
  congr 1
  funext firstResult
  cases firstResult with
  | Err error => rfl
  | Ok success =>
    change (do
      let last ← Array.index_usize (Array.make 2#usize [first, last]) 1#usize
      _) = _
    rw [lastSlot, bind_tc_ok]
    change (do
      let lastResult ← gate operations last .Endpoint limits.stage_time_error
      _) = _
    congr 1
    funext lastResult
    cases lastResult <;> rfl

private theorem gate_verdict (operations : DiscrepancyOperations) (words : WordLaws operations)
    (timestamp source dt : F64) (divisor : U64) (stored : Discrepancy)
    (clocked : difference operations timestamp source dt divisor = ok (.Ok stored))
    (stage : RadauTransport3Stage) (limit : F64) (admitted : LimitAdmitted limit) :
    gate operations stored stage limit =
      ok (if rationalWord limit.bits < |seconds timestamp.bits source.bits dt.bits divisor|
          then .Err (.Clock stage stored.reading limit) else .Ok ()) := by
  have built := (radau_difference_successful operations words timestamp source dt divisor stored clocked).1
  obtain ⟨exceeded, compared⟩ :=
    exceeds_total operations words timestamp source dt divisor stored.exact built limit admitted
  have above := (exceeds_successful operations words timestamp source dt divisor stored.exact
    built limit exceeded compared).2.1
  rw [radau_gate_call operations stored stage limit exceeded compared]
  cases exceeded
  · have below : ¬ rationalWord limit.bits < |seconds timestamp.bits source.bits dt.bits divisor| :=
      fun h => Bool.false_ne_true (above.mpr h)
    rw [if_neg below]
    rfl
  · rw [if_pos (above.mp rfl)]
    rfl

/-- With the actual stored clock and an admitted cap, a positive exact
excess selects the original reading and limit in the first refusing stage. -/
theorem clocked_verdict (primitive : ClockOperations) (operations : DiscrepancyOperations)
    (words : WordLaws operations) (linked : primitive.difference = difference operations)
    (source dt : F64) (limits : RadauTransport3Limits) (stored : RadauTransport3Times)
    (rows : Array Discrepancy 2#usize) (admitted : LimitAdmitted limits.stage_time_error)
    (clocked : times primitive source dt = ok (.Ok (stored, rows))) :
    admitted_times primitive operations source dt limits =
      ok (if rationalWord limits.stage_time_error.bits <
              |seconds stored.one_third.bits source.bits dt.bits 3#u64|
          then .Err (.Clock .OneThird stored.one_third_rounding limits.stage_time_error)
          else if rationalWord limits.stage_time_error.bits <
              |seconds stored.endpoint.bits source.bits dt.bits 1#u64|
          then .Err (.Clock .Endpoint stored.endpoint_rounding limits.stage_time_error)
          else .Ok stored) := by
  obtain ⟨first, last, firstCall, lastCall, rfl, firstRead, lastRead, _, _⟩ :=
    (times_successful primitive source dt stored rows clocked).readDiscrepancies
  rw [linked] at firstCall lastCall
  rw [ordered_gates primitive operations source dt limits stored first last clocked,
    gate_verdict operations words _ _ _ _ _ firstCall .OneThird _ admitted,
    gate_verdict operations words _ _ _ _ _ lastCall .Endpoint _ admitted,
    firstRead, lastRead]
  by_cases firstAbove : rationalWord limits.stage_time_error.bits <
      |seconds stored.one_third.bits source.bits dt.bits 3#u64|
  · simp [firstAbove]
  · by_cases lastAbove : rationalWord limits.stage_time_error.bits <
      |seconds stored.endpoint.bits source.bits dt.bits 1#u64|
    <;> simp [firstAbove, lastAbove]

private theorem constructor_success (primitive : ClockOperations) (operations : DiscrepancyOperations)
    (source dt : F64) (limits : RadauTransport3Limits) (returned : RadauTransport3Times)
    (actual : admitted_times primitive operations source dt limits = ok (.Ok returned)) :
    ∃ stored rows, times primitive source dt = ok (.Ok (stored, rows)) := by
  unfold admitted_times at actual
  obtain ⟨status, clocked, rest⟩ := bind_success (times primitive source dt) _ _ actual
  cases status with
  | Err error => cases rest
  | Ok pair => exact ⟨pair.1, pair.2, clocked⟩

/-- The compound call returns the original successful clock output exactly
when both discrepancies of that output meet the same inclusive word limit. -/
theorem admitted_times_exact (primitive : ClockOperations) (operations : DiscrepancyOperations)
    (words : WordLaws operations) (linked : primitive.difference = difference operations)
    (source dt : F64) (limits : RadauTransport3Limits) (returned : RadauTransport3Times)
    (admitted : LimitAdmitted limits.stage_time_error) :
    admitted_times primitive operations source dt limits = ok (.Ok returned) ↔
      ∃ rows, times primitive source dt = ok (.Ok (returned, rows)) ∧
        |seconds returned.one_third.bits source.bits dt.bits 3#u64| ≤
          rationalWord limits.stage_time_error.bits ∧
        |seconds returned.endpoint.bits source.bits dt.bits 1#u64| ≤
          rationalWord limits.stage_time_error.bits := by
  constructor
  · intro actual
    obtain ⟨stored, rows, clocked⟩ := constructor_success primitive operations source dt limits returned actual
    rw [clocked_verdict primitive operations words linked source dt limits stored rows admitted clocked] at actual
    split at actual
    · cases actual
    · rename_i firstBound
      split at actual
      · cases actual
      · rename_i lastBound
        have same := core.result.Result.Ok.inj (Result.ok.inj actual)
        subst stored
        exact ⟨rows, clocked, le_of_not_gt firstBound, le_of_not_gt lastBound⟩
  · rintro ⟨rows, clocked, firstBound, lastBound⟩
    rw [clocked_verdict primitive operations words linked source dt limits returned rows admitted clocked,
      if_neg (not_lt_of_ge firstBound), if_neg (not_lt_of_ge lastBound)]

end
end Navier.RadauClockAdmissionCapture

/-- info: 'Navier.RadauClockAdmissionCapture.constructor_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauClockAdmissionCapture.constructor_refusal
/-- info: 'Navier.RadauClockAdmissionCapture.ordered_gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauClockAdmissionCapture.ordered_gates
/-- info: 'Navier.RadauClockAdmissionCapture.clocked_verdict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauClockAdmissionCapture.clocked_verdict
/-- info: 'Navier.RadauClockAdmissionCapture.admitted_times_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauClockAdmissionCapture.admitted_times_exact

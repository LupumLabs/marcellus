import Navier.RadauClockDiscrepancyCapture.Gate
import Navier.RadauClockSeamCapture.Meaning

/-! Supply the extracted scalar call to the earlier time constructor and
keep its two original clock operands, words and result slots. -/

namespace Navier.RadauClockDiscrepancyCapture

open Aeneas Aeneas.Std Result
open NavierRadauClockSeamCapture (ClockOperations F64)
open NavierRadauClockSeamCapture.cartesian.stokes3.radau (RadauTransport3Times)
open NavierRadauClockSeamCapture.cartesian.stokes3.radau.clock (Discrepancy times)
open NavierRadauClockDiscrepancyCapture (DiscrepancyOperations)
open NavierRadauClockDiscrepancyCapture.cartesian.stokes3.radau.clock (difference)
open NavierRadauClockDiscrepancyCapture.cartesian.stokes3.radau.clock.Discrepancy (gate)
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)

set_option autoImplicit false

noncomputable section

/-- The same two discrepancies returned by the actual time constructor
supply its exact flags and the inclusive stage gates. -/
theorem stored_flags_and_gates (primitive : ClockOperations)
    (operations : DiscrepancyOperations) (words : WordLaws operations)
    (linked : primitive.difference = difference operations)
    (source dt : F64) (stored : RadauTransport3Times) (rows : Array Discrepancy 2#usize)
    (clocked : times primitive source dt = ok (.Ok (stored, rows)))
    (limit : F64) (admitted : LimitAdmitted limit) :
    ∃ first last,
      rows = Array.make 2#usize [first, last] ∧
      stored.one_third_rounding = first.reading ∧ stored.endpoint_rounding = last.reading ∧
      stored.one_third_rounding_nonzero = decide (seconds stored.one_third.bits source.bits dt.bits 3#u64 ≠ 0) ∧
      stored.endpoint_rounding_nonzero = decide (seconds stored.endpoint.bits source.bits dt.bits 1#u64 ≠ 0) ∧
      (gate operations first .OneThird limit = ok (.Ok ()) ↔
        |seconds stored.one_third.bits source.bits dt.bits 3#u64| ≤ rationalWord limit.bits) ∧
      (gate operations last .Endpoint limit = ok (.Ok ()) ↔
        |seconds stored.endpoint.bits source.bits dt.bits 1#u64| ≤ rationalWord limit.bits) := by
  have returned := Navier.RadauClockSeamCapture.times_successful primitive source dt stored rows clocked
  obtain ⟨first, last, firstCall, lastCall, same, firstRead, lastRead, firstFlag, lastFlag⟩ :=
    returned.readDiscrepancies
  rw [linked] at firstCall lastCall
  have firstExact := (radau_difference_successful operations words _ _ _ _ _ firstCall).2.1
  have lastExact := (radau_difference_successful operations words _ _ _ _ _ lastCall).2.1
  exact ⟨first, last, same, firstRead, lastRead, firstFlag.trans firstExact, lastFlag.trans lastExact,
    radau_gate_exact operations words _ _ _ _ _ firstCall .OneThird limit admitted,
    radau_gate_exact operations words _ _ _ _ _ lastCall .Endpoint limit admitted⟩

end
end Navier.RadauClockDiscrepancyCapture

/-- info: 'Navier.RadauClockDiscrepancyCapture.stored_flags_and_gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauClockDiscrepancyCapture.stored_flags_and_gates

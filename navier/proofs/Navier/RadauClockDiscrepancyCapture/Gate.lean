import Navier.RadauClockDiscrepancyCapture.Comparison

/-! The actual Radau wrapper uses the shared result for admission. The
rounded reading is retained in its report and its typed limit refusal. -/

namespace Navier.RadauClockDiscrepancyCapture

open Aeneas Aeneas.Std Result
open NavierRadauClockDiscrepancyCapture (DiscrepancyOperations F64)
open NavierRadauClockSeamCapture.cartesian.stokes3.radau (RadauTransport3Stage RadauTransport3Error)
open NavierRadauClockDiscrepancyCapture.cartesian.stokes3.radau.clock (Discrepancy difference)
open NavierRadauClockDiscrepancyCapture.cartesian.stokes3.radau.clock.Discrepancy (gate)
open NavierRadauClockDiscrepancyCapture.cartesian.clock.Discrepancy (exceeds)
open Navier.PeriodicPatchTractionSource.SharedArithmetic (bind_success)
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem radau_difference_successful (operations : DiscrepancyOperations) (words : WordLaws operations)
    (timestamp source dt : F64) (d : U64) (returned : Discrepancy)
    (actual : difference operations timestamp source dt d = ok (.Ok returned)) :
    DifferenceReturned operations timestamp source dt d returned.exact ∧
      returned.nonzero = decide (seconds timestamp.bits source.bits dt.bits d ≠ 0) ∧
      returned.reading = returned.exact.reading := by
  unfold difference at actual
  obtain ⟨result, shared, rest⟩ := bind_success
    (NavierRadauClockDiscrepancyCapture.cartesian.clock.difference operations timestamp source dt d) _ _ actual
  cases result with
  | Err error => cases error <;> cases rest
  | Ok clock =>
    cases rest
    have exactClock := difference_successful operations words timestamp source dt d clock shared
    exact ⟨exactClock, exactClock.nonzero, rfl⟩

theorem radau_gate_call (operations : DiscrepancyOperations) (clock : Discrepancy)
    (stage : RadauTransport3Stage) (limit : F64) (exceeded : Bool)
    (actual : exceeds operations clock.exact limit = ok (.Ok exceeded)) :
    gate operations clock stage limit =
      ok (if exceeded then .Err (RadauTransport3Error.Clock stage clock.reading limit) else .Ok ()) := by
  unfold gate
  rw [actual]
  cases exceeded <;> rfl

/-- With a successful stored result and an admitted limit, the actual Radau
gate succeeds exactly on the inclusive magnitude inequality. -/
theorem radau_gate_exact (operations : DiscrepancyOperations) (words : WordLaws operations)
    (timestamp source dt : F64) (d : U64) (clock : Discrepancy)
    (prepared : difference operations timestamp source dt d = ok (.Ok clock))
    (stage : RadauTransport3Stage) (limit : F64) (admitted : LimitAdmitted limit) :
    gate operations clock stage limit = ok (.Ok ()) ↔
      |seconds timestamp.bits source.bits dt.bits d| ≤ rationalWord limit.bits := by
  have returned := (radau_difference_successful operations words timestamp source dt d clock prepared).1
  obtain ⟨exceeded, compared⟩ :=
    exceeds_total operations words timestamp source dt d clock.exact returned limit admitted
  have bound := (exceeds_successful operations words timestamp source dt d clock.exact returned limit exceeded compared).2.2
  rw [radau_gate_call operations clock stage limit exceeded compared, ← bound]
  cases exceeded <;> simp

end
end Navier.RadauClockDiscrepancyCapture

/-- info: 'Navier.RadauClockDiscrepancyCapture.radau_difference_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauClockDiscrepancyCapture.radau_difference_successful

/-- info: 'Navier.RadauClockDiscrepancyCapture.radau_gate_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauClockDiscrepancyCapture.radau_gate_call

/-- info: 'Navier.RadauClockDiscrepancyCapture.radau_gate_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauClockDiscrepancyCapture.radau_gate_exact

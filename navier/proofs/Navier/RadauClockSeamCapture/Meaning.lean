import Navier.RadauClockSeamCapture.Funs
import Navier.Arithmetic.TripleRow
import Navier.PeriodicPatchTractionSource.SharedArithmetic

/-! A successful emitted clock returns the words of its own original
arithmetic calls. The final frame stamp reads those same retained words. -/

namespace Navier.RadauClockSeamCapture

open Aeneas Aeneas.Std Result
open NavierRadauClockSeamCapture (ClockOperations F64)
open NavierRadauClockSeamCapture.cartesian.stokes3 (FaceVelocity3 KinematicPressure3 StokesFrame3)
open NavierRadauClockSeamCapture.cartesian.stokes3.radau
  (RadauTransport3Error RadauTransport3Intermediate RadauTransport3Times stamp_radau_frames)
open NavierRadauClockSeamCapture.cartesian.stokes3.radau.clock (Discrepancy times)
open NavierRadauEndpointLimitCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open Navier.PeriodicPatchTractionSource.SharedArithmetic (bind_success)
open Navier.SourceProofs
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

/-- Exact source calls underlying the returned Radau timestamps and their
retained discrepancy readings. -/
structure ClockReturns (primitive : ClockOperations) (source dt : F64)
    (returned : RadauTransport3Times) (discrepancies : Array Discrepancy 2#usize) : Prop where
  admitted : primitive.admitDuration dt = ok (.Ok ())
  sourceRetained : returned.source = source
  firstAddition : ∃ delta, primitive.thirdDelta dt = ok delta ∧
    primitive.addDelta source delta = ok returned.one_third
  endpointAddition : primitive.addDelta source dt = ok returned.endpoint
  finite : primitive.isFinite source = ok true ∧
    primitive.isFinite returned.one_third = ok true ∧ primitive.isFinite returned.endpoint = ok true
  ordered : primitive.strictlyBefore source returned.one_third = ok true ∧
    primitive.strictlyBefore returned.one_third returned.endpoint = ok true
  readDiscrepancies : ∃ first last,
    primitive.difference returned.one_third source dt 3#u64 = ok (.Ok first) ∧
    primitive.difference returned.endpoint source dt 1#u64 = ok (.Ok last) ∧
    discrepancies = Array.make 2#usize [first, last] ∧
    returned.one_third_rounding = first.reading ∧ returned.endpoint_rounding = last.reading ∧
    returned.one_third_rounding_nonzero = first.nonzero ∧ returned.endpoint_rounding_nonzero = last.nonzero

private theorem successful_guard {α : Type}
    (guard : Result Bool) (tail : Result (core.result.Result α RadauTransport3Error))
    (out : α)
    (called : (do
      let passed ← guard
      if passed then tail else ok (core.result.Result.Err RadauTransport3Error.Time)) = ok (.Ok out)) :
    guard = ok true ∧ tail = ok (.Ok out) := by
  obtain ⟨flag, tested, rest⟩ := bind_success guard _ _ called
  cases flag with
  | false => cases rest
  | true => exact ⟨tested, rest⟩

/-- A successful emitted clock exposes the single endpoint addition and the
two separate first-stage operations on the original duration. -/
theorem times_successful (primitive : ClockOperations) (source dt : F64)
    (returned : RadauTransport3Times) (discrepancies : Array Discrepancy 2#usize)
    (actual : times primitive source dt = ok (.Ok (returned, discrepancies))) :
    ClockReturns primitive source dt returned discrepancies := by
  unfold times at actual
  obtain ⟨status, admitted, rest⟩ := bind_success (primitive.admitDuration dt) _ _ actual
  cases status with
  | Err error => cases rest
  | Ok admittedUnit =>
    cases admittedUnit
    dsimp only [core.result.Result.Insts.CoreOpsTry.branch, Bind.bind, Aeneas.Std.bind] at rest
    obtain ⟨delta, divided, rest⟩ := bind_success (primitive.thirdDelta dt) _ _ rest
    obtain ⟨first, firstAdd, rest⟩ := bind_success (primitive.addDelta source delta) _ _ rest
    obtain ⟨last, lastAdd, rest⟩ := bind_success (primitive.addDelta source dt) _ _ rest
    obtain ⟨finiteSource, rest⟩ := successful_guard (primitive.isFinite source) _ _ rest
    obtain ⟨finiteFirst, rest⟩ := successful_guard (primitive.isFinite first) _ _ rest
    obtain ⟨finiteLast, rest⟩ := successful_guard (primitive.isFinite last) _ _ rest
    obtain ⟨orderedFirst, rest⟩ := successful_guard (primitive.strictlyBefore source first) _ _ rest
    obtain ⟨orderedLast, rest⟩ := successful_guard (primitive.strictlyBefore first last) _ _ rest
    obtain ⟨status, firstDiff, rest⟩ := bind_success (primitive.difference first source dt 3#u64) _ _ rest
    cases status with
    | Err error => cases rest
    | Ok firstReading =>
      dsimp only [core.result.Result.Insts.CoreOpsTry.branch, Bind.bind, Aeneas.Std.bind] at rest
      obtain ⟨status, lastDiff, rest⟩ := bind_success (primitive.difference last source dt 1#u64) _ _ rest
      cases status with
      | Err error => cases rest
      | Ok lastReading =>
        have same := core.result.Result.Ok.inj (Result.ok.inj rest)
        cases same
        exact ⟨admitted, rfl, ⟨delta, divided, firstAdd⟩, lastAdd,
          ⟨finiteSource, finiteFirst, finiteLast⟩, ⟨orderedFirst, orderedLast⟩,
          ⟨firstReading, lastReading, firstDiff, lastDiff, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The stamp simply copies the two native times and step into the frames
with their original stage fields. -/
theorem stamp_time_words (firstVelocity endpointVelocity : FaceVelocity3)
    (firstPressure endpointPressure : KinematicPressure3) (clock : RadauTransport3Times) (step : U64)
    (first : RadauTransport3Intermediate) (endpoint : StokesFrame3)
    (stamped : stamp_radau_frames firstVelocity firstPressure endpointVelocity endpointPressure clock step =
      ok (first, endpoint)) :
    first.time = clock.one_third ∧ endpoint.time = clock.endpoint ∧ endpoint.step = step := by
  unfold stamp_radau_frames at stamped
  cases stamped
  exact ⟨rfl, rfl, rfl⟩

/-- The two named calls supplied by the same prepared result identify its
actual candidate/addition word and its first-stage word. -/
theorem prepared_time_words (primitive : ClockOperations) (p : PreparedRadauTransport3)
    (discrepancies : Array Discrepancy 2#usize)
    (clocked : times primitive p.source.current.time p.receipt.timestep =
      ok (.Ok (p.receipt.times, discrepancies)))
    (stamped : stamp_radau_frames p.receipt.one_third.velocity p.receipt.one_third.pressure
      p.candidate.velocity p.candidate.pressure p.receipt.times p.receipt.step =
        ok (p.receipt.one_third, p.candidate)) :
    ClockReturns primitive p.source.current.time p.receipt.timestep p.receipt.times discrepancies ∧
    p.receipt.times.source.bits = p.source.current.time.bits ∧
    p.receipt.one_third.time.bits = p.receipt.times.one_third.bits ∧
    p.candidate.time.bits = p.receipt.times.endpoint.bits ∧ p.candidate.step = p.receipt.step ∧
    primitive.addDelta p.source.current.time p.receipt.timestep = ok p.candidate.time := by
  have clock := times_successful primitive p.source.current.time p.receipt.timestep _ _ clocked
  obtain ⟨first, endpoint, step⟩ := stamp_time_words _ _ _ _ _ _ _ _ stamped
  refine ⟨clock, congrArg (fun word => word.bits) clock.sourceRetained,
    congrArg (fun word => word.bits) first, congrArg (fun word => word.bits) endpoint, step, ?_⟩
  exact endpoint.symm ▸ clock.endpointAddition

/-- Semantics of the two native binary64 predicates on the clock words. -/
structure Binary64Guards (primitive : ClockOperations) : Prop where
  isFinite : ∀ word, primitive.isFinite word = ok (decide (Word.exponent word.bits < 2047))
  strictlyBefore : ∀ left right, Word.exponent left.bits < 2047 → Word.exponent right.bits < 2047 →
    primitive.strictlyBefore left right = ok (decide (rationalWord left.bits < rationalWord right.bits))

theorem finite_ordered (primitive : ClockOperations) (meaning : Binary64Guards primitive)
    (source dt : F64) (returned : RadauTransport3Times) (discrepancies : Array Discrepancy 2#usize)
    (clocked : ClockReturns primitive source dt returned discrepancies) :
    Word.exponent returned.source.bits < 2047 ∧ Word.exponent returned.one_third.bits < 2047 ∧
    Word.exponent returned.endpoint.bits < 2047 ∧
    rationalWord returned.source.bits < rationalWord returned.one_third.bits ∧
    rationalWord returned.one_third.bits < rationalWord returned.endpoint.bits := by
  obtain ⟨finiteSource, finiteFirst, finiteLast⟩ := clocked.finite
  have sourceFinite := of_decide_eq_true (Result.ok.inj ((meaning.isFinite _).symm.trans finiteSource))
  have firstFinite := of_decide_eq_true (Result.ok.inj ((meaning.isFinite _).symm.trans finiteFirst))
  have lastFinite := of_decide_eq_true (Result.ok.inj ((meaning.isFinite _).symm.trans finiteLast))
  have sourceFirst := of_decide_eq_true (Result.ok.inj
    ((meaning.strictlyBefore _ _ sourceFinite firstFinite).symm.trans clocked.ordered.1))
  have firstLast := of_decide_eq_true (Result.ok.inj
    ((meaning.strictlyBefore _ _ firstFinite lastFinite).symm.trans clocked.ordered.2))
  rw [clocked.sourceRetained]
  exact ⟨sourceFinite, firstFinite, lastFinite, sourceFirst, firstLast⟩

end Navier.RadauClockSeamCapture

/-- info: 'Navier.RadauClockSeamCapture.times_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauClockSeamCapture.times_successful

/-- info: 'Navier.RadauClockSeamCapture.stamp_time_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauClockSeamCapture.stamp_time_words

/-- info: 'Navier.RadauClockSeamCapture.prepared_time_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauClockSeamCapture.prepared_time_words

/-- info: 'Navier.RadauClockSeamCapture.finite_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauClockSeamCapture.finite_ordered

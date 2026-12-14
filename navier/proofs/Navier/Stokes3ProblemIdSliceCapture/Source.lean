import Navier.Stokes3ProblemIdSliceCapture.Funs
import Navier.Stokes3ProblemIdSliceCapture.Written

/-! The native slice and tag constructors retain the exact ordered prefix. -/

namespace Navier.Stokes3ProblemIdSliceCapture

open Aeneas Aeneas.Std Result WP
open NavierStokes3ProblemIdSliceCapture.cartesian.stokes3.certificate.identity
open NavierStokes3ProblemIdSliceCapture.cartesian.stokes3.certificate.arithmetic (Capacity)
open Navier.Stokes3ProblemIdByteCapture (byte_refused byte_returns)
open Navier.Stokes3ProblemIdWriterCapture (encoderPrefix)
open Navier.Stokes3OriginalPhasesCapture (problemTag)

set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem same_byte {N : Usize} (encoder : Encoder N) (value : U8) :
    Encoder.byte encoder value =
      NavierStokes3ProblemIdByteCapture.cartesian.stokes3.certificate.identity.Encoder.byte encoder value := rfl

/-- A slice writes as many of the original leading bytes as fit and returns
`Capacity` precisely when the first remaining byte has no slot. -/
def SliceResult {N : Usize} (initial : Encoder N) (values : Slice U8)
    (output : core.result.Result Unit Capacity × Encoder N) : Prop :=
  Written initial values (min values.val.length (N.val - initial.len.val)) output.2 ∧
    match output.1 with
    | .Ok () => values.val.length ≤ N.val - initial.len.val
    | .Err () => N.val - initial.len.val < values.val.length

private theorem slice_loop_spec {N : Usize} (initial : Encoder N) (values : Slice U8) :
    Encoder.slice_loop ⟨values, 0⟩ initial ⦃ output => SliceResult initial values output ⦄ := by
  unfold Encoder.slice_loop
  apply loop.spec_decr_nat
    (measure := fun (iterator, _) => values.val.length - iterator.i)
    (inv := fun (iterator, current) => iterator.slice = values ∧ iterator.i ≤ values.val.length ∧
      iterator.i ≤ N.val - initial.len.val ∧ Written initial values iterator.i current)
    (post := SliceResult initial values)
    (body := fun (iterator, current) => Encoder.slice_loop.body iterator current)
    (x := (⟨values, 0⟩, initial))
  · rintro ⟨⟨source, index⟩, current⟩ ⟨same, within, fits, written⟩
    change source = values at same
    change index ≤ values.val.length at within
    change index ≤ N.val - initial.len.val at fits
    change Written initial values index current at written
    by_cases more : index < values.val.length
    · have next : core.slice.iter.IteratorSliceIter.next ⟨source, index⟩ =
          ok (some values.val[index], ⟨values, index + 1⟩) := by
        rw [same]
        simp only [core.slice.iter.IteratorSliceIter.next, Slice.len_val, Slice.length, dif_pos more]
        rfl
      by_cases room : current.len.val < N.val
      · obtain ⟨after, called, nextLength, nextFits, _, _⟩ := byte_returns current values.val[index] room
        have body : Encoder.slice_loop.body ⟨source, index⟩ current = ok (.cont (⟨values, index + 1⟩, after)) := by
          simp! only [Encoder.slice_loop.body, next, bind_tc_ok, same_byte, called,
            core.result.Result.Insts.CoreOpsTry.branch]
        simp only [body, spec_ok]
        have exactLength := written.length
        exact ⟨⟨trivial, by omega, by omega, written.advance more called⟩, by omega⟩
      · have refused := byte_refused current values.val[index] (by omega)
        have body : Encoder.slice_loop.body ⟨source, index⟩ current = ok (.done (.Err (), current)) := by
          simp! only [Encoder.slice_loop.body, next, bind_tc_ok, same_byte, refused,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame, core.convert.FromSame.from]
        simp only [body, spec_ok]
        have exactLength := written.length
        have exhausted : index = N.val - initial.len.val := by omega
        have excess : N.val - initial.len.val < values.val.length := by omega
        change Written initial values (min values.val.length (N.val - initial.len.val)) current ∧ _
        rw [Nat.min_eq_right excess.le, ← exhausted]
        exact ⟨written, more⟩
    · have next : core.slice.iter.IteratorSliceIter.next ⟨source, index⟩ = ok (none, ⟨source, index⟩) := by
        simp only [same, core.slice.iter.IteratorSliceIter.next, Slice.len_val, Slice.length, dif_neg more]
      have body : Encoder.slice_loop.body ⟨source, index⟩ current = ok (.done (.Ok (), current)) := by
        simp! only [Encoder.slice_loop.body, next, bind_tc_ok]
      simp only [body, spec_ok]
      have finished : index = values.val.length := by omega
      have admitted : values.val.length ≤ N.val - initial.len.val := by omega
      change Written initial values (min values.val.length (N.val - initial.len.val)) current ∧ _
      rw [Nat.min_eq_left admitted, ← finished]
      exact ⟨written, fits⟩
  · exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, Written.start initial values⟩

theorem slice_spec {N : Usize} (initial : Encoder N) (values : Slice U8) :
    Encoder.slice initial values ⦃ output => SliceResult initial values output ⦄ := by
  simpa only [Encoder.slice, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok]
    using slice_loop_spec initial values

theorem slice_success {N : Usize} (initial : Encoder N) (values : Slice U8) {after : Encoder N}
    (actual : Encoder.slice initial values = ok (.Ok (), after)) :
    values.val.length ≤ N.val - initial.len.val ∧ Written initial values values.val.length after := by
  have model : SliceResult initial values (.Ok (), after) := by
    simpa only [actual, spec_ok] using slice_spec initial values
  obtain ⟨written, admitted⟩ := model
  exact ⟨admitted, Nat.min_eq_left admitted ▸ written⟩

theorem slice_success_bounded {N : Usize} (initial : Encoder N) (values : Slice U8) {after : Encoder N}
    (initialFits : initial.len.val ≤ N.val) (actual : Encoder.slice initial values = ok (.Ok (), after)) :
    after.len.val ≤ N.val := by
  obtain ⟨admitted, written⟩ := slice_success initial values actual
  rw [written.length]
  omega

theorem slice_refused {N : Usize} (initial : Encoder N) (values : Slice U8) {after : Encoder N}
    (actual : Encoder.slice initial values = ok (.Err (), after)) :
    N.val - initial.len.val < values.val.length ∧ after.len.val = max N.val initial.len.val ∧
      Written initial values (N.val - initial.len.val) after := by
  have model : SliceResult initial values (.Err (), after) := by
    simpa only [actual, spec_ok] using slice_spec initial values
  obtain ⟨written, excess⟩ := model
  have committed : Written initial values (N.val - initial.len.val) after :=
    Nat.min_eq_right excess.le ▸ written
  refine ⟨excess, ?_, committed⟩
  rw [committed.length]
  omega

/-- A full or malformed initial encoder refuses a nonempty slice with no
write. An empty slice succeeds and retains the exact same encoder. -/
theorem slice_without_slot {N : Usize} (initial : Encoder N) (values : Slice U8)
    (full : N.val ≤ initial.len.val) :
    Encoder.slice initial values = ok ((if values.val = [] then .Ok () else .Err ()), initial) := by
  obtain ⟨⟨status, after⟩, called, model⟩ := spec_imp_exists (slice_spec initial values)
  have remaining : N.val - initial.len.val = 0 := Nat.sub_eq_zero_of_le full
  have written : Written initial values 0 after := by
    simpa only [remaining, Nat.min_zero] using model.1
  rw [written.zero] at called
  cases status with
  | Ok payload =>
    cases payload
    have empty : values.val = [] := by
      have fits : values.val.length ≤ N.val - initial.len.val := model.2
      exact List.length_eq_zero_iff.mp (by omega)
    rw [if_pos empty]
    exact called
  | Err payload =>
    cases payload
    have excess : N.val - initial.len.val < values.val.length := model.2
    have nonempty : values.val ≠ [] := by
      intro empty
      rw [empty] at excess
      change N.val - initial.len.val < 0 at excess
      omega
    simpa only [if_neg nonempty] using called

/-- With one free slot the first byte is retained before the second's
`Capacity` refusal. The final state includes the actual prefix written. -/
theorem slice_one_slot_then_capacity {N : Usize} (initial : Encoder N) (values : Slice U8)
    (one : N.val - initial.len.val = 1) (more : 1 < values.val.length) :
    ∃ after, Encoder.slice initial values = ok (.Err (), after) ∧ after.len.val = N.val ∧
      Written initial values 1 after := by
  obtain ⟨⟨status, after⟩, called, model⟩ := spec_imp_exists (slice_spec initial values)
  cases status with
  | Ok payload =>
    cases payload
    have fits : values.val.length ≤ N.val - initial.len.val := model.2
    omega
  | Err payload =>
    cases payload
    obtain ⟨_, extent, written⟩ := slice_refused initial values called
    exact ⟨after, called, by omega, one ▸ written⟩

private def blank (N : Usize) : Encoder N := ⟨Array.repeat N 0#u8, 0#usize⟩

def TagResult (N : Usize) (tag : Slice U8) : core.result.Result (Encoder N) Capacity → Prop
  | .Ok encoder => tag.val.length ≤ N.val ∧ encoder.len.val = tag.val.length ∧
      encoderPrefix encoder = tag.val ∧ encoder.bytes.val = tag.val ++ List.replicate (N.val - tag.val.length) 0#u8
  | .Err () => N.val < tag.val.length

theorem encoder_new_spec (N : Usize) (tag : Slice U8) :
    Encoder.new N tag ⦃ returned => TagResult N tag returned ⦄ := by
  obtain ⟨⟨status, after⟩, called, model⟩ := spec_imp_exists (slice_spec (blank N) tag)
  have zero : (blank N).len.val = 0 := rfl
  have empty : encoderPrefix (blank N) = [] := by
    simp only [encoderPrefix, zero, List.take_zero]
  cases status with
  | Ok payload =>
    cases payload
    obtain ⟨admitted, written⟩ := slice_success (blank N) tag called
    have built : Encoder.new N tag = ok (.Ok after) := by
      unfold Encoder.new
      change (Encoder.slice (blank N) tag >>= _) = _
      rw [called]
      rfl
    simp only [built, spec_ok]
    have length := written.length
    have retained := written.retained
    have bytes := written.buffer
    simp only [zero, Nat.sub_zero] at admitted
    simp only [zero, Nat.zero_add] at length
    simp only [empty, List.nil_append, List.take_length] at retained
    rw [empty, zero, List.nil_append, Nat.zero_add] at bytes
    simp only [List.take_length, blank, Array.repeat_val, List.drop_replicate] at bytes
    exact ⟨admitted, length, retained, bytes⟩
  | Err payload =>
    cases payload
    have excess : N.val - (blank N).len.val < tag.val.length := model.2
    have built : Encoder.new N tag = ok (.Err ()) := by
      unfold Encoder.new
      change (Encoder.slice (blank N) tag >>= _) = _
      rw [called]
      rfl
    simp only [built, spec_ok]
    change N.val < tag.val.length
    simpa only [zero, Nat.sub_zero] using excess

theorem problem_tag_bytes : PROBLEM_TAG.val.map UScalar.val = problemTag := by
  unfold PROBLEM_TAG problemTag
  decide

theorem problem_encoder_returns :
    ∃ encoder : Encoder 1024#usize, ProblemId.encoder = ok (.Ok encoder) ∧ encoder.len.val = 34 ∧
      (encoderPrefix encoder).map UScalar.val = problemTag ∧
      encoder.bytes.val = PROBLEM_TAG.val ++ List.replicate 990 0#u8 := by
  have tagLength : PROBLEM_TAG.val.length = 34 := by unfold PROBLEM_TAG; decide
  obtain ⟨status, called, model⟩ := spec_imp_exists (encoder_new_spec 1024#usize PROBLEM_TAG)
  cases status with
  | Err payload =>
    cases payload
    have excess : (1024#usize).val < PROBLEM_TAG.val.length := model
    rw [tagLength] at excess
    change 1024 < 34 at excess
    omega
  | Ok encoder =>
    obtain ⟨_, length, retained, bytes⟩ := model
    refine ⟨encoder, called, length.trans tagLength, ?_, ?_⟩
    · rw [retained, problem_tag_bytes]
    · have zeros : (1024#usize).val - 34 = 990 := by decide
      simpa only [tagLength, zeros] using bytes

end Navier.Stokes3ProblemIdSliceCapture

/-- info: 'Navier.Stokes3ProblemIdSliceCapture.slice_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdSliceCapture.slice_spec

/-- info: 'Navier.Stokes3ProblemIdSliceCapture.slice_one_slot_then_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdSliceCapture.slice_one_slot_then_capacity

/-- info: 'Navier.Stokes3ProblemIdSliceCapture.encoder_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdSliceCapture.encoder_new_spec

/-- info: 'Navier.Stokes3ProblemIdSliceCapture.problem_encoder_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdSliceCapture.problem_encoder_returns

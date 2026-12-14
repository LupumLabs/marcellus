import Navier.Stokes3ProblemIdFieldCapture.Source

/-! The original header and payload both retain any prefix already written. -/

namespace Navier.Stokes3ProblemIdFieldCapture

open Aeneas Aeneas.Std Result WP
open NavierStokes3ProblemIdFieldCapture.cartesian.stokes3.certificate.identity (Encoder)
open NavierStokes3ProblemIdFieldCapture.cartesian.stokes3.certificate.arithmetic (Capacity)
open Navier.Stokes3ProblemIdSliceCapture (Written slice_spec slice_success slice_refused slice_one_slot_then_capacity)
open Navier.Stokes3ProblemIdWriterCapture (encoderPrefix)
open Navier.Stokes3ProblemIdCapture (fixedBytes)

set_option autoImplicit false
set_option maxHeartbeats 2200000

private theorem returned_header {N : Usize} (initial : Encoder N) (values : Slice U8)
    {output : core.result.Result Unit Capacity × Encoder N}
    (admitted : values.val.length ≤ 65535) (actual : Encoder.prefixed initial values = ok output) :
    ∃ status header, Encoder.slice initial (lengthBytes values) = ok (status, header) ∧
      (match status with
        | .Ok _ => Encoder.slice header values
        | .Err cause => ok (.Err cause, header)) = ok output := by
  obtain ⟨⟨status, header⟩, called, _⟩ := spec_imp_exists (slice_spec initial (lengthBytes values))
  have first : Encoder.slice initial (lengthBytes values) = ok (status, header) := by
    rw [slice_shared, called]
  refine ⟨status, header, first, ?_⟩
  rw [prefixed_calls, if_pos admitted, first] at actual
  exact actual

theorem prefixed_success {N : Usize} (initial : Encoder N) (values : Slice U8) {after : Encoder N}
    (actual : Encoder.prefixed initial values = ok (.Ok (), after)) :
    values.val.length ≤ 65535 ∧ after.len.val = initial.len.val + 2 + values.val.length ∧ after.len.val ≤ N.val ∧
      (encoderPrefix after).map UScalar.val =
        (encoderPrefix initial).map UScalar.val ++ fixedBytes 2 values.val.length ++ values.val.map UScalar.val := by
  have fits : values.val.length ≤ 65535 := by
    by_contra! excess
    rw [prefixed_calls, if_neg (not_le_of_gt excess)] at actual
    cases actual
  obtain ⟨status, header, headCall, finalCall⟩ := returned_header initial values fits actual
  cases status with
  | Err cause => cases finalCall
  | Ok payload =>
    cases payload
    have payloadCall : Encoder.slice header values = ok (.Ok (), after) := finalCall
    rw [slice_shared] at headCall payloadCall
    obtain ⟨headFits, headWritten⟩ := slice_success initial (lengthBytes values) headCall
    obtain ⟨payloadFits, payloadWritten⟩ := slice_success header values payloadCall
    have headLength := headWritten.length
    rw [length_bytes_count] at headLength headFits
    have finalLength := payloadWritten.length
    rw [headLength] at finalLength
    have headWords := congrArg (List.map UScalar.val) headWritten.retained
    simp only [List.take_length, List.map_append, length_bytes_words values fits] at headWords
    have finalWords := congrArg (List.map UScalar.val) payloadWritten.retained
    simp only [List.take_length, List.map_append, headWords, List.append_assoc] at finalWords
    exact ⟨fits, finalLength, by omega, by simpa only [List.append_assoc] using finalWords⟩

theorem prefixed_refused {N : Usize} (initial : Encoder N) (values : Slice U8) {after : Encoder N}
    (actual : Encoder.prefixed initial values = ok (.Err (), after)) :
    (65535 < values.val.length ∧ after = initial) ∨
    (values.val.length ≤ 65535 ∧ N.val - initial.len.val < 2 ∧
      Written initial (lengthBytes values) (N.val - initial.len.val) after) ∨
    (values.val.length ≤ 65535 ∧ ∃ header,
      Encoder.slice initial (lengthBytes values) = ok (.Ok (), header) ∧
      Written initial (lengthBytes values) 2 header ∧ N.val - header.len.val < values.val.length ∧
      Written header values (N.val - header.len.val) after) := by
  by_cases fits : values.val.length ≤ 65535
  · obtain ⟨status, header, headCall, finalCall⟩ := returned_header initial values fits actual
    cases status with
    | Err cause =>
      cases cause
      have same : header = after := congrArg Prod.snd (Result.ok.inj finalCall)
      rw [same, slice_shared] at headCall
      obtain ⟨excess, _, written⟩ := slice_refused initial (lengthBytes values) headCall
      rw [length_bytes_count] at excess
      exact Or.inr (Or.inl ⟨fits, excess, written⟩)
    | Ok payload =>
      cases payload
      have payloadCall : Encoder.slice header values = ok (.Err (), after) := finalCall
      have sliceCall : NavierStokes3ProblemIdSliceCapture.cartesian.stokes3.certificate.identity.Encoder.slice
          initial (lengthBytes values) = ok (.Ok (), header) := by
        rw [← slice_shared, headCall]
      have headWritten := (slice_success initial (lengthBytes values) sliceCall).2
      rw [length_bytes_count] at headWritten
      rw [slice_shared] at payloadCall
      obtain ⟨excess, _, written⟩ := slice_refused header values payloadCall
      exact Or.inr (Or.inr ⟨fits, header, headCall, headWritten, excess, written⟩)
  · rw [prefixed_calls, if_neg fits] at actual
    exact Or.inl ⟨Nat.lt_of_not_ge fits, congrArg Prod.snd (Result.ok.inj actual.symm)⟩

/-- The actual header writes its first byte when exactly one slot remains. -/
theorem one_header_byte_then_capacity {N : Usize} (initial : Encoder N) (values : Slice U8)
    (admitted : values.val.length ≤ 65535) (room : N.val - initial.len.val = 1) :
    ∃ after, Encoder.prefixed initial values = ok (.Err (), after) ∧ after.len.val = N.val ∧
      Written initial (lengthBytes values) 1 after := by
  have two : 1 < (lengthBytes values).val.length := by rw [length_bytes_count]; decide
  obtain ⟨after, called, len, written⟩ := slice_one_slot_then_capacity initial (lengthBytes values) room two
  have headRefused : Encoder.slice initial (lengthBytes values) = ok (.Err (), after) := by
    rwa [slice_shared]
  refine ⟨after, ?_, len, written⟩
  rw [prefixed_calls, if_pos admitted, headRefused]
  rfl

theorem negative_frequency_control :
    (NavierStokes3ProblemIdFieldCapture.core.num.I32.to_be_bytes ((-2)#i32)).val.map UScalar.val =
      [255, 255, 255, 254] := by
  rw [signed32_bytes]
  decide

end Navier.Stokes3ProblemIdFieldCapture

/-- info: 'Navier.Stokes3ProblemIdFieldCapture.prefixed_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdFieldCapture.prefixed_success

/-- info: 'Navier.Stokes3ProblemIdFieldCapture.prefixed_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdFieldCapture.prefixed_refused

import Navier.Stokes3ProblemIdNaturalCapture.Loops
import Navier.Stokes3ProblemIdFieldCapture.Prefixed

/-! The native magnitude writer emits the length and minimal byte words. -/

namespace Navier.Stokes3ProblemIdNaturalCapture

open Aeneas Aeneas.Std Result WP
open NavierStokes3ProblemIdNaturalCapture.cartesian.stokes3.certificate.identity (Encoder)
open NavierStokes3ProblemIdNaturalCapture.cartesian.stokes3.certificate.arithmetic (Capacity)
open Navier.Stokes3ProblemIdSliceCapture (SliceResult Written slice_spec)
open Navier.Stokes3ProblemIdFieldCapture (lengthBytes prefixed_success prefixed_refused)
open Navier.Stokes3ProblemIdWriterCapture (encoderPrefix)
open Navier.Stokes3ProblemIdCapture (fixedBytes minimalBytes)
open Navier.SourceProofs.Inventory (value)

set_option autoImplicit false
set_option maxHeartbeats 2600000

private theorem same_state {N : Usize} {left right : Encoder N}
    (count : left.len = right.len) (buffer : left.bytes = right.bytes) : left = right := by
  cases left
  cases right
  simp_all

private theorem slice_result_unique {N : Usize} {initial : Encoder N} {values : Slice U8}
    {left right : core.result.Result Unit Capacity × Encoder N}
    (leftSpec : SliceResult initial values left) (rightSpec : SliceResult initial values right) : left = right := by
  obtain ⟨leftWritten, leftStatus⟩ := leftSpec
  obtain ⟨rightWritten, rightStatus⟩ := rightSpec
  apply Prod.ext
  · rcases left with ⟨left, before⟩
    rcases right with ⟨right, after⟩
    cases left <;> cases right <;> rename_i one two <;> cases one <;> cases two
    · rfl
    · have fits : values.val.length ≤ N.val - initial.len.val := leftStatus
      have excess : N.val - initial.len.val < values.val.length := rightStatus
      omega
    · have excess : N.val - initial.len.val < values.val.length := leftStatus
      have fits : values.val.length ≤ N.val - initial.len.val := rightStatus
      omega
    · rfl
  · apply same_state
    · exact UScalar.eq_of_val_eq (leftWritten.length.trans rightWritten.length.symm)
    · exact Subtype.ext (leftWritten.buffer.trans rightWritten.buffer.symm)

private theorem write_shared {N : Usize} (initial : Encoder N) (limbs : Slice U64) (digits : Usize)
    (payload : Slice U8) (words : payload.val = descending limbs digits.val) (inside : digits.val ≤ 8 * limbs.val.length) :
    Encoder.natural_loop1 initial limbs digits =
      NavierStokes3ProblemIdFieldCapture.cartesian.stokes3.certificate.identity.Encoder.slice initial payload := by
  obtain ⟨actual, wrote, actualSpec⟩ := spec_imp_exists (write_loop_spec initial limbs digits payload words inside)
  obtain ⟨spec, sliced, model⟩ := spec_imp_exists (slice_spec initial payload)
  rw [Navier.Stokes3ProblemIdFieldCapture.slice_shared, wrote, sliced, slice_result_unique actualSpec model]

private theorem header_shared {N : Usize} (initial : Encoder N) (bytes : Slice U8) :
    Encoder.slice initial bytes =
      NavierStokes3ProblemIdFieldCapture.cartesian.stokes3.certificate.identity.Encoder.slice initial bytes := rfl

private theorem convert_shared (count : Usize) :
    NavierStokes3ProblemIdNaturalCapture.U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from count =
      NavierStokes3ProblemIdFieldCapture.U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from count := rfl

private theorem map_err_shared (N : Usize)
    (status : core.result.Result U16 NavierStokes3ProblemIdNaturalCapture.core.num.error.TryFromIntError) :
    NavierStokes3ProblemIdNaturalCapture.core.result.Result.map_err
      (Encoder.natural.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorCapacity N) status () =
    NavierStokes3ProblemIdFieldCapture.core.result.Result.map_err
      (NavierStokes3ProblemIdFieldCapture.cartesian.stokes3.certificate.identity.Encoder.prefixed.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorCapacity
        N) status () := rfl

def magnitudeSlice (limbs : Slice U64) (widthFits : 8 * limbs.val.length ≤ Usize.max) : Slice U8 :=
  ⟨trimmed limbs, (trimmed_length limbs).trans widthFits⟩

/-- The emitted magnitude and the emitted length-prefixed writer agree on
the complete returned encoder and typed status. The width premise makes
the original `usize` multiplication admissible. -/
theorem natural_as_prefixed {N : Usize} (initial : Encoder N) (limbs : Slice U64)
    (widthFits : 8 * limbs.val.length ≤ Usize.max) :
    Encoder.natural initial limbs =
      NavierStokes3ProblemIdFieldCapture.cartesian.stokes3.certificate.identity.Encoder.prefixed
        initial (magnitudeSlice limbs widthFits) := by
  have multiplyFits : (Slice.len limbs).val * (8#usize).val ≤ Usize.max := by
    simp only [Slice.len_val, Slice.length, show (8#usize).val = 8 from rfl, Nat.mul_comm _ 8]
    exact widthFits
  obtain ⟨full, multiplied, fullValue⟩ := spec_imp_exists
    (Usize.mul_spec (x := Slice.len limbs) (y := 8#usize) multiplyFits)
  simp only [Slice.len_val, Slice.length, show (8#usize).val = 8 from rfl, Nat.mul_comm _ 8] at fullValue
  obtain ⟨count, trimmedCall, bound, retained⟩ := spec_imp_exists (trim_loop_spec limbs full (by omega))
  let payload := magnitudeSlice limbs widthFits
  have retainedWords : payload.val = descending limbs count.val := by
    rw [fullValue] at retained
    exact retained.symm
  have countWord : count = Slice.len payload := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, Slice.length, retainedWords, descending_length]
  have payloadCall (afterHeader : Encoder N) : Encoder.natural_loop1 afterHeader limbs count =
      NavierStokes3ProblemIdFieldCapture.cartesian.stokes3.certificate.identity.Encoder.slice afterHeader payload :=
    write_shared afterHeader limbs count payload retainedWords (by omega)
  unfold Encoder.natural NavierStokes3ProblemIdFieldCapture.cartesian.stokes3.certificate.identity.Encoder.prefixed
  simp only [multiplied, trimmedCall, bind_tc_ok, convert_shared, map_err_shared, header_shared, payloadCall]
  rw [countWord]
  rfl

theorem natural_success {N : Usize} (initial : Encoder N) (limbs : Slice U64)
    (widthFits : 8 * limbs.val.length ≤ Usize.max) {after : Encoder N}
    (actual : Encoder.natural initial limbs = ok (.Ok (), after)) :
    (trimmed limbs).length ≤ 65535 ∧ after.len.val = initial.len.val + 2 + (trimmed limbs).length ∧
    after.len.val ≤ N.val ∧ (encoderPrefix after).map UScalar.val = (encoderPrefix initial).map UScalar.val ++
      fixedBytes 2 (trimmed limbs).length ++ minimalBytes (8 * limbs.val.length) (value limbs.val limbs.val.length) := by
  rw [natural_as_prefixed initial limbs widthFits] at actual
  obtain ⟨admitted, len, fits, ordered⟩ := prefixed_success initial (magnitudeSlice limbs widthFits) actual
  change (encoderPrefix after).map UScalar.val =
    (encoderPrefix initial).map UScalar.val ++ fixedBytes 2 (trimmed limbs).length ++
      (trimmed limbs).map UScalar.val at ordered
  rw [trimmed_words] at ordered
  exact ⟨admitted, len, fits, ordered⟩

theorem natural_refused {N : Usize} (initial : Encoder N) (limbs : Slice U64)
    (widthFits : 8 * limbs.val.length ≤ Usize.max) {after : Encoder N}
    (actual : Encoder.natural initial limbs = ok (.Err (), after)) :
    let payload := magnitudeSlice limbs widthFits
    (65535 < payload.val.length ∧ after = initial) ∨
    (payload.val.length ≤ 65535 ∧ N.val - initial.len.val < 2 ∧
      Written initial (lengthBytes payload) (N.val - initial.len.val) after) ∨
    (payload.val.length ≤ 65535 ∧ ∃ header,
      Encoder.slice initial (lengthBytes payload) = ok (.Ok (), header) ∧
      Written initial (lengthBytes payload) 2 header ∧
      N.val - header.len.val < payload.val.length ∧
      Written header payload (N.val - header.len.val) after) := by
  rw [natural_as_prefixed initial limbs widthFits] at actual
  simpa only [header_shared] using prefixed_refused initial (magnitudeSlice limbs widthFits) actual

theorem natural_zero_success {N : Usize} (initial : Encoder N) (limbs : Slice U64)
    (widthFits : 8 * limbs.val.length ≤ Usize.max) (zero : value limbs.val limbs.val.length = 0)
    {after : Encoder N} (actual : Encoder.natural initial limbs = ok (.Ok (), after)) :
    after.len.val = initial.len.val + 2 ∧
      (encoderPrefix after).map UScalar.val = (encoderPrefix initial).map UScalar.val ++ [0, 0] := by
  have empty := trimmed_zero limbs zero
  obtain ⟨_, length, _, ordered⟩ := natural_success initial limbs widthFits actual
  rw [← trimmed_words, empty] at ordered
  rw [empty] at length
  have countBytes : fixedBytes 2 0 = [0, 0] := by decide
  exact ⟨length, by simpa only [List.length_nil, List.map_nil, List.append_nil, countBytes] using ordered⟩

theorem certificate_width (limbs : Slice U64) (width : limbs.val.length = 160) :
    8 * limbs.val.length ≤ Usize.max ∧ (trimmed limbs).length ≤ 1280 := by
  rw [width]
  refine ⟨by scalar_tac, ?_⟩
  have bound := trimmed_length limbs
  rw [width] at bound
  exact bound

end Navier.Stokes3ProblemIdNaturalCapture

/-- info: 'Navier.Stokes3ProblemIdNaturalCapture.natural_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdNaturalCapture.natural_success

/-- info: 'Navier.Stokes3ProblemIdNaturalCapture.natural_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdNaturalCapture.natural_refused

/-- info: 'Navier.Stokes3ProblemIdNaturalCapture.natural_zero_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdNaturalCapture.natural_zero_success

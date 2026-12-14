import Navier.Stokes3ProblemIdWriterCapture.Funs
import Navier.Stokes3OwnerCompareCapture.Compare

/-! Exact prefix copy and zero padding of the native problem identity. -/

namespace Navier.Stokes3ProblemIdWriterCapture

open Aeneas Aeneas.Std Result WP
open NavierStokes3ProblemIdWriterCapture.cartesian.stokes3.certificate.identity (Encoder ProblemId)
open NavierStokes3OriginalPhasesCapture.cartesian.stokes3.certificate.problem (TerminalProblem3)
open NavierStokes3OwnerCompareCapture (checked_problem_id_eq)
open Navier.Stokes3OriginalPhasesCapture (problemIdBytes)
open Navier.Stokes3ProblemIdCapture (encodedProblem NativeIdWritten)
open Navier.Stokes3OwnerCompareCapture (native_id_eq_exact)

set_option autoImplicit false
set_option maxHeartbeats 2500000

def encoderPrefix {N : Usize} (encoder : Encoder N) : List U8 := encoder.bytes.val.take encoder.len.val

theorem finish_returns {N : Usize} (encoder : Encoder N) (fits : encoder.len.val ≤ N.val) :
    ∃ s, Encoder.finish encoder = ok s ∧ s.val = encoderPrefix encoder ∧ s.length = encoder.len.val := by
  unfold Encoder.finish
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  have admitted : encoder.len.val ≤ encoder.bytes.to_slice.length := by
    simpa only [Slice.length, Array.val_to_slice, encoder.bytes.property] using fits
  obtain ⟨read, called, contents, length⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨encoder.len⟩ encoder.bytes.to_slice admitted)
  exact ⟨read, called, by simpa [encoderPrefix, List.slice, Array.to_slice] using contents, length⟩

private abbrev blank := Array.repeat 1024#usize 0#u8

theorem new_returns (encoder : Encoder 1024#usize) (fits : encoder.len.val ≤ (1024#usize).val) :
    ∃ id, ProblemId.new encoder = ok id ∧ id.len = encoder.len ∧
      id.bytes.val = encoderPrefix encoder ++ List.replicate ((1024#usize).val - encoder.len.val) 0#u8 := by
  obtain ⟨⟨destination, back⟩, sliced, _, dstLen, calledBack⟩ := spec_imp_exists
    (Array.index_mut_SliceIndexRangeToUsizeSlice blank ⟨encoder.len⟩ (UScalar.le_equiv _ _ |>.mpr fits))
  obtain ⟨original, finished, bytes, srcLen⟩ := finish_returns encoder fits
  obtain ⟨copied, calledCopy, same⟩ := spec_imp_exists
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 destination original (dstLen.trans srcLen.symm))
  subst copied
  refine ⟨⟨back original, encoder.len⟩, ?_, rfl, ?_⟩
  · simp! only [ProblemId.new, sliced, bind_tc_ok, finished, calledCopy]
  · change (back original).val = _
    rw [calledBack original]
    have written : original.val.length = encoder.len.val := srcLen
    have prefixLength : (encoderPrefix encoder).length = encoder.len.val := by rwa [← bytes]
    have take : (encoderPrefix encoder).take encoder.len.val = encoderPrefix encoder :=
      List.take_of_length_le prefixLength.le
    simp only [List.setSlice!, List.take_zero, List.nil_append, Nat.zero_add, Array.repeat,
      List.length_replicate, Nat.sub_zero, bytes, prefixLength, min_eq_left fits, take, List.drop_replicate]

/-- The destination range is checked before the native copy. -/
theorem new_rejects_invalid_length (encoder : Encoder 1024#usize) (outside : (1024#usize).val < encoder.len.val) :
    ProblemId.new encoder = fail .panic := by
  have guard : ¬ encoder.len.val ≤ blank.to_slice.length := by
    simpa only [Slice.length, Array.val_to_slice, blank.property] using not_le.mpr outside
  have refused : core.slice.index.SliceIndexRangeToUsizeSlice.index_mut ⟨encoder.len⟩ blank.to_slice = fail .panic := by
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
    split
    · rename_i impossible
      exact False.elim (guard impossible)
    · rfl
  simp only [ProblemId.new, core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    refused, bind_tc_fail]

/-- A successful freeze copies all and only the written prefix, preserves the
original length, and leaves the rest of the zero-initialized buffer untouched. -/
theorem frozen_copy (encoder : Encoder 1024#usize) {id : ProblemId} (actual : ProblemId.new encoder = ok id) :
    id.len = encoder.len ∧ encoder.len.val ≤ (1024#usize).val ∧
    id.bytes.val = encoderPrefix encoder ++ List.replicate ((1024#usize).val - encoder.len.val) 0#u8 := by
  have fits : encoder.len.val ≤ (1024#usize).val := by
    by_contra! outside
    rw [new_rejects_invalid_length encoder outside] at actual
    cases actual
  obtain ⟨retained, called, len, written⟩ := new_returns encoder fits
  have equal := Result.ok.inj (actual.symm.trans called)
  subst retained
  exact ⟨len, fits, written⟩

theorem frozen_prefix (encoder : Encoder 1024#usize) {id : ProblemId} (actual : ProblemId.new encoder = ok id) :
    id.bytes.val.take id.len.val = encoderPrefix encoder := by
  obtain ⟨sameLen, admitted, contents⟩ := frozen_copy encoder actual
  rw [contents, sameLen]
  apply List.take_left'
  simp only [encoderPrefix, List.length_take, encoder.bytes.property, min_eq_left admitted]

/-- The native writer obligation now reduces to the contents of that very
encoder before its frozen copy is retained by the actual problem. -/
theorem native_id_written_of_freeze (problem : TerminalProblem3) (encoder : Encoder 1024#usize)
    (actual : ProblemId.new encoder = ok problem.id)
    (written : (encoderPrefix encoder).map UScalar.val = (encodedProblem problem).bytes) :
    NativeIdWritten problem := by
  unfold NativeIdWritten problemIdBytes
  rw [frozen_prefix encoder actual]
  exact written

theorem native_compare_frozen (problem other : TerminalProblem3) (encoder : Encoder 1024#usize)
    (actual : ProblemId.new encoder = ok problem.id) (otherFit : other.id.len.val ≤ other.id.bytes.val.length) :
    checked_problem_id_eq problem.id other.id =
      ok (decide ((encoderPrefix encoder).map UScalar.val = problemIdBytes other)) := by
  obtain ⟨sameLen, admitted, _⟩ := frozen_copy encoder actual
  have fits : problem.id.len.val ≤ problem.id.bytes.val.length := by
    simpa only [sameLen, problem.id.bytes.property] using admitted
  rw [native_id_eq_exact _ _ fits otherFit]
  rw [Navier.Stokes3ProblemIdCapture.idValues, frozen_prefix encoder actual]
  rfl

end Navier.Stokes3ProblemIdWriterCapture

/-- info: 'Navier.Stokes3ProblemIdWriterCapture.frozen_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdWriterCapture.frozen_copy

/-- info: 'Navier.Stokes3ProblemIdWriterCapture.native_id_written_of_freeze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdWriterCapture.native_id_written_of_freeze

/-- info: 'Navier.Stokes3ProblemIdWriterCapture.native_compare_frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdWriterCapture.native_compare_frozen

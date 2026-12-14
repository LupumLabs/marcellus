import Navier.Stokes3ProblemIdByteCapture.Funs
import Navier.Stokes3ProblemIdWriterCapture.Freeze
import Navier.Accumulation

/-! The native byte append retains the written prefix and refuses without mutation. -/

namespace Navier.Stokes3ProblemIdByteCapture

open Aeneas Aeneas.Std Result WP
open NavierStokes3ProblemIdByteCapture.cartesian.stokes3.certificate.identity (Encoder)
open NavierStokes3ProblemIdWriterCapture.cartesian.stokes3.certificate.identity (ProblemId)
open NavierStokes3OriginalPhasesCapture.cartesian.stokes3.certificate.problem (TerminalProblem3)
open Navier.Stokes3ProblemIdCapture (encodedProblem NativeIdWritten)
open Navier.Stokes3ProblemIdWriterCapture (encoderPrefix native_id_written_of_freeze)
open Navier.SourceProofs.Accumulation (set_opt_none set_opt_some)

set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem read_slot {N : Usize} (bytes : Array U8 N) (index : Usize) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice U8) bytes.to_slice index =
      ok (bytes.val[index.val]?, bytes.to_slice.set_opt index) := rfl

private theorem restore_none {N : Usize} (bytes : Array U8 N) (index : Usize) :
    Array.from_slice bytes (bytes.to_slice.set_opt index none) = bytes := by
  apply Subtype.ext
  simp [Slice.set_opt, Array.from_slice, Array.to_slice, set_opt_none]

private theorem restore_some {N : Usize} (bytes : Array U8 N) (index : Usize) (value : U8) :
    Array.from_slice bytes (bytes.to_slice.set_opt index (some value)) = bytes.set index value := by
  apply Subtype.ext
  simp [Slice.set_opt, Array.from_slice, Array.to_slice, set_opt_some]

private theorem take_written_byte (bytes : List U8) (position : ℕ) (value : U8) (inside : position < bytes.length) :
    (bytes.set position value).take (position + 1) = bytes.take position ++ [value] := by
  have sameLength : position < (bytes.set position value).length := by simpa only [List.length_set] using inside
  rw [List.take_succ_eq_append_getElem sameLength, List.take_set_of_le (Nat.le_refl _), List.getElem_set_self]

/-- An out-of-range checked lookup refuses with `Capacity` and restores the
whole borrowed encoder, including its unchanged (possibly invalid) length. -/
theorem byte_refused {N : Usize} (encoder : Encoder N) (value : U8) (full : N.val ≤ encoder.len.val) :
    Encoder.byte encoder value = ok (.Err (), encoder) := by
  have absent : encoder.bytes.val[encoder.len.val]? = none := List.getElem?_eq_none (by
    simpa only [encoder.bytes.property] using full)
  simp! only [Encoder.byte, Array.to_slice_mut, lift, bind_tc_ok, read_slot, absent, restore_none]

/-- The checked slot makes the native length increment representable. The
emitted body writes precisely that slot and extends the same prefix. -/
theorem byte_returns {N : Usize} (encoder : Encoder N) (value : U8) (room : encoder.len.val < N.val) :
    ∃ after, Encoder.byte encoder value = ok (.Ok (), after) ∧
      after.len.val = encoder.len.val + 1 ∧ after.len.val ≤ N.val ∧
      after.bytes = encoder.bytes.set encoder.len value ∧ encoderPrefix after = encoderPrefix encoder ++ [value] := by
  have inside : encoder.len.val < encoder.bytes.val.length := by simpa only [encoder.bytes.property] using room
  have present : encoder.bytes.val[encoder.len.val]? = some (encoder.bytes.val[encoder.len.val]'inside) :=
    List.getElem?_eq_getElem inside
  have fits : encoder.len.val + (1#usize).val ≤ Usize.max := by scalar_tac
  obtain ⟨next, advanced, exactLen⟩ := spec_imp_exists (Usize.add_spec (x := encoder.len) (y := 1#usize) fits)
  have length : next.val = encoder.len.val + 1 := exactLen
  let after : Encoder N := ⟨encoder.bytes.set encoder.len value, next⟩
  have output : Encoder.byte encoder value = ok (.Ok (), after) := by
    simp! only [Encoder.byte, Array.to_slice_mut, lift, bind_tc_ok, read_slot, present, restore_some,
      advanced, after]
  refine ⟨after, output, length, ?_, rfl, ?_⟩
  · change next.val ≤ N.val
    omega
  · change (encoder.bytes.val.set encoder.len.val value).take next.val = _
    rw [length]
    exact take_written_byte encoder.bytes.val encoder.len.val value inside

theorem byte_success {N : Usize} (encoder : Encoder N) (value : U8) {after : Encoder N}
    (actual : Encoder.byte encoder value = ok (.Ok (), after)) :
    after.len.val = encoder.len.val + 1 ∧ after.len.val ≤ N.val ∧
      after.bytes = encoder.bytes.set encoder.len value ∧ encoderPrefix after = encoderPrefix encoder ++ [value] := by
  have room : encoder.len.val < N.val := by
    by_contra! full
    rw [byte_refused encoder value full] at actual
    cases actual
  obtain ⟨expected, called, len, width, bytes, written⟩ := byte_returns encoder value room
  have same : after = expected := congrArg Prod.snd (Result.ok.inj (actual.symm.trans called))
  rw [same]
  exact ⟨len, width, bytes, written⟩

/-- Connect an actual last byte and freeze to the writer of the same returned
problem ID. The complete preceding encoder prefix remains its own receipt. -/
theorem native_id_written_after_byte (problem : TerminalProblem3) (encoder : Encoder 1024#usize)
    (value : U8) {after : Encoder 1024#usize}
    (appended : Encoder.byte encoder value = ok (.Ok (), after))
    (frozen : ProblemId.new after = ok problem.id)
    (complete : (encoderPrefix encoder ++ [value]).map UScalar.val = (encodedProblem problem).bytes) :
    NativeIdWritten problem := by
  have written := (byte_success encoder value appended).2.2.2
  apply native_id_written_of_freeze problem after frozen
  rw [written]
  exact complete

end Navier.Stokes3ProblemIdByteCapture

/-- info: 'Navier.Stokes3ProblemIdByteCapture.byte_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdByteCapture.byte_refused

/-- info: 'Navier.Stokes3ProblemIdByteCapture.byte_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdByteCapture.byte_success

/-- info: 'Navier.Stokes3ProblemIdByteCapture.native_id_written_after_byte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdByteCapture.native_id_written_after_byte

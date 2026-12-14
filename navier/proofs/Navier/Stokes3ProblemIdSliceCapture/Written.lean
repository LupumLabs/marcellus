import Navier.Stokes3ProblemIdByteCapture.Source

/-! The exact buffer relation preserved by each successful native byte append. -/

namespace Navier.Stokes3ProblemIdSliceCapture

open Aeneas Aeneas.Std Result
open NavierStokes3ProblemIdByteCapture.cartesian.stokes3.certificate.identity (Encoder)
open Navier.Stokes3ProblemIdWriterCapture (encoderPrefix)
open Navier.Stokes3ProblemIdByteCapture (byte_success)

set_option autoImplicit false

/-- The leading `count` source bytes were written, leaving all bytes past
the resulting prefix unchanged. -/
structure Written {N : Usize} (initial : Encoder N) (values : Slice U8) (count : ℕ)
    (current : Encoder N) : Prop where
  length : current.len.val = initial.len.val + count
  retained : encoderPrefix current = encoderPrefix initial ++ values.val.take count
  rest : current.bytes.val.drop (initial.len.val + count) = initial.bytes.val.drop (initial.len.val + count)

theorem Written.start {N : Usize} (initial : Encoder N) (values : Slice U8) :
    Written initial values 0 initial := by
  exact ⟨rfl, by simp, rfl⟩

theorem Written.advance {N : Usize} {initial current next : Encoder N} {values : Slice U8}
    {count : ℕ} (currentWritten : Written initial values count current) (more : count < values.val.length)
    (appended : Encoder.byte current values.val[count] = ok (.Ok (), next)) :
    Written initial values (count + 1) next := by
  obtain ⟨length, _, bytes, retained⟩ := byte_success current values.val[count] appended
  refine ⟨by rw [length, currentWritten.length, Nat.add_assoc], ?_, ?_⟩
  · rw [retained, currentWritten.retained, List.take_succ_eq_append_getElem more, List.append_assoc]
  · rw [bytes, Array.set_val_eq, List.drop_set_of_lt (by rw [currentWritten.length, ← Nat.add_assoc]; omega)]
    simpa only [List.drop_drop, Nat.add_assoc] using congrArg (List.drop 1) currentWritten.rest

theorem Written.buffer {N : Usize} {initial current : Encoder N} {values : Slice U8} {count : ℕ}
    (written : Written initial values count current) :
    current.bytes.val = encoderPrefix initial ++ values.val.take count ++
      initial.bytes.val.drop (initial.len.val + count) := by
  rw [← List.take_append_drop current.len.val current.bytes.val]
  change encoderPrefix current ++ _ = _
  rw [written.retained, written.length, written.rest]

theorem Written.zero {N : Usize} {initial current : Encoder N} {values : Slice U8}
    (written : Written initial values 0 current) : current = initial := by
  have length : current.len = initial.len := by
    apply UScalar.eq_of_val_eq
    simpa only [Nat.add_zero] using written.length
  have bytes : current.bytes = initial.bytes := by
    apply Subtype.ext
    simpa only [encoderPrefix, List.take_zero, List.append_nil, Nat.add_zero, List.take_append_drop]
      using written.buffer
  cases current
  cases initial
  simp_all

end Navier.Stokes3ProblemIdSliceCapture

/-- info: 'Navier.Stokes3ProblemIdSliceCapture.Written.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdSliceCapture.Written.advance

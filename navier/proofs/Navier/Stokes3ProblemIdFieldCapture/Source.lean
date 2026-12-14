import Navier.Stokes3ProblemIdFieldCapture.Funs
import Navier.Stokes3ProblemIdFieldCapture.Endian
import Navier.Stokes3ProblemIdSliceCapture.Source

/-! The emitted fixed-width fields and the exact length-prefixed calls. -/

namespace Navier.Stokes3ProblemIdFieldCapture

open Aeneas Aeneas.Std Result WP
open NavierStokes3ProblemIdFieldCapture.cartesian.stokes3.certificate.identity (Encoder)
open NavierStokes3ProblemIdFieldCapture.cartesian.stokes3.certificate.arithmetic (Capacity)
open Navier.Stokes3ProblemIdSliceCapture (SliceResult slice_spec)
open Navier.Stokes3ProblemIdWriterCapture (encoderPrefix)
open Navier.Stokes3ProblemIdCapture (fixedBytes)

set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem slice_shared {N : Usize} (initial : Encoder N) (values : Slice U8) :
    Encoder.slice initial values =
      NavierStokes3ProblemIdSliceCapture.cartesian.stokes3.certificate.identity.Encoder.slice initial values := rfl

/-- The original field bytes determine the count, ordered prefix, exact
unchanged suffix and typed status of the actual returned encoder. -/
def FieldResult {N : Usize} (initial : Encoder N) (words : List ℕ)
    (output : core.result.Result Unit Capacity × Encoder N) : Prop :=
  let committed := min words.length (N.val - initial.len.val)
  output.2.len.val = initial.len.val + committed ∧
    (encoderPrefix output.2).map UScalar.val = (encoderPrefix initial).map UScalar.val ++ words.take committed ∧
    output.2.bytes.val.drop (initial.len.val + committed) = initial.bytes.val.drop (initial.len.val + committed) ∧
    match output.1 with
    | .Ok () => words.length ≤ N.val - initial.len.val
    | .Err () => N.val - initial.len.val < words.length

private theorem fixed_spec {N M : Usize} (initial : Encoder N) (bytes : Array U8 M) :
    Encoder.slice initial bytes.to_slice ⦃ output => FieldResult initial (bytes.val.map UScalar.val) output ⦄ := by
  rw [slice_shared]
  apply spec_mono (slice_spec initial bytes.to_slice)
  rintro ⟨result, after⟩ spec
  obtain ⟨written, status⟩ := spec
  have ordered := congrArg (List.map UScalar.val) written.retained
  simp only [List.map_append, List.map_take, Array.val_to_slice] at ordered
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [List.length_map, Array.val_to_slice] using written.length
  · simpa only [List.length_map] using ordered
  · simpa only [List.length_map, Array.val_to_slice] using written.rest
  · cases result <;> rename_i payload <;> cases payload <;>
      simpa only [List.length_map, Array.val_to_slice] using status

theorem integer_spec {N : Usize} (initial : Encoder N) (value : I32) :
    Encoder.integer initial value ⦃ output => FieldResult initial (fixedBytes 4 value.bv.toNat) output ⦄ := by
  simpa only [Encoder.integer, lift, bind_tc_ok, signed32_bytes] using
    fixed_spec initial (NavierStokes3ProblemIdFieldCapture.core.num.I32.to_be_bytes value)

theorem natural32_spec {N : Usize} (initial : Encoder N) (value : U32) :
    Encoder.natural32 initial value ⦃ output => FieldResult initial (fixedBytes 4 value.val) output ⦄ := by
  simpa only [Encoder.natural32, lift, bind_tc_ok, unsigned32_bytes] using
    fixed_spec initial (core.num.U32.to_be_bytes value)

theorem wide_spec {N : Usize} (initial : Encoder N) (value : I128) :
    Encoder.wide initial value ⦃ output => FieldResult initial (fixedBytes 16 value.bv.toNat) output ⦄ := by
  simpa only [Encoder.wide, lift, bind_tc_ok, signed128_bytes] using
    fixed_spec initial (NavierStokes3ProblemIdFieldCapture.core.num.I128.to_be_bytes value)

theorem field_success {N : Usize} (initial : Encoder N) (words : List ℕ) (after : Encoder N)
    (nonempty : 0 < words.length) (actual : FieldResult initial words (.Ok (), after)) :
    after.len.val = initial.len.val + words.length ∧ after.len.val ≤ N.val ∧
      (encoderPrefix after).map UScalar.val = (encoderPrefix initial).map UScalar.val ++ words := by
  obtain ⟨length, written, _, fits⟩ := actual
  change after.len.val = initial.len.val + min words.length (N.val - initial.len.val) at length
  change words.length ≤ N.val - initial.len.val at fits
  rw [Nat.min_eq_left fits] at length written
  rw [List.take_length] at written
  exact ⟨length, by omega, written⟩

local notation "tryLength" => NavierStokes3ProblemIdFieldCapture.U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from

private theorem try_length_exact (length : Usize) :
    tryLength length = if length.val ≤ 65535 then ok (.Ok (UScalar.cast .U16 length)) else ok (.Err .PosOverflow) := by
  have max16 : core.num.U16.MAX.val = 65535 := by decide
  have maxWord := UScalar.cast_inBounds_spec (src_ty := .U16) (tgt_ty := .Usize) core.num.U16.MAX
    (by scalar_tac)
  simp only [lift, spec_ok, max16] at maxWord
  unfold NavierStokes3ProblemIdFieldCapture.U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  simp only [lift, bind_tc_ok]
  change (if (UScalar.cast .Usize core.num.U16.MAX).val < length.val then _ else _) = _
  rw [maxWord]
  by_cases fits : length.val ≤ 65535
  · simp only [if_pos fits, if_neg (not_lt_of_ge fits)]
  · simp only [if_neg fits, if_pos (Nat.lt_of_not_ge fits)]

def lengthBytes (values : Slice U8) : Slice U8 :=
  Array.to_slice (core.num.U16.to_be_bytes (UScalar.cast .U16 (Slice.len values)))

theorem length_bytes_count (values : Slice U8) : (lengthBytes values).val.length = 2 := by
  unfold lengthBytes
  rw [Array.val_to_slice]
  exact (core.num.U16.to_be_bytes (UScalar.cast .U16 (Slice.len values))).property

theorem length_bytes_words (values : Slice U8) (fits : values.val.length ≤ 65535) :
    (lengthBytes values).val.map UScalar.val = fixedBytes 2 values.val.length := by
  have admitted : (Slice.len values).val ≤ UScalar.max .U16 := by
    simpa only [Slice.len_val, Slice.length, UScalar.max_UScalarTy_U16_eq, U16.max_eq] using fits
  have narrowed := UScalar.cast_inBounds_spec (src_ty := .Usize) (tgt_ty := .U16) (Slice.len values)
    (by scalar_tac)
  simp only [lift, spec_ok, Slice.len_val] at narrowed
  rw [lengthBytes, Array.val_to_slice, unsigned16_bytes, narrowed]

/-- The native length conversion precedes the first write. The second
slice call receives the exact encoder returned by the first. -/
theorem prefixed_calls {N : Usize} (initial : Encoder N) (values : Slice U8) :
    Encoder.prefixed initial values =
      if values.val.length ≤ 65535 then
        (do
          let (status, header) ← Encoder.slice initial (lengthBytes values)
          match status with
          | .Ok _ => Encoder.slice header values
          | .Err cause => ok (.Err cause, header))
      else ok (.Err (), initial) := by
  by_cases fits : values.val.length ≤ 65535
  · rw [if_pos fits]
    have converted : tryLength (Slice.len values) = ok (.Ok (UScalar.cast .U16 (Slice.len values))) := by
      simp only [try_length_exact, Slice.len_val, if_pos fits]
    obtain ⟨⟨status, header⟩, called, _⟩ := spec_imp_exists (slice_spec initial (lengthBytes values))
    have headerWritten : Encoder.slice initial (lengthBytes values) = ok (status, header) := by
      rw [slice_shared, called]
    simp! only [Encoder.prefixed, converted, bind_tc_ok, lift, ↓reduceIte,
      NavierStokes3ProblemIdFieldCapture.core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch]
    change (Encoder.slice initial (lengthBytes values) >>= _) = (Encoder.slice initial (lengthBytes values) >>= _)
    rw [headerWritten]
    cases status <;> rfl
  · rw [if_neg fits]
    have converted : tryLength (Slice.len values) = ok (.Err .PosOverflow) := by
      simp only [try_length_exact, Slice.len_val, if_neg fits]
    simp! only [Encoder.prefixed, converted, bind_tc_ok, NavierStokes3ProblemIdFieldCapture.core.result.Result.map_err,
      Bool.false_eq_true, ↓reduceIte,
      Encoder.prefixed.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorCapacity,
      Encoder.prefixed.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorCapacity.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame, core.convert.FromSame.from]

end Navier.Stokes3ProblemIdFieldCapture

/-- info: 'Navier.Stokes3ProblemIdFieldCapture.integer_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdFieldCapture.integer_spec

/-- info: 'Navier.Stokes3ProblemIdFieldCapture.natural32_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdFieldCapture.natural32_spec

/-- info: 'Navier.Stokes3ProblemIdFieldCapture.wide_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdFieldCapture.wide_spec

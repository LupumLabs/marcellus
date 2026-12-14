import Navier.Stokes3ProblemIdRationalCapture.Funs
import Navier.Stokes3ProblemIdNaturalCapture.Source

/-! The emitted rational reads and their ordered writes on the same encoder. -/

namespace Navier.Stokes3ProblemIdRationalCapture

open Aeneas Aeneas.Std Result WP
open NavierStokes3ProblemIdRationalCapture.cartesian.stokes3.certificate.identity (Encoder)
open NavierStokes3ProblemIdRationalCapture.cartesian.stokes3.certificate.arithmetic (Capacity CertificateRational)
open NavierStokes3ProblemIdRationalCapture.reference (Register)
open Navier.Stokes3ProblemIdByteCapture (byte_refused byte_returns)
open Navier.Stokes3ProblemIdNaturalCapture (certificate_width magnitudeSlice natural_as_prefixed)
open Navier.Stokes3ProblemIdFieldCapture (lengthBytes prefixed_calls slice_shared)
open Navier.Stokes3ProblemIdSliceCapture (slice_spec)

set_option autoImplicit false
set_option maxHeartbeats 2600000

def signByte (stored : CertificateRational) : U8 := core.convert.num.FromU8Bool.from stored.negative

def numeratorSlice (stored : CertificateRational) : Slice U64 := stored.numerator.limbs.to_slice

def denominatorSlice (stored : CertificateRational) : Slice U64 := stored.denominator.limbs.to_slice

theorem sign_byte_val (stored : CertificateRational) : (signByte stored).val = stored.negative.toNat := by
  unfold signByte core.convert.num.FromU8Bool.from
  cases stored.negative <;> rfl

theorem sign_read (stored : CertificateRational) : CertificateRational.is_negative stored = ok stored.negative := rfl

theorem numerator_read (stored : CertificateRational) :
    (do
      let register ← CertificateRational.impl.numerator stored
      let limbs ← NavierStokes3ProblemIdRationalCapture.reference.Register.impl.limbs register
      ok limbs.to_slice) = ok (numeratorSlice stored) := rfl

theorem denominator_read (stored : CertificateRational) :
    (do
      let nonzero ← CertificateRational.impl.denominator stored
      let register ← NavierStokes3ProblemIdRationalCapture.reference.NonZeroRegister.register nonzero
      let limbs ← NavierStokes3ProblemIdRationalCapture.reference.Register.impl.limbs register
      ok limbs.to_slice) = ok (denominatorSlice stored) := rfl

theorem numerator_width (stored : CertificateRational) : (numeratorSlice stored).val.length = 160 := by
  rw [numeratorSlice, Array.val_to_slice]
  exact stored.numerator.limbs.property

theorem denominator_width (stored : CertificateRational) : (denominatorSlice stored).val.length = 160 := by
  rw [denominatorSlice, Array.val_to_slice]
  exact stored.denominator.limbs.property

theorem byte_shared {N : Usize} (initial : Encoder N) (word : U8) :
    Encoder.byte initial word =
      NavierStokes3ProblemIdByteCapture.cartesian.stokes3.certificate.identity.Encoder.byte initial word := rfl

theorem natural_shared {N : Usize} (initial : Encoder N) (limbs : Slice U64) :
    Encoder.natural initial limbs =
      NavierStokes3ProblemIdNaturalCapture.cartesian.stokes3.certificate.identity.Encoder.natural initial limbs := rfl

theorem byte_returns_status {N : Usize} (initial : Encoder N) (word : U8) :
    ∃ status after, Encoder.byte initial word = ok (status, after) := by
  rw [byte_shared]
  by_cases fits : initial.len.val < N.val
  · obtain ⟨after, called, _⟩ := byte_returns initial word fits
    exact ⟨.Ok (), after, called⟩
  · exact ⟨.Err (), initial, byte_refused initial word (by omega)⟩

theorem magnitude_returns_status {N : Usize} (initial : Encoder N) (limbs : Slice U64)
    (width : limbs.val.length = 160) : ∃ status after, Encoder.natural initial limbs = ok (status, after) := by
  obtain ⟨widthFits, small⟩ := certificate_width limbs width
  let payload := magnitudeSlice limbs widthFits
  have admitted : payload.val.length ≤ 65535 := by
    change (Navier.Stokes3ProblemIdNaturalCapture.trimmed limbs).length ≤ 65535
    omega
  rw [natural_shared, natural_as_prefixed initial limbs widthFits, prefixed_calls, if_pos admitted]
  obtain ⟨⟨status, header⟩, called, _⟩ := spec_imp_exists (slice_spec initial (lengthBytes payload))
  have headerCall : NavierStokes3ProblemIdFieldCapture.cartesian.stokes3.certificate.identity.Encoder.slice
      initial (lengthBytes payload) = ok (status, header) := by rw [slice_shared, called]
  rw [headerCall]
  cases status with
  | Err cause => exact ⟨.Err cause, header, rfl⟩
  | Ok payloadStatus =>
    obtain ⟨⟨result, after⟩, wrote, _⟩ := spec_imp_exists (slice_spec header payload)
    refine ⟨result, after, ?_⟩
    change NavierStokes3ProblemIdFieldCapture.cartesian.stokes3.certificate.identity.Encoder.slice header payload = _
    rw [slice_shared, wrote]

theorem rational_calls {N : Usize} (initial : Encoder N) (stored : CertificateRational) :
    Encoder.rational initial stored = (do
      let (signStatus, signed) ← Encoder.byte initial (signByte stored)
      match signStatus with
      | .Err cause => ok (.Err cause, signed)
      | .Ok _ =>
        let (numeratorStatus, counted) ← Encoder.natural signed (numeratorSlice stored)
        match numeratorStatus with
        | .Err cause => ok (.Err cause, counted)
        | .Ok _ => Encoder.natural counted (denominatorSlice stored)) := by
  obtain ⟨status, signed, signedCall⟩ := byte_returns_status initial (signByte stored)
  have first : Encoder.byte initial (core.convert.num.FromU8Bool.from stored.negative) = ok (status, signed) := signedCall
  simp only [Encoder.rational, sign_read, lift, bind_tc_ok, signByte, first]
  cases status with
  | Err cause => rfl
  | Ok payload =>
    obtain ⟨status, counted, numeratorCall⟩ := magnitude_returns_status signed (numeratorSlice stored) (numerator_width stored)
    have second : Encoder.natural signed stored.numerator.limbs.to_slice = ok (status, counted) := numeratorCall
    simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      CertificateRational.impl.numerator, NavierStokes3ProblemIdRationalCapture.reference.Register.impl.limbs,
      lift, numeratorSlice, second]
    cases status <;> rfl

end Navier.Stokes3ProblemIdRationalCapture

/-- info: 'Navier.Stokes3ProblemIdRationalCapture.rational_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdRationalCapture.rational_calls

import Navier.Stokes3ProblemIdRationalCapture.Contact

/-! The stored sign, numerator and denominator in native return order. -/

namespace Navier.Stokes3ProblemIdRationalCapture

open Aeneas Aeneas.Std Result
open NavierStokes3ProblemIdRationalCapture.cartesian.stokes3.certificate.identity (Encoder)
open NavierStokes3ProblemIdRationalCapture.cartesian.stokes3.certificate.arithmetic (Capacity CertificateRational)
open Navier.Stokes3ProblemIdNaturalCapture
  (trimmed trimmed_words natural_success natural_refused certificate_width magnitudeSlice)
open Navier.Stokes3ProblemIdSliceCapture (Written)
open Navier.Stokes3ProblemIdFieldCapture (lengthBytes)
open Navier.Stokes3ProblemIdWriterCapture (encoderPrefix)
open Navier.Stokes3OriginalPhasesCapture (RationalCode prefixed)
open Navier.Stokes3ProblemIdCapture (fixedBytes minimalBytes)
open Navier.SourceProofs.Inventory (value)

set_option autoImplicit false
set_option maxHeartbeats 2800000

def storedCode (stored : CertificateRational) : RationalCode :=
  ⟨stored.negative.toNat, (trimmed (numeratorSlice stored)).map UScalar.val,
    (trimmed (denominatorSlice stored)).map UScalar.val⟩

theorem stored_code_magnitudes (stored : CertificateRational) :
    (storedCode stored).numerator = minimalBytes 1280 (value stored.numerator.limbs.val 160) ∧
    (storedCode stored).denominator = minimalBytes 1280 (value stored.denominator.limbs.val 160) := by
  constructor
  · change (trimmed (numeratorSlice stored)).map UScalar.val = _
    rw [trimmed_words, numerator_width]
    rfl
  · change (trimmed (denominatorSlice stored)).map UScalar.val = _
    rw [trimmed_words, denominator_width]
    rfl

inductive WritePath {N : Usize} (initial : Encoder N) (stored : CertificateRational) :
    core.result.Result Unit Capacity × Encoder N → Prop where
  | signRefused {after : Encoder N}
      (called : Encoder.byte initial (signByte stored) = ok (.Err (), after)) : WritePath initial stored (.Err (), after)
  | numeratorRefused {signed after : Encoder N}
      (signCall : Encoder.byte initial (signByte stored) = ok (.Ok (), signed))
      (called : Encoder.natural signed (numeratorSlice stored) = ok (.Err (), after)) : WritePath initial stored (.Err (), after)
  | denominator {signed counted after : Encoder N} {result : core.result.Result Unit Capacity}
      (signCall : Encoder.byte initial (signByte stored) = ok (.Ok (), signed))
      (numeratorCall : Encoder.natural signed (numeratorSlice stored) = ok (.Ok (), counted))
      (called : Encoder.natural counted (denominatorSlice stored) = ok (result, after)) : WritePath initial stored (result, after)

theorem rational_path {N : Usize} (initial : Encoder N) (stored : CertificateRational)
    {output : core.result.Result Unit Capacity × Encoder N}
    (actual : Encoder.rational initial stored = ok output) : WritePath initial stored output := by
  obtain ⟨status, signed, signCall⟩ := byte_returns_status initial (signByte stored)
  rw [rational_calls, signCall] at actual
  cases status with
  | Err cause =>
    cases cause
    have same : (.Err (), signed) = output := Result.ok.inj actual
    rw [← same]
    exact .signRefused signCall
  | Ok payload =>
    cases payload
    obtain ⟨status, counted, numeratorCall⟩ := magnitude_returns_status signed (numeratorSlice stored) (numerator_width stored)
    simp! only [bind_tc_ok] at actual
    rw [numeratorCall] at actual
    cases status with
    | Err cause =>
      cases cause
      have same : (.Err (), counted) = output := Result.ok.inj actual
      rw [← same]
      exact .numeratorRefused signCall numeratorCall
    | Ok payload =>
      cases payload
      rcases output with ⟨result, after⟩
      exact .denominator signCall numeratorCall actual

private theorem prefixed_digits (limbs : Slice U64) (width : limbs.val.length = 160) :
    fixedBytes 2 (trimmed limbs).length ++ (trimmed limbs).map UScalar.val =
      prefixed ((trimmed limbs).map UScalar.val) := by
  have small := (certificate_width limbs width).2
  have high : (trimmed limbs).length / 256 < 256 := by omega
  simp only [prefixed, List.length_map, fixedBytes, Nat.mod_eq_of_lt high, List.nil_append, List.cons_append]

theorem rational_success {N : Usize} (initial : Encoder N) (stored : CertificateRational) {after : Encoder N}
    (actual : Encoder.rational initial stored = ok (.Ok (), after)) :
    after.len.val = initial.len.val + (storedCode stored).bytes.length ∧ after.len.val ≤ N.val ∧
      (encoderPrefix after).map UScalar.val = (encoderPrefix initial).map UScalar.val ++ (storedCode stored).bytes := by
  cases rational_path initial stored actual with
  | @denominator signed counted finished status signCall numeratorCall denominatorCall =>
    rw [byte_shared] at signCall
    rw [natural_shared] at numeratorCall denominatorCall
    obtain ⟨signedLength, _, _, signedPrefix⟩ :=
      Navier.Stokes3ProblemIdByteCapture.byte_success initial (signByte stored) signCall
    have numeratorFits := (certificate_width _ (numerator_width stored)).1
    have denominatorFits := (certificate_width _ (denominator_width stored)).1
    obtain ⟨_, countedLength, _, countedPrefix⟩ := natural_success signed (numeratorSlice stored) numeratorFits numeratorCall
    obtain ⟨_, finalLength, capacity, finalPrefix⟩ := natural_success counted (denominatorSlice stored) denominatorFits denominatorCall
    have signWords := congrArg (List.map UScalar.val) signedPrefix
    simp only [List.map_append, List.map_singleton, sign_byte_val] at signWords
    refine ⟨?_, capacity, ?_⟩
    · simp only [storedCode, RationalCode.bytes, prefixed, List.length_cons, List.length_map, List.length_append]
      omega
    · rw [← trimmed_words] at countedPrefix finalPrefix
      rw [countedPrefix, signWords] at finalPrefix
      simp only [List.append_assoc, prefixed_digits _ (numerator_width stored),
        prefixed_digits _ (denominator_width stored)] at finalPrefix
      simpa only [storedCode, RationalCode.bytes, List.singleton_append] using finalPrefix

/-- A 160-limb magnitude cannot overflow its count word. Its two
remaining refusal paths retain the completed count or payload prefix. -/
def MagnitudeCapacity {N : Usize} (initial : Encoder N) (limbs : Slice U64)
    (width : limbs.val.length = 160) (after : Encoder N) : Prop :=
  let payload := magnitudeSlice limbs (certificate_width limbs width).1
  (N.val - initial.len.val < 2 ∧
    Written initial (lengthBytes payload) (N.val - initial.len.val) after) ∨
  (∃ header, NavierStokes3ProblemIdNaturalCapture.cartesian.stokes3.certificate.identity.Encoder.slice
      initial (lengthBytes payload) = ok (.Ok (), header) ∧ Written initial (lengthBytes payload) 2 header ∧
      N.val - header.len.val < payload.val.length ∧ Written header payload (N.val - header.len.val) after)

private theorem magnitude_capacity {N : Usize} (initial : Encoder N) (limbs : Slice U64)
    (width : limbs.val.length = 160) {after : Encoder N}
    (actual : Encoder.natural initial limbs = ok (.Err (), after)) : MagnitudeCapacity initial limbs width after := by
  rw [natural_shared] at actual
  obtain ⟨widthFits, bound⟩ := certificate_width limbs width
  rcases natural_refused initial limbs widthFits actual with badLength | headBlocked | payloadBlocked
  · have excess : 65535 < (trimmed limbs).length := badLength.1
    omega
  · exact Or.inl headBlocked.2
  · exact Or.inr payloadBlocked.2

theorem rational_refused {N : Usize} (initial : Encoder N) (stored : CertificateRational) {after : Encoder N}
    (actual : Encoder.rational initial stored = ok (.Err (), after)) :
    (N.val ≤ initial.len.val ∧ after = initial) ∨
    (∃ signed, Encoder.byte initial (signByte stored) = ok (.Ok (), signed) ∧
      MagnitudeCapacity signed (numeratorSlice stored) (numerator_width stored) after) ∨
    (∃ signed counted, Encoder.byte initial (signByte stored) = ok (.Ok (), signed) ∧
      Encoder.natural signed (numeratorSlice stored) = ok (.Ok (), counted) ∧
      MagnitudeCapacity counted (denominatorSlice stored) (denominator_width stored) after) := by
  cases rational_path initial stored actual with
  | signRefused blocked =>
    rw [byte_shared] at blocked
    have full : N.val ≤ initial.len.val := by
      by_contra! room
      obtain ⟨signed, called, _⟩ := Navier.Stokes3ProblemIdByteCapture.byte_returns initial (signByte stored) room
      rw [called] at blocked
      cases blocked
    have unchanged := Navier.Stokes3ProblemIdByteCapture.byte_refused initial (signByte stored) full
    exact Or.inl ⟨full, congrArg Prod.snd (Result.ok.inj (blocked.symm.trans unchanged))⟩
  | @numeratorRefused signed finished signCall blocked =>
    exact Or.inr (Or.inl ⟨signed, signCall, magnitude_capacity signed _ (numerator_width stored) blocked⟩)
  | @denominator signed counted finished status signCall numeratorCall blocked =>
    exact Or.inr (Or.inr ⟨signed, counted, signCall, numeratorCall,
      magnitude_capacity counted _ (denominator_width stored) blocked⟩)

theorem rational_no_slot {N : Usize} (initial : Encoder N) (stored : CertificateRational)
    (full : N.val ≤ initial.len.val) : Encoder.rational initial stored = ok (.Err (), initial) := by
  rw [rational_calls, byte_shared, Navier.Stokes3ProblemIdByteCapture.byte_refused initial (signByte stored) full]
  rfl

end Navier.Stokes3ProblemIdRationalCapture

/-- info: 'Navier.Stokes3ProblemIdRationalCapture.rational_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdRationalCapture.rational_success

/-- info: 'Navier.Stokes3ProblemIdRationalCapture.rational_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdRationalCapture.rational_refused

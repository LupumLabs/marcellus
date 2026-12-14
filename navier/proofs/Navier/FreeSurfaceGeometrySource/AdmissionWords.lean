import Navier.FreeSurfaceGeometrySource.Decoder

/-! The actual original-word checks retain the decoder's finite-word meaning.
No host-side floating-point preprocessing supplies an admission premise. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.AdmissionWords

open free_surface.geometry Arithmetic Flow

theorem bounded_word_decode {word bound : U64} {field : Field} {profile : Profile}
    {returned : Interval}
    (called : bounded_word word field bound profile = ok (.Ok returned)) :
    fixed.decode word = ok (.Ok returned) := by
  have high : (1#u64 <<< 63#i32 : Result U64) = ok 9223372036854775808#u64 := rfl
  have mask : (~~~9223372036854775808#u64 : U64) = 9223372036854775807#u64 := rfl
  simp only [bounded_word, high, bind_tc_ok, lift, mask] at called
  obtain ⟨shifted, shiftedCall, tail⟩ := bind_success called
  split at tail
  · cases tail
  · split at tail
    · cases tail
    · obtain ⟨decoded, decodedCall, tail⟩ := result_continued tail (by
        intro failure
        refine ⟨GeometryRefusal.Capacity, ?_⟩
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          GeometryRefusal.Insts.CoreConvertFromCapacity.from])
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        Result.ok.injEq, core.result.Result.Ok.injEq] at tail
      cases tail
      exact decodedCall

theorem bounded_word_decoded {word bound : U64} {field : Field} {profile : Profile}
    {returned : Interval}
    (called : bounded_word word field bound profile = ok (.Ok returned)) :
    Words.exponent word < 2047 ∧ Contains returned (DecodeWords.wordValue word) := by
  have decodedCall := bounded_word_decode called
  exact ⟨Decoder.decode_finite decodedCall, Decoder.decode_encloses decodedCall⟩

theorem positive_word_bits {word : U64} {field : Field}
    (called : positive_word word field = ok (.Ok ())) :
    word.val / 2^63 = 0 ∧ word ≠ 0#u64 := by
  obtain ⟨sign, signCall, signValue, _⟩ := spec_imp_exists
    (U64.ShiftRight_IScalar_spec word 63#i32 (by decide) (by decide))
  have signDiv : sign.val = word.val / 2^63 := by
    simpa [Nat.shiftRight_eq_div_pow] using signValue
  have high : (1#u64 <<< 63#i32 : Result U64) = ok 9223372036854775808#u64 := rfl
  have mask : (~~~9223372036854775808#u64 : U64) = 9223372036854775807#u64 := rfl
  simp only [positive_word, high, bind_tc_ok, lift, mask] at called
  obtain ⟨exponent, exponentCall, tail⟩ := bind_success called
  split at tail
  · cases tail
  · simp only [signCall, bind_tc_ok] at tail
    by_cases signZero : sign = 0#u64
    · have actualZero : word.val / 2^63 = 0 := by scalar_tac
      by_cases wordZero : word = 0#u64
      · simp [signZero, wordZero] at tail
      · exact ⟨actualZero, wordZero⟩
    · simp [signZero] at tail

theorem positive_word_value {word : U64} {field : Field}
    (called : positive_word word field = ok (.Ok ())) :
    0 < DecodeWords.wordValue word := by
  obtain ⟨signZero, nonzero⟩ := positive_word_bits called
  have positive : 0 < word.val := by scalar_tac
  have magnitudePositive : 0 < Words.magnitude word := by
    unfold Words.magnitude
    split_ifs with subnormal
    · unfold Words.exponent at subnormal
      unfold Words.fraction
      norm_num at signZero subnormal ⊢
      omega
    · positivity
  unfold DecodeWords.wordValue
  rw [if_pos signZero]
  positivity

#print axioms bounded_word_decode
#print axioms bounded_word_decoded
#print axioms positive_word_bits
#print axioms positive_word_value

end Navier.FreeSurfaceGeometrySource.AdmissionWords

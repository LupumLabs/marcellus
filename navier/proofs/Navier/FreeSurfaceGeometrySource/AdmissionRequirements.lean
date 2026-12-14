import Navier.FreeSurfaceGeometrySource.AdmissionWords
import Navier.FreeSurfaceGeometrySource.DecoderSigns

/-! Accepted tolerances are positive represented lower bounds on the exact
requested words. Conversion therefore cannot weaken either requested bound. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.AdmissionRequirements

open free_surface.geometry Arithmetic Flow

structure Sound (requirements : Requirements) : Prop where
  parameter_finite : Words.exponent requirements.parameter_word < 2047
  normal_finite : Words.exponent requirements.normal_word < 2047
  parameter_positive : 0 < requirements.parameter.val
  normal_positive : 0 < requirements.normal.val
  parameter_requested : (requirements.parameter.val : ℝ)/scale ≤
    DecodeWords.wordValue requirements.parameter_word
  normal_requested : (requirements.normal.val : ℝ)/scale ≤
    DecodeWords.wordValue requirements.normal_word

theorem requirements_admitted {parameterWord normalWord : U64} {returned : Requirements}
    (called : Requirements.from_bits parameterWord normalWord = ok (.Ok returned)) :
    returned.parameter_word = parameterWord ∧ returned.normal_word = normalWord ∧ Sound returned := by
  simp only [Requirements.from_bits] at called
  obtain ⟨positiveParameter, positiveParameterCall, tail⟩ := result_continued called (by
    intro failure
    refine ⟨failure, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  cases positiveParameter
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at tail
  obtain ⟨parameter, parameterCall, tail⟩ := result_continued tail (by
    intro failure
    refine ⟨failure, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨positiveNormal, positiveNormalCall, tail⟩ := result_continued tail (by
    intro failure
    refine ⟨failure, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  cases positiveNormal
  simp only [bind_tc_ok] at tail
  obtain ⟨normal, normalCall, tail⟩ := result_continued tail (by
    intro failure
    refine ⟨failure, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  by_cases zeroParameter : parameter.lower = 0#i128
  · simp only [if_pos zeroParameter] at tail
    cases tail
  · simp only [if_neg zeroParameter] at tail
    by_cases zeroNormal : normal.lower = 0#i128
    · simp only [if_pos zeroNormal] at tail
      cases tail
    · simp only [if_neg zeroNormal, Result.ok.injEq, core.result.Result.Ok.injEq] at tail
      cases tail
      have parameterData := AdmissionWords.bounded_word_decoded parameterCall
      have normalData := AdmissionWords.bounded_word_decoded normalCall
      have parameterSign := AdmissionWords.positive_word_bits positiveParameterCall
      have normalSign := AdmissionWords.positive_word_bits positiveNormalCall
      have parameterNonnegative := DecoderSigns.decode_nonnegative parameterSign.1
        (AdmissionWords.bounded_word_decode parameterCall)
      have normalNonnegative := DecoderSigns.decode_nonnegative normalSign.1
        (AdmissionWords.bounded_word_decode normalCall)
      refine ⟨rfl, rfl, ?_⟩
      constructor
      · exact parameterData.1
      · exact normalData.1
      · dsimp only
        scalar_tac
      · dsimp only
        scalar_tac
      · exact (div_le_iff₀ scale_pos).mpr parameterData.2.1
      · exact (div_le_iff₀ scale_pos).mpr normalData.2.1

#print axioms requirements_admitted

end Navier.FreeSurfaceGeometrySource.AdmissionRequirements

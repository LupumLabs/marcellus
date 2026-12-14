import Navier.FreeSurfaceGeometrySource.AdmissionWords
import Navier.FreeSurfaceGeometrySource.DecoderSigns
import Navier.FreeSurfaceGeometrySource.Meaning

/-! The actual ray admission retains all original words and establishes each
coordinate enclosure. Direction is never normalised in this contract. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.AdmissionRay

open free_surface.geometry Arithmetic Flow

theorem axis_decoded {words : RayWords} {axis : Fin 3} {nativeAxis : Usize}
    {originBound : U64} {returned : Interval × Interval}
    (originRead : Array.index_usize words.origin nativeAxis = ok (Arrays.at3 words.origin axis))
    (directionRead : Array.index_usize words.direction nativeAxis = ok (Arrays.at3 words.direction axis))
    (called : admit_axis words nativeAxis originBound = ok (.Ok returned)) :
    Words.exponent (Arrays.at3 words.origin axis) < 2047 ∧
      Words.exponent (Arrays.at3 words.direction axis) < 2047 ∧
      Contains returned.1 (Meaning.origin words axis) ∧
      Contains returned.2 (Meaning.direction words axis) := by
  simp only [admit_axis, originRead, bind_tc_ok] at called
  obtain ⟨origin, originCall, tail⟩ := result_continued called (by
    intro failure
    refine ⟨failure, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, directionRead] at tail
  obtain ⟨direction, directionCall, tail⟩ := result_continued tail (by
    intro failure
    refine ⟨failure, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok, Result.ok.injEq, core.result.Result.Ok.injEq] at tail
  cases tail
  have originData := AdmissionWords.bounded_word_decoded originCall
  have directionData := AdmissionWords.bounded_word_decoded directionCall
  exact ⟨originData.1, directionData.1, originData.2, directionData.2⟩

private theorem degenerate_value {interval : Interval} {value : ℝ}
    (inside : Contains interval value) (exactGrid : interval.lower = interval.upper) :
    value = (interval.lower.val : ℝ)/scale := by
  have same : interval.upper.val = interval.lower.val := by rw [exactGrid]
  unfold Contains at inside
  rw [same] at inside
  apply (eq_div_iff (ne_of_gt scale_pos)).mpr
  exact le_antisymm inside.2 inside.1

private theorem sign_value {word sign : U64}
    (called : (word >>> 63#i32) = ok sign) : sign.val = word.val / 2^63 := by
  have specification := U64.ShiftRight_IScalar_spec word 63#i32 (by decide) (by decide)
  rw [called] at specification
  simpa [WP.spec_ok, Nat.shiftRight_eq_div_pow] using specification.1

private theorem shifted_zero_value {word shifted : U64}
    (called : (word <<< 1#i32) = ok shifted) (zero : shifted = 0#u64) :
    DecodeWords.wordValue word = 0 := by
  have specification := U64.ShiftLeft_IScalar_spec word 1#i32 (by decide) (by decide)
  rw [called] at specification
  have shiftedValue := specification.1
  have zeroProduct : (word.val*2) % (2^64) = 0 := by
    simpa [WP.spec_ok, zero, Nat.shiftLeft_eq, U64.size, U64.numBits] using shiftedValue.symm
  have remainder : word.val % 2^63 = 0 := by
    rw [show (2 : ℕ)^64 = 2^63*2 from by norm_num, Nat.mul_mod_mul_right] at zeroProduct
    omega
  have unsignedValue := DecodeWords.unsigned_value word
  have unsignedZero : DecodeWords.unsigned word = 0#u64 := by scalar_tac
  have exponentZero : Words.exponent word = 0 := by
    rw [← DecodeWords.unsigned_exponent word, unsignedZero]
    rfl
  have fractionZero : Words.fraction word = 0 := by
    rw [← DecodeWords.unsigned_fraction word, unsignedZero]
    rfl
  simp [DecodeWords.wordValue, Words.magnitude, exponentZero, fractionZero]

theorem query_decoded {graph : Graph} {words : RayWords} {requirements : Requirements}
    {work after : Meter} {cancelled : Bool} {returned : Query}
    (called : admit_query graph words requirements work cancelled = ok (.Ok returned, after)) :
    returned.graph = graph ∧ returned.words = words ∧ returned.requirements = requirements ∧
      Meaning.RayDecoded returned.ray words ∧
      graph.height.val < (Arrays.at3 returned.ray.origin 2).lower.val ∧
      0 ≤ returned.ray.cutoff.val := by
  simp only [admit_query] at called
  obtain ⟨observed, observedWork, observedCall, tail⟩ := action_continued called (by
    intro failure prior
    refine ⟨failure, prior, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at tail
  obtain ⟨first, firstCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨failure, observedWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨second, secondCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨failure, observedWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨third, thirdCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨failure, observedWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  rcases first with ⟨origin0, direction0⟩
  rcases second with ⟨origin1, direction1⟩
  rcases third with ⟨origin2, direction2⟩
  simp only [bind_tc_ok, Arrays.read3_2, Arrays.at3, Array.make] at tail
  change (if origin2.lower <= graph.height then _ else _) =
    (ok (core.result.Result.Ok returned, after) : Result (core.result.Result Query GeometryRefusal × Meter)) at tail
  by_cases notAbove : origin2.lower <= graph.height
  · simp only [if_pos notAbove] at tail
    cases tail
  · simp only [if_neg notAbove] at tail
    have above : graph.height.val < origin2.lower.val := by scalar_tac
    obtain ⟨cutoff, cutoffCall, tail⟩ := state_continued tail (by
      intro failure
      refine ⟨failure, observedWork, ?_⟩
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
    simp only [bind_tc_ok] at tail
    obtain ⟨sign, signCall, tail⟩ := bind_success tail
    have firstData := axis_decoded (Arrays.read3_0 words.origin)
      (Arrays.read3_0 words.direction) firstCall
    have secondData := axis_decoded (Arrays.read3_1 words.origin)
      (Arrays.read3_1 words.direction) secondCall
    have thirdData := axis_decoded (Arrays.read3_2 words.origin)
      (Arrays.read3_2 words.direction) thirdCall
    have cutoffData := AdmissionWords.bounded_word_decoded cutoffCall
    by_cases negative : sign != 0#u64
    · simp only [if_pos negative] at tail
      obtain ⟨shifted, shiftedCall, tail⟩ := bind_success tail
      by_cases nonzero : shifted != 0#u64
      · simp only [if_pos nonzero] at tail
        cases tail
      · simp only [if_neg nonzero] at tail
        by_cases unequal : cutoff.lower != cutoff.upper
        · simp only [if_pos unequal] at tail
          cases tail
        · simp only [if_neg unequal, Result.ok.injEq, Prod.mk.injEq,
            core.result.Result.Ok.injEq] at tail
          obtain ⟨same, _⟩ := tail
          cases same
          have exactGrid : cutoff.lower = cutoff.upper := by scalar_tac
          refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
          · constructor
            · intro axis
              fin_cases axis
              · simpa [Arrays.at3, Array.make] using firstData.1
              · simpa [Arrays.at3, Array.make] using secondData.1
              · simpa [Arrays.at3, Array.make] using thirdData.1
            · intro axis
              fin_cases axis
              · simpa [Arrays.at3, Array.make] using firstData.2.1
              · simpa [Arrays.at3, Array.make] using secondData.2.1
              · simpa [Arrays.at3, Array.make] using thirdData.2.1
            · intro axis
              fin_cases axis
              · simpa [Arrays.at3, Array.make] using firstData.2.2.1
              · simpa [Arrays.at3, Array.make] using secondData.2.2.1
              · simpa [Arrays.at3, Array.make] using thirdData.2.2.1
            · intro axis
              fin_cases axis
              · simpa [Arrays.at3, Array.make] using firstData.2.2.2
              · simpa [Arrays.at3, Array.make] using secondData.2.2.2
              · simpa [Arrays.at3, Array.make] using thirdData.2.2.2
            · exact cutoffData.1
            · exact degenerate_value cutoffData.2 exactGrid
          · simpa [Arrays.at3, Array.make] using above
          · have zeroValue := shifted_zero_value shiftedCall (by scalar_tac)
            have upperNonnegative : (0 : ℝ) ≤ cutoff.upper.val := by
              simpa only [zeroValue, zero_mul] using cutoffData.2.2
            rw [← exactGrid] at upperNonnegative
            exact_mod_cast upperNonnegative
    · simp only [if_neg negative] at tail
      by_cases unequal : cutoff.lower != cutoff.upper
      · simp only [if_pos unequal] at tail
        cases tail
      · simp only [if_neg unequal, Result.ok.injEq, Prod.mk.injEq,
          core.result.Result.Ok.injEq] at tail
        obtain ⟨same, _⟩ := tail
        cases same
        have exactGrid : cutoff.lower = cutoff.upper := by scalar_tac
        refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
        · constructor
          · intro axis
            fin_cases axis
            · simpa [Arrays.at3, Array.make] using firstData.1
            · simpa [Arrays.at3, Array.make] using secondData.1
            · simpa [Arrays.at3, Array.make] using thirdData.1
          · intro axis
            fin_cases axis
            · simpa [Arrays.at3, Array.make] using firstData.2.1
            · simpa [Arrays.at3, Array.make] using secondData.2.1
            · simpa [Arrays.at3, Array.make] using thirdData.2.1
          · intro axis
            fin_cases axis
            · simpa [Arrays.at3, Array.make] using firstData.2.2.1
            · simpa [Arrays.at3, Array.make] using secondData.2.2.1
            · simpa [Arrays.at3, Array.make] using thirdData.2.2.1
          · intro axis
            fin_cases axis
            · simpa [Arrays.at3, Array.make] using firstData.2.2.2
            · simpa [Arrays.at3, Array.make] using secondData.2.2.2
            · simpa [Arrays.at3, Array.make] using thirdData.2.2.2
          · exact cutoffData.1
          · exact degenerate_value cutoffData.2 exactGrid
        · simpa [Arrays.at3, Array.make] using above
        · have actualSign := sign_value signCall
          have signZero : words.cutoff.val / 2^63 = 0 := by scalar_tac
          exact DecoderSigns.decode_nonnegative signZero (AdmissionWords.bounded_word_decode cutoffCall)

#print axioms axis_decoded
#print axioms query_decoded

end Navier.FreeSurfaceGeometrySource.AdmissionRay

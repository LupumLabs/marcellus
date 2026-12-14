import Navier.FreeSurfaceGeometrySource.AdmissionMode
import Navier.FreeSurfaceGeometrySource.Meaning
import Navier.FreeSurfaceGeometrySource.Sums

/-! The actual graph constructor discharges finite native coefficient/k0
enclosures and the amplitude, height and slope budgets of the original graph. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.AdmissionGraph

open free_surface.geometry Arithmetic Flow Products

private theorem quarter :
    (281474976710656#i128 / 4#i128 : Result I128) = ok 70368744177664#i128 := by
  obtain ⟨value, valueCall, valueMeaning⟩ := spec_imp_exists
    (I128.div_spec (x := 281474976710656#i128) (y := 4#i128)
      (by scalar_tac) (by scalar_tac))
  change value.val = Int.tdiv 281474976710656 4 at valueMeaning
  norm_num [Int.tdiv] at valueMeaning
  have same : value = 70368744177664#i128 := by scalar_tac
  simpa only [same] using valueCall

private theorem triple :
    (3#i128 * 281474976710656#i128 : Result I128) = ok 844424930131968#i128 := by
  obtain ⟨value, valueCall, valueMeaning⟩ := Machine.i32_scaled 3#i32
  have cast : core.convert.num.FromI128I32.from 3#i32 = 3#i128 := rfl
  have same : value = 844424930131968#i128 := by scalar_tac
  simpa only [cast, same] using valueCall

private theorem twentieth :
    (844424930131968#i128 / 20#i128 : Result I128) = ok 42221246506598#i128 := by
  obtain ⟨value, valueCall, valueMeaning⟩ := spec_imp_exists
    (I128.div_spec (x := 844424930131968#i128) (y := 20#i128)
      (by scalar_tac) (by scalar_tac))
  change value.val = Int.tdiv 844424930131968 20 at valueMeaning
  norm_num [Int.tdiv] at valueMeaning
  have same : value = 42221246506598#i128 := by scalar_tac
  simpa only [same] using valueCall

structure Sound (graph : Graph) : Prop where
  decoded : Meaning.GraphDecoded graph
  k0_positive : 0 < Meaning.wavenumber graph
  amplitude_nonnegative : ∀ mode, 0 ≤ (Arrays.at3 graph.amplitudes mode).val
  amplitude_bounds : ∀ mode, Meaning.amplitude graph mode ≤
    ((Arrays.at3 graph.amplitudes mode).val : ℝ)/scale
  height_sum : graph.height.val = (Arrays.at3 graph.amplitudes 0).val+
    (Arrays.at3 graph.amplitudes 1).val+(Arrays.at3 graph.amplitudes 2).val
  height_nonnegative : 0 ≤ graph.height.val
  height_profile : graph.height.val ≤ 70368744177664
  slope_profile : graph.slope.val ≤ 42221246506598
  slope_budget : Meaning.wavenumber graph *
    (((Arrays.at3 graph.amplitudes 0).val : ℝ)+
      2*(Arrays.at3 graph.amplitudes 1).val+3*(Arrays.at3 graph.amplitudes 2).val) ≤ graph.slope.val

theorem graph_admitted {words : GraphWords} {work after : Meter} {cancelled : Bool}
    {returned : Graph}
    (called : admit_graph words work cancelled = ok (.Ok returned, after)) :
    returned.words = words ∧ returned.source = none ∧ Sound returned := by
  simp only [admit_graph] at called
  obtain ⟨observed, observedWork, observedCall, tail⟩ := action_continued called (by
    intro failure prior
    refine ⟨failure, prior, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at tail
  obtain ⟨positive, positiveCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨failure, observedWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  cases positive
  simp only [bind_tc_ok] at tail
  obtain ⟨k0, k0Call, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨failure, observedWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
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
  simp only [bind_tc_ok] at tail
  obtain ⟨height, heightCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, observedWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨slope, slopeCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, observedWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok, scale_call, quarter] at tail
  by_cases heightBad : height > 70368744177664#i128
  · simp only [if_pos heightBad] at tail
    cases tail
  · simp only [if_neg heightBad, triple, bind_tc_ok, twentieth] at tail
    by_cases slopeBad : slope > 42221246506598#i128
    · simp only [if_pos slopeBad] at tail
      cases tail
    · simp only [if_neg slopeBad, Result.ok.injEq, Prod.mk.injEq,
        core.result.Result.Ok.injEq] at tail
      obtain ⟨same, _⟩ := tail
      cases same
      have k0Data := AdmissionWords.bounded_word_decoded k0Call
      have firstData := AdmissionMode.mode_admitted (Arrays.read3_0 words.height)
        (Arrays.read3_0 free_surface.response.WAVES) k0Data.2 firstCall
      have secondData := AdmissionMode.mode_admitted (Arrays.read3_1 words.height)
        (Arrays.read3_1 free_surface.response.WAVES) k0Data.2 secondCall
      have thirdData := AdmissionMode.mode_admitted (Arrays.read3_2 words.height)
        (Arrays.read3_2 free_surface.response.WAVES) k0Data.2 thirdCall
      have heightValue := Sums.add3_value heightCall
      have slopeValue := Sums.add3_value slopeCall
      refine ⟨rfl, rfl, ?_⟩
      constructor
      · constructor
        · intro mode phase
          fin_cases mode
          · exact firstData.finite phase
          · exact secondData.finite phase
          · exact thirdData.finite phase
        · intro mode phase
          fin_cases mode
          · simpa [Arrays.at3, Array.make, Meaning.coefficient,
              AdmissionMode.coefficient] using firstData.coefficients phase
          · simpa [Arrays.at3, Array.make, Meaning.coefficient,
              AdmissionMode.coefficient] using secondData.coefficients phase
          · simpa [Arrays.at3, Array.make, Meaning.coefficient,
              AdmissionMode.coefficient] using thirdData.coefficients phase
        · exact k0Data.1
        · exact k0Data.2
      · exact AdmissionWords.positive_word_value positiveCall
      · intro mode
        fin_cases mode
        · exact firstData.nonnegative
        · exact secondData.nonnegative
        · exact thirdData.nonnegative
      · intro mode
        fin_cases mode
        · simpa [Arrays.at3, Array.make, Meaning.amplitude, Meaning.coefficient,
            AdmissionMode.coefficient] using firstData.amplitude
        · simpa [Arrays.at3, Array.make, Meaning.amplitude, Meaning.coefficient,
            AdmissionMode.coefficient] using secondData.amplitude
        · simpa [Arrays.at3, Array.make, Meaning.amplitude, Meaning.coefficient,
            AdmissionMode.coefficient] using thirdData.amplitude
      · simpa [Arrays.at3, Array.make] using heightValue
      · have firstNonnegative := firstData.nonnegative
        have secondNonnegative := secondData.nonnegative
        have thirdNonnegative := thirdData.nonnegative
        dsimp only
        omega
      · dsimp only
        scalar_tac
      · dsimp only
        scalar_tac
      · have firstSlope := firstData.slope
        have secondSlope := secondData.slope
        have thirdSlope := thirdData.slope
        simp only [Arrays.at3, free_surface.response.WAVES, Array.make,
          Navier.FreeSurface.PhaseSource.arrayWord] at firstSlope secondSlope thirdSlope ⊢
        norm_num at firstSlope secondSlope thirdSlope
        have sumReal : (slope.val : ℝ) = (first.slope.val : ℝ)+second.slope.val+third.slope.val := by
          exact_mod_cast slopeValue
        change Meaning.wavenumber _ * ((first.amplitude.val : ℝ)+
          2*second.amplitude.val+3*third.amplitude.val) ≤ slope.val
        simpa only [Meaning.wavenumber] using
          (show DecodeWords.wordValue words.k0 * ((first.amplitude.val : ℝ)+
            2*second.amplitude.val+3*third.amplitude.val) ≤ slope.val from by
              nlinarith only [firstSlope, secondSlope, thirdSlope, sumReal])

#print axioms graph_admitted

end Navier.FreeSurfaceGeometrySource.AdmissionGraph

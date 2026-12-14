import Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction.Phase

/-! Successful signed subtraction, modal assembly, and band sum of the endpoint evaluator. -/

open Aeneas Aeneas.Std Result WP NavierVerticalEnstrophyPredictionSource

namespace Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts (bind_success)
open free_surface.response.residual.arithmetic
open free_surface.response.vertical_enstrophy
open transfer (VerticalEnstrophyTransferWords)
open Source.SharedArithmetic
open scoped BigOperators Navier.FreeSurfaceResponseVerticalEnstrophy.Source.SharedArithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

noncomputable section

abbrev Components := kernel.endpoint.Components

def sourceOrder (words : VerticalEnstrophyTransferWords) : Usize := entry words.source_order (1 : Fin 2)
def targetOrder (words : VerticalEnstrophyTransferWords) : Usize := entry words.target_order (1 : Fin 2)

private theorem addition (a b output : Source.PhaseForm)
    (actual : Integer.add a b = ok (.Ok output)) :
    intDenote output = intDenote a + intDenote b := by
  have same : Integer.add a b =
      NavierVerticalEnstrophySource.free_surface.response.residual.arithmetic.Integer.add a b := by
    with_unfolding_all rfl
  rw [same] at actual
  exact signed_add_successful _ _ _ actual

private theorem subtraction (a b output : Source.PhaseForm)
    (actual : Integer.subtract a b = ok (.Ok output)) :
    intDenote output = intDenote a - intDenote b := by
  have same : Integer.subtract a b =
      NavierVerticalEnstrophySource.free_surface.response.residual.arithmetic.Integer.subtract a b := by
    with_unfolding_all rfl
  rw [same] at actual
  exact signed_subtract_successful _ _ _ actual

private theorem scale_wave (input output : Source.PhaseForm) (wave : U64)
    (actual : Integer.scale_word input wave = ok (.Ok output)) :
    intDenote output = intDenote input * (wave.val : ℤ) := by
  have same : Integer.scale_word input wave =
      NavierVerticalEnstrophySource.free_surface.response.residual.arithmetic.Integer.scale_word input wave := by
    with_unfolding_all rfl
  rw [same] at actual
  exact scale_word_successful _ _ _ actual

private theorem scale_physical (input output : Source.PhaseForm) (physical : reference.Register 5#usize)
    (actual : Integer.scale 140#usize input physical = ok (.Ok output)) :
    intDenote output = intDenote input * (natDenote physical : ℤ) := by
  have same : Integer.scale 140#usize input physical =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.scale
        140#usize input physical := by
    with_unfolding_all rfl
  rw [same] at actual
  exact Navier.FreeSurfaceResponseResidualSource.SignedArithmetic.scale_successful _ _ _ _ actual

private theorem wave_factor_value (mode : Fin 3) (factor : U64)
    (actual : kernel.wave_factor (entry free_surface.response.WAVES mode) = ok (.Ok factor)) :
    (factor.val : ℤ) = (catalogueWaveSquare mode) ^ 2 := by
  have same : kernel.wave_factor (entry free_surface.response.WAVES mode) =
      NavierVerticalEnstrophySource.free_surface.response.vertical_enstrophy.kernel.wave_factor
        (entry free_surface.response.WAVES mode) := by
    with_unfolding_all rfl
  rw [same] at actual
  rw [Source.wave_factor_successful _ _ actual, catalogueWaveSquare]
  congr 2
  all_goals fin_cases mode <;> with_unfolding_all rfl

private theorem modal_difference (words : VerticalEnstrophyTransferWords) (mode : Fin 3)
    (exponent : I32) (gram : Source.GramRegisters) (physical : kernel.PhysicalScale)
    (sourceBound : (sourceOrder words).val ≤ 8) (targetBound : (targetOrder words).val ≤ 8)
    (sourceGram : Source.GramMeaning (sourceOrder words) gram)
    (targetGram : Source.GramMeaning (targetOrder words) gram)
    (value : Source.PhaseForm)
    (actual : kernel.endpoint.modal_change words
      (Navier.FreeSurfaceResponseSource.Capture.finiteWord mode (by decide)) exponent gram physical = ok (.Ok value)) :
    ∃ difference : ℤ,
      intDenote value = difference * (catalogueWaveSquare mode)^2 * (natDenote physical.mantissa : ℤ) ∧
      (difference : ℝ) * (2 : ℝ) ^ (2 * exponent.val) =
        modalGram words.target_transverse (targetOrder words) mode -
          modalGram words.source_transverse (sourceOrder words) mode := by
  have inside : (Navier.FreeSurfaceResponseSource.Capture.finiteWord mode (by decide)).val < 3 := mode.isLt
  let before := entry words.source_transverse mode
  let after := entry words.target_transverse mode
  unfold kernel.endpoint.modal_change at actual
  simp only [entry_call words.source_transverse _ inside, entry_call words.target_transverse _ inside,
    entry_call words.source_order 1#usize (by decide), entry_call words.target_order 1#usize (by decide), bind_tc_ok] at actual
  erw [entry_call before 0#usize (by decide), bind_tc_ok] at actual
  unwrap_checked (kernel.endpoint.phase_form (entry before (0 : Fin 2)) (sourceOrder words) exponent gram)
    as beforeCosine, beforeCosineCall at actual
  erw [entry_call before 1#usize (by decide), bind_tc_ok] at actual
  unwrap_checked (kernel.endpoint.phase_form (entry before (1 : Fin 2)) (sourceOrder words) exponent gram)
    as beforeSine, beforeSineCall at actual
  erw [entry_call after 0#usize (by decide), bind_tc_ok] at actual
  unwrap_checked (kernel.endpoint.phase_form (entry after (0 : Fin 2)) (targetOrder words) exponent gram)
    as afterCosine, afterCosineCall at actual
  erw [entry_call after 1#usize (by decide), bind_tc_ok] at actual
  unwrap_checked (kernel.endpoint.phase_form (entry after (1 : Fin 2)) (targetOrder words) exponent gram)
    as afterSine, afterSineCall at actual
  unwrap_checked (Integer.add beforeCosine beforeSine) as sourceSum, beforeCall at actual
  unwrap_checked (Integer.add afterCosine afterSine) as targetSum, afterCall at actual
  unwrap_checked (Integer.subtract targetSum sourceSum) as difference, differenceCall at actual
  rw [entry_call free_surface.response.WAVES _ inside, bind_tc_ok] at actual
  unwrap_checked (kernel.wave_factor (entry free_surface.response.WAVES mode)) as wave, waveCall at actual
  unwrap_checked (Integer.scale_word difference wave) as weighted, weightedCall at actual
  refine ⟨intDenote difference, ?_, ?_⟩
  · rw [scale_physical _ _ _ actual, scale_wave _ _ _ weightedCall, wave_factor_value mode _ waveCall]
  · have cosine := phase_form_successful _ _ sourceBound exponent gram sourceGram _ beforeCosineCall
    have sine := phase_form_successful _ _ sourceBound exponent gram sourceGram _ beforeSineCall
    have cosineMapped := phase_form_successful _ _ targetBound exponent gram targetGram _ afterCosineCall
    have sineMapped := phase_form_successful _ _ targetBound exponent gram targetGram _ afterSineCall
    rw [subtraction _ _ _ differenceCall, addition _ _ _ beforeCall, addition _ _ _ afterCall]
    simp only [Int.cast_sub, Int.cast_add, sub_mul, add_mul, cosine, sine, cosineMapped, sineMapped,
      modalGram, Fin.sum_univ_two, before, after]

theorem odd_denominator : kernel.ODD_DENOMINATOR = ok 8442559125#u64 := by
  with_unfolding_all rfl

private theorem gram_shift : kernel.GRAM_BINARY_SHIFT = ok 10#i32 := by
  with_unfolding_all rfl

structure Evaluation (input : VerticalEnstrophyTransferWords) (output : Components) : Prop where
  source_bound : (sourceOrder input).val ≤ 8
  target_bound : (targetOrder input).val ≤ 8
  modes : ∀ mode : Fin 3, signedRatioValue (entry output.modes mode) output.binary_exponent =
    originalWordDifference input.«parameters» input.source_transverse input.target_transverse
      (sourceOrder input) (targetOrder input) mode
  total : signedRatioValue output.total output.binary_exponent =
    ∑ mode : Fin 3, signedRatioValue (entry output.modes mode) output.binary_exponent

private theorem evaluate_at_exponent_successful (input : VerticalEnstrophyTransferWords) (exponent : I32)
    (output : Components) (actual : kernel.endpoint.evaluate_at_exponent input exponent = ok (.Ok output)) :
    Evaluation input output := by
  let source := sourceOrder input
  let target := targetOrder input
  unfold kernel.endpoint.evaluate_at_exponent at actual
  simp only [entry_call input.source_order 1#usize (by decide), entry_call input.target_order 1#usize (by decide),
    bind_tc_ok] at actual
  change (if source = 0#usize then _ else _) = _ at actual
  split at actual
  · cases actual
  change (if source > free_surface.response.MAX_VERTICAL then _ else _) = _ at actual
  split at actual
  · cases actual
  rename_i sourceBound
  change (if target = 0#usize then _ else _) = _ at actual
  split at actual
  · cases actual
  change (if target > free_surface.response.MAX_VERTICAL then _ else _) = _ at actual
  split at actual
  · cases actual
  rename_i targetBound
  have maxVertical : free_surface.response.MAX_VERTICAL = 8#usize := by with_unfolding_all rfl
  rw [maxVertical] at sourceBound targetBound
  have sourceBound : source.val ≤ 8 := by scalar_tac
  have targetBound : target.val ≤ 8 := by scalar_tac
  let order := if source < target then target else source
  have selectOrder : (if source < target then ok target else ok source) = ok order := by
    by_cases h : source < target <;> simp [order, h]
  erw [selectOrder, bind_tc_ok] at actual
  have ordered : source.val ≤ order.val ∧ target.val ≤ order.val ∧ order.val ≤ 8 := by
    by_cases h : source < target
    · simp only [order, if_pos h]
      exact ⟨(UScalar.lt_equiv source target |>.mp h).le, Nat.le_refl _, targetBound⟩
    · simp only [order, if_neg h]
      exact ⟨Nat.le_refl _, Nat.le_of_not_gt (fun lt => h ((UScalar.lt_equiv source target).mpr lt)), sourceBound⟩
  unwrap_checked (kernel.gram_matrix order) as gram, gramCall at actual
  unwrap_checked (kernel.physical_scale input.«parameters») as physical, physicalCall at actual
  unwrap_checked (kernel.endpoint.modal_change input 0#usize exponent gram physical) as first, firstCall at actual
  unwrap_checked (kernel.endpoint.modal_change input 1#usize exponent gram physical) as second, secondCall at actual
  unwrap_checked (kernel.endpoint.modal_change input 2#usize exponent gram physical) as third, thirdCall at actual
  unwrap_checked (Integer.add first second) as partialSum, prefixCall at actual
  unwrap_checked (Integer.add partialSum third) as total, totalCall at actual
  obtain ⟨doubled, doubledCall, rest⟩ := bind_success (2#i32 * exponent) _ _ actual
  obtain ⟨scaled, scaledCall, rest⟩ := bind_success (doubled + physical.exponent) _ _ rest
  rw [gram_shift, bind_tc_ok] at rest
  obtain ⟨even, evenCall, rest⟩ := bind_success (scaled - 10#i32) _ _ rest
  obtain ⟨returned, returnedCall, rest⟩ := bind_success (even - 1#i32) _ _ rest
  have same : output = ⟨Array.make 3#usize [first, second, third], total, returned⟩ := by simpa using rest.symm
  subst output
  have powerValue : returned.val = 2 * exponent.val + physical.exponent.val - 10 - 1 := by
    have doubledVal := IScalar.mul_equiv 2#i32 exponent
    change IScalar.mul 2#i32 exponent = ok doubled at doubledCall
    have scaledVal := IScalar.add_equiv doubled physical.exponent
    have evenVal := IScalar.sub_equiv scaled 10#i32
    have returnedVal := IScalar.sub_equiv even 1#i32
    rw [doubledCall] at doubledVal
    rw [scaledCall] at scaledVal
    rw [evenCall] at evenVal
    rw [returnedCall] at returnedVal
    exact returnedVal.2.1.trans (by rw [evenVal.2.1, scaledVal.2.1, doubledVal.2.2.1]; rfl)
  have sameGram : kernel.gram_matrix order =
      NavierVerticalEnstrophySource.free_surface.response.vertical_enstrophy.kernel.gram_matrix order := by
    with_unfolding_all rfl
  rw [sameGram] at gramCall
  have gramValue := Source.gram_matrix_successful order ordered.2.2 gram gramCall
  have samePhysical : kernel.physical_scale input.«parameters» =
      NavierVerticalEnstrophySource.free_surface.response.vertical_enstrophy.kernel.physical_scale input.«parameters» := by
    with_unfolding_all rfl
  rw [samePhysical] at physicalCall
  have physicalValue := Source.physical_scale_successful _ physical physicalCall
  refine ⟨sourceBound, targetBound, ?_, ?_⟩
  · intro mode
    let numerators := Array.make 3#usize [first, second, third]
    have call : kernel.endpoint.modal_change input
          (Navier.FreeSurfaceResponseSource.Capture.finiteWord mode (by decide)) exponent gram physical =
        ok (.Ok (entry numerators mode)) := by
      fin_cases mode
      · exact firstCall
      · exact secondCall
      · exact thirdCall
    have sourceGram : Source.GramMeaning source gram :=
      fun i j hi hj => gramValue i j (hi.trans_le ordered.1) (hj.trans_le ordered.1)
    have targetGram : Source.GramMeaning target gram :=
      fun i j hi hj => gramValue i j (hi.trans_le ordered.2.1) (hj.trans_le ordered.2.1)
    obtain ⟨difference, numeratorValue, differenceValue⟩ :=
      modal_difference input mode exponent gram physical sourceBound targetBound sourceGram targetGram _ call
    exact signed_ratio_difference _ _ _ _ _ mode _ returned exponent physical difference
      powerValue numeratorValue physicalValue differenceValue
  · have sum := addition _ _ _ totalCall
    rw [addition _ _ _ prefixCall] at sum
    simp only [signedRatioValue, sum, Fin.sum_univ_three, Int.cast_add]
    let ratio (numerator : Source.PhaseForm) :=
      (intDenote numerator : ℝ) * (2 : ℝ) ^ returned.val / 8442559125
    change _ = ratio first + ratio second + ratio third
    dsimp only [ratio]
    ring

theorem evaluation_successful (input : VerticalEnstrophyTransferWords) (output : Components)
    (actual : kernel.endpoint.evaluate input = ok (.Ok output)) : Evaluation input output := by
  unfold kernel.endpoint.evaluate at actual
  unwrap_checked (kernel.endpoint.coefficient_exponent input.source_transverse) as exponent, _selected at actual
  exact evaluate_at_exponent_successful input exponent output actual

end
end Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction

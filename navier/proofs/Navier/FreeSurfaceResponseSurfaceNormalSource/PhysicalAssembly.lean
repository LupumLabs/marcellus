import Navier.FreeSurfaceResponseSurfaceNormalSource.Assembly
import Navier.FreeSurfaceResponseSurfaceNormalSource.Admission
import Navier.FreeSurfaceResponseSurfaceNormalSource.OriginalWords

/-! The common chart and actual reconstructed original-word endpoint jets
identify every signed returned term in physical units. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseSurfaceNormalSource

namespace Navier.FreeSurfaceResponseSurfaceNormalSource.PhysicalAssembly

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open SharedArithmetic
open free_surface.response.surface_normal

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

local instance : NeZero (8#usize).val := ⟨by decide⟩
local instance : NeZero (6#usize).val := ⟨by decide⟩

theorem normalized (words : SurfaceNormalWords) (inputs : kernel.Inputs)
    (meaning : Admission.InputsMeaning words inputs) (index : Fin 7) :
    (Assembly.inputValue inputs (Admission.chartSlot index) : ℝ) /
      (Assembly.inputValue inputs 7 : ℝ) = wordValue (Admission.chartWord words index).val := by
  rw [show (Assembly.inputValue inputs (Admission.chartSlot index) : ℝ) =
    WordMeaning.scale inputs.fractional_bits * wordValue (Admission.chartWord words index).val from meaning.values index,
    show (Assembly.inputValue inputs 7 : ℝ) = WordMeaning.scale inputs.fractional_bits from meaning.scale]
  exact mul_div_cancel_left₀ _ (WordMeaning.scale_positive _).ne'

theorem chart_positive (words : SurfaceNormalWords) (inputs : kernel.Inputs)
    (meaning : Admission.InputsMeaning words inputs) (index : Fin 7) :
    0 < (Assembly.inputValue inputs (Admission.chartSlot index) : ℝ) := by
  change 0 < (natDenote (entry inputs.values (Admission.chartSlot index)) : ℝ)
  rw [meaning.values index]
  exact mul_pos (WordMeaning.scale_positive _) (meaning.positive_chart index)

structure JetsMeaning (words : SurfaceNormalWords) (inputs : kernel.Inputs)
    (phase : Fin 2) (right : Bool) (jets : kernel.Jets) : Prop where
  normal : (intDenote jets.normal : ℝ) = WordMeaning.scale inputs.fractional_bits *
    OriginalWords.normal words.row phase right
  height : (intDenote jets.height : ℝ) = WordMeaning.scale inputs.fractional_bits *
    OriginalWords.height words.row right
  slope : (intDenote jets.slope : ℝ) = WordMeaning.scale inputs.fractional_bits *
    OriginalWords.slope words.row right
  third : (intDenote jets.third : ℝ) = WordMeaning.scale inputs.fractional_bits *
    OriginalWords.third words.row right
  rate : (intDenote jets.rate_slope : ℝ) = WordMeaning.scale inputs.fractional_bits *
    OriginalWords.rateSlopeNumerator words.row right

structure Meaning (words : SurfaceNormalWords) (phase : Fin 2) (right : Bool)
    (m : U64) (output : Components) : Prop where
  normal : Quotients.signed output.applied_normal output.denominator = OriginalWords.normal words.row phase right
  restoring : Quotients.signed output.restoring_normal output.denominator =
    OriginalWords.rowRestoring words.row m.val * OriginalWords.height words.row right
  stress : Quotients.signed output.reference_stress output.denominator = OriginalWords.rowStress words.row m.val right
  center : Quotients.signed output.balance_center output.denominator = OriginalWords.rowCenter words.row m.val phase right
  defect : Quotients.signed output.normal_defect output.denominator = OriginalWords.rowDefect words.row m.val phase right
  positive : 0 < natDenote output.denominator
  restoring_positive : 0 < OriginalWords.rowRestoring words.row m.val

theorem successful (words : SurfaceNormalWords) (inputs : kernel.Inputs) (m : U64)
    (phase : Fin 2) (right : Bool) (jets : kernel.Jets) (output : Components)
    (admitted : Admission.InputsMeaning words inputs)
    (produced : JetsMeaning words inputs phase right jets)
    (actual : kernel.assemble inputs m jets = ok (.Ok output)) : Meaning words phase right m output := by
  have assembled := Assembly.successful inputs m jets output actual
  obtain ⟨factors, factorMeaning, normalEq, restoringEq, stressEq, denominatorEq⟩ := assembled.factors
  have modePositive : 0 < (m.val : ℝ) := by
    rcases factorMeaning.mode with one | four | five <;> simp [*]
  have hPos := chart_positive words inputs admitted 0
  have kPos := chart_positive words inputs admitted 5
  have dtPos := chart_positive words inputs admitted 6
  have scalePos : 0 < (Assembly.inputValue inputs 7 : ℝ) := by
    rw [show (Assembly.inputValue inputs 7 : ℝ) = WordMeaning.scale inputs.fractional_bits from admitted.scale]
    exact WordMeaning.scale_positive _
  have cleared := Cleared.components
    (Assembly.inputValue inputs 1) (Assembly.inputValue inputs 2)
    (Assembly.inputValue inputs 3) (Assembly.inputValue inputs 4) m.val
    (Assembly.inputValue inputs 5) (Assembly.inputValue inputs 0)
    (Assembly.inputValue inputs 6) (Assembly.inputValue inputs 7)
    (intDenote jets.normal) (intDenote jets.height) (intDenote jets.slope)
    (intDenote jets.third) (intDenote jets.rate_slope)
    modePositive.ne' kPos.ne' hPos.ne' dtPos.ne' scalePos.ne'
  have normalValue : Quotients.signed output.applied_normal output.denominator =
      (intDenote jets.normal : ℝ) / (Assembly.inputValue inputs 7 : ℝ) := by
    change (intDenote output.applied_normal : ℝ) / (natDenote output.denominator : ℝ) = _
    rw [normalEq, denominatorEq, factorMeaning.normal, factorMeaning.denominator]
    convert cleared.1 using 1;
      simp only [Cleared.normalNumerator, Cleared.denominator, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have heightValue : Quotients.signed output.restoring_normal output.denominator =
      OriginalWords.restoring
        ((Assembly.inputValue inputs 1 : ℝ) / Assembly.inputValue inputs 7)
        ((Assembly.inputValue inputs 3 : ℝ) / Assembly.inputValue inputs 7)
        ((Assembly.inputValue inputs 4 : ℝ) / Assembly.inputValue inputs 7)
        ((m.val : ℝ) * ((Assembly.inputValue inputs 5 : ℝ) / Assembly.inputValue inputs 7) ^ 2) *
      ((intDenote jets.height : ℝ) / Assembly.inputValue inputs 7) := by
    change (intDenote output.restoring_normal : ℝ) / (natDenote output.denominator : ℝ) = _
    rw [restoringEq, denominatorEq, factorMeaning.restoring, factorMeaning.denominator]
    convert cleared.2.1 using 1;
      simp only [Cleared.heightNumerator, Cleared.denominator, Cleared.restoringNumerator,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    ring
  have stressValue : Quotients.signed output.reference_stress output.denominator =
      3 * ((Assembly.inputValue inputs 2 : ℝ) / Assembly.inputValue inputs 7) /
          ((Assembly.inputValue inputs 0 : ℝ) / Assembly.inputValue inputs 7) *
          ((intDenote jets.slope : ℝ) / Assembly.inputValue inputs 7) -
        ((Assembly.inputValue inputs 2 : ℝ) / Assembly.inputValue inputs 7) /
          ((m.val : ℝ) * ((Assembly.inputValue inputs 5 : ℝ) / Assembly.inputValue inputs 7) ^ 2 *
            ((Assembly.inputValue inputs 0 : ℝ) / Assembly.inputValue inputs 7) ^ 3) *
          ((intDenote jets.third : ℝ) / Assembly.inputValue inputs 7) +
        ((Assembly.inputValue inputs 1 : ℝ) / Assembly.inputValue inputs 7) /
          ((m.val : ℝ) * ((Assembly.inputValue inputs 5 : ℝ) / Assembly.inputValue inputs 7) ^ 2 *
            ((Assembly.inputValue inputs 0 : ℝ) / Assembly.inputValue inputs 7)) *
          ((intDenote jets.rate_slope : ℝ) / (2 * Assembly.inputValue inputs 6)) := by
    change (intDenote output.reference_stress : ℝ) / (natDenote output.denominator : ℝ) = _
    rw [stressEq, denominatorEq, factorMeaning.slope, factorMeaning.third,
      factorMeaning.rate, factorMeaning.denominator]
    convert cleared.2.2 using 1;
      simp only [Cleared.stressNumerator, Cleared.denominator, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have normalizedChart := normalized words inputs admitted
  dsimp only [Admission.chartSlot] at normalizedChart
  have scaleEq : (Assembly.inputValue inputs 7 : ℝ) = WordMeaning.scale inputs.fractional_bits := admitted.scale
  have jet_normal := produced.normal
  have jet_height := produced.height
  have jet_slope := produced.slope
  have jet_third := produced.third
  have jet_rate := produced.rate
  have normalFinal : Quotients.signed output.applied_normal output.denominator = OriginalWords.normal words.row phase right := by
    rw [normalValue, scaleEq, jet_normal]
    exact mul_div_cancel_left₀ _ (WordMeaning.scale_positive _).ne'
  have normalized_height : (intDenote jets.height : ℝ) / Assembly.inputValue inputs 7 = OriginalWords.height words.row right := by
    rw [scaleEq, jet_height]
    exact mul_div_cancel_left₀ _ (WordMeaning.scale_positive _).ne'
  have normalized_slope : (intDenote jets.slope : ℝ) / Assembly.inputValue inputs 7 = OriginalWords.slope words.row right := by
    rw [scaleEq, jet_slope]
    exact mul_div_cancel_left₀ _ (WordMeaning.scale_positive _).ne'
  have normalized_third : (intDenote jets.third : ℝ) / Assembly.inputValue inputs 7 = OriginalWords.third words.row right := by
    rw [scaleEq, jet_third]
    exact mul_div_cancel_left₀ _ (WordMeaning.scale_positive _).ne'
  have normalized_rate : (intDenote jets.rate_slope : ℝ) / (2 * Assembly.inputValue inputs 6) =
      OriginalWords.rateSlope words.row right := by
    have dtEq := admitted.values 6
    change (Assembly.inputValue inputs 6 : ℝ) = WordMeaning.scale inputs.fractional_bits *
      Navier.FreeSurfaceResponseDetail.duration words.row at dtEq
    rw [jet_rate, dtEq]
    unfold OriginalWords.rateSlope
    have durationNonzero : Navier.FreeSurfaceResponseDetail.duration words.row ≠ 0 := by
      have positive := admitted.positive_chart 6
      change 0 < Navier.FreeSurfaceResponseDetail.duration words.row at positive
      exact positive.ne'
    field_simp [(WordMeaning.scale_positive inputs.fractional_bits).ne', durationNonzero]
  have restoringFinal : Quotients.signed output.restoring_normal output.denominator =
      OriginalWords.rowRestoring words.row m.val * OriginalWords.height words.row right := by
    rw [heightValue, normalized_height]
    erw [normalizedChart 1, normalizedChart 3, normalizedChart 4, normalizedChart 5]
    rfl
  have stressFinal : Quotients.signed output.reference_stress output.denominator = OriginalWords.rowStress words.row m.val right := by
    rw [stressValue, normalized_slope, normalized_third, normalized_rate]
    erw [normalizedChart 0, normalizedChart 1, normalizedChart 2, normalizedChart 5]
    rfl
  have centerFinal : Quotients.signed output.balance_center output.denominator = OriginalWords.rowCenter words.row m.val phase right := by
    change (intDenote output.balance_center : ℝ) / (natDenote output.denominator : ℝ) = _
    rw [assembled.center]
    push_cast
    rw [sub_div]
    change Quotients.signed output.applied_normal output.denominator -
      Quotients.signed output.restoring_normal output.denominator = _
    rw [normalFinal, restoringFinal]
    rfl
  have defectFinal : Quotients.signed output.normal_defect output.denominator = OriginalWords.rowDefect words.row m.val phase right := by
    change (intDenote output.normal_defect : ℝ) / (natDenote output.denominator : ℝ) = _
    rw [assembled.defect]
    push_cast
    rw [sub_div]
    change Quotients.signed output.balance_center output.denominator -
      Quotients.signed output.reference_stress output.denominator = _
    rw [centerFinal, stressFinal]
    rfl
  refine ⟨normalFinal, restoringFinal, stressFinal, centerFinal, defectFinal, assembled.positive, ?_⟩
  have rhoPositive := admitted.positive_chart 1
  have gravityPositive := admitted.positive_chart 3
  have tensionPositive := admitted.positive_chart 4
  have wavePositive := admitted.positive_chart 5
  change 0 < wordValue (entry words.row.«parameters» 1).val at rhoPositive
  change 0 < wordValue (entry words.row.«parameters» 3).val at gravityPositive
  change 0 < wordValue (entry words.row.«parameters» 4).val at tensionPositive
  change 0 < wordValue (entry words.row.«parameters» 5).val at wavePositive
  unfold OriginalWords.rowRestoring OriginalWords.restoring OriginalWords.waveSquare OriginalWords.parameter
  positivity

end
end Navier.FreeSurfaceResponseSurfaceNormalSource.PhysicalAssembly

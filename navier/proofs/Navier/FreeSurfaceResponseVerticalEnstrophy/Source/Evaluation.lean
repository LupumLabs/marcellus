import Navier.FreeSurfaceResponseVerticalEnstrophy.Source.PhysicalScale
import Navier.FreeSurfaceResponseVerticalEnstrophy.Source.Receipt

/-! Successful calls of the emitted modal and whole-observer functions expose
the actual arithmetic operands, phase forms, and returned register fields. -/

open Aeneas Aeneas.Std Result WP NavierVerticalEnstrophySource

namespace Navier.FreeSurfaceResponseVerticalEnstrophy.Source

open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseResidualSource
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open free_surface.response.residual
open free_surface.response.vertical_enstrophy
open SharedArithmetic
open scoped BigOperators SharedArithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev GramRegisters := Array (Array I64 8#usize) 8#usize
abbrev PhaseForm := arithmetic.Integer 140#usize
abbrev ModalRegister := reference.Register 140#usize

theorem modal_successful (phaseRows : Array free_surface.response.words.RowWords 2#usize)
    (order : Usize) (exponent : I32) (weights : kernel.TimeWeights) (gram : GramRegisters)
    (physical : kernel.PhysicalScale) (output : ModalRegister)
    (actual : kernel.modal_enstrophy phaseRows order exponent weights gram physical = ok (.Ok output)) :
    ∃ cosine sine : PhaseForm,
      kernel.phase_form (entry phaseRows (0 : Fin 2)) order exponent weights gram = ok (.Ok cosine) ∧
      kernel.phase_form (entry phaseRows (1 : Fin 2)) order exponent weights gram = ok (.Ok sine) ∧
      (natDenote output : ℤ) = (intDenote cosine + intDenote sine) *
        integerWaveSquare (entry phaseRows (0 : Fin 2))^2 * (natDenote physical.mantissa : ℤ) := by
  let cosineRow := entry phaseRows (0 : Fin 2)
  let sineRow := entry phaseRows (1 : Fin 2)
  unfold kernel.modal_enstrophy at actual
  simp only [entry_call phaseRows 0#usize (by decide), entry_call phaseRows 1#usize (by decide), bind_tc_ok] at actual
  unwrap_checked (kernel.phase_form cosineRow order exponent weights gram) as cosine, cosineCall at actual
  unwrap_checked (kernel.phase_form sineRow order exponent weights gram) as sine, sineCall at actual
  unwrap_checked (arithmetic.Integer.add cosine sine) as sum, sumCall at actual
  cases sign : sum.negative with
  | true => simp [sign] at actual
  | false =>
    simp only [sign, Bool.false_eq_true, if_false] at actual
    unwrap_checked (kernel.wave_factor cosineRow.integer_wave) as factor, factorCall at actual
    unwrap_checked (arithmetic.mul_word sum.magnitude factor) as weighted, weightedCall at actual
    refine ⟨cosine, sine, cosineCall, sineCall, ?_⟩
    have productValue := multiply_successful _ _ _ _ actual
    have weightedValue := mul_word_successful _ _ _ weightedCall
    have sumValue := signed_add_successful _ _ _ sumCall
    have magnitude : intDenote sum = (natDenote sum.magnitude : ℤ) := by
      change (if sum.negative then -(natDenote sum.magnitude : ℤ) else (natDenote sum.magnitude : ℤ)) = _
      simp [sign]
    rw [productValue, weightedValue, Nat.cast_mul, Nat.cast_mul, ← magnitude, sumValue,
      wave_factor_successful _ _ factorCall]
    rfl

def transverseOrder (input : VerticalEnstrophyWords) : Usize :=
  entry (rows input 0 0).order (1 : Fin 2)

structure EvaluationCalls (input : VerticalEnstrophyWords) (output : kernel.Components)
    (weights : kernel.TimeWeights) (exponent : I32) (gram : GramRegisters)
    (physical : kernel.PhysicalScale) : Prop where
  order_bound : (transverseOrder input).val ≤ 8
  time_call : kernel.time_weights input.time (rows input 0 0).temporal.stages = ok (.Ok weights)
  gram_call : kernel.gram_matrix (transverseOrder input) = ok (.Ok gram)
  physical_call : kernel.physical_scale (rows input 0 0).«parameters» = ok (.Ok physical)
  modal_calls : ∀ mode : Fin 3,
    kernel.modal_enstrophy (entry input.rows mode) (transverseOrder input) exponent weights gram physical =
      ok (.Ok (entry output.modes mode))
  total : natDenote output.total = ∑ mode : Fin 3, natDenote (entry output.modes mode)
  exponent_value : output.binary_exponent.val =
    2 * (exponent.val - weights.fractional_bits.val) + physical.exponent.val - 10 - 1

theorem evaluation_successful (input : VerticalEnstrophyWords) (output : kernel.Components)
    (actual : kernel.evaluate input = ok (.Ok output)) :
    ∃ weights exponent gram physical, EvaluationCalls input output weights exponent gram physical := by
  let order := transverseOrder input
  let base := rows input 0 0
  unfold kernel.evaluate at actual
  rw [entry_call input.rows 0#usize (by decide), bind_tc_ok] at actual
  rw [entry_call (entry input.rows ⟨(0#usize : Usize).val, by decide⟩) 0#usize (by decide), bind_tc_ok] at actual
  rw [entry_call (entry (entry input.rows ⟨(0#usize : Usize).val, by decide⟩)
    ⟨(0#usize : Usize).val, by decide⟩).order 1#usize (by decide), bind_tc_ok] at actual
  change (if order = 0#usize then _ else _) = _ at actual
  by_cases zero : order = 0#usize
  · rw [if_pos zero] at actual
    cases actual
  · rw [if_neg zero] at actual
    change (if order > free_surface.response.MAX_VERTICAL then _ else _) = _ at actual
    by_cases exceeds : order > free_surface.response.MAX_VERTICAL
    · rw [if_pos exceeds] at actual
      cases actual
    · rw [if_neg exceeds] at actual
      have maxVertical : free_surface.response.MAX_VERTICAL = 8#usize := by
        with_unfolding_all rfl
      have bounded : order.val ≤ 8 := by
        rw [maxVertical] at exceeds
        scalar_tac
      unwrap_checked (kernel.time_weights input.time base.temporal.stages) as weights, timed at actual
      unwrap_checked (kernel.coefficient_exponent input order) as exponent, _exponentCall at actual
      unwrap_checked (kernel.gram_matrix order) as gram, gramCall at actual
      unwrap_checked (kernel.physical_scale base.«parameters») as physical, physicalCall at actual
      unwrap_checked (kernel.modal_enstrophy (entry input.rows (0 : Fin 3)) order exponent weights gram physical)
        as first, firstCall at actual
      rw [entry_call input.rows 1#usize (by decide), bind_tc_ok] at actual
      unwrap_checked (kernel.modal_enstrophy (entry input.rows (1 : Fin 3)) order exponent weights gram physical)
        as second, secondCall at actual
      rw [entry_call input.rows 2#usize (by decide), bind_tc_ok] at actual
      unwrap_checked (kernel.modal_enstrophy (entry input.rows (2 : Fin 3)) order exponent weights gram physical)
        as third, thirdCall at actual
      unwrap_checked (arithmetic.add first second) as partialSum, firstAdd at actual
      unwrap_checked (arithmetic.add partialSum third) as total, secondAdd at actual
      obtain ⟨difference, subtractedTime, rest⟩ := bind_success (exponent - weights.fractional_bits) _ _ actual
      obtain ⟨doubled, doubledCall, rest⟩ := bind_success (2#i32 * difference) _ _ rest
      obtain ⟨scaled, scaledCall, rest⟩ := bind_success (doubled + physical.exponent) _ _ rest
      rw [gram_binary_shift, bind_tc_ok] at rest
      obtain ⟨even, evenCall, rest⟩ := bind_success (scaled - 10#i32) _ _ rest
      obtain ⟨returned, returnedCall, rest⟩ := bind_success (even - 1#i32) _ _ rest
      have same : output = ⟨Array.make 3#usize [first, second, third], total, returned⟩ := by simpa using rest.symm
      subst output
      refine ⟨weights, exponent, gram, physical, bounded, timed, gramCall, physicalCall, ?_, ?_, ?_⟩
      · intro mode
        fin_cases mode
        · exact firstCall
        · exact secondCall
        · exact thirdCall
      · have prefixValue := add_successful _ _ _ firstAdd
        have totalValue := add_successful _ _ _ secondAdd
        rw [Fin.sum_univ_three]
        exact totalValue.trans (congrArg (· + natDenote third) prefixValue)
      · have diffVal := IScalar.sub_equiv exponent weights.fractional_bits
        have doubledVal := IScalar.mul_equiv 2#i32 difference
        change IScalar.mul 2#i32 difference = ok doubled at doubledCall
        have scaledVal := IScalar.add_equiv doubled physical.exponent
        have evenVal := IScalar.sub_equiv scaled 10#i32
        have returnedVal := IScalar.sub_equiv even 1#i32
        rw [subtractedTime] at diffVal
        rw [doubledCall] at doubledVal
        rw [scaledCall] at scaledVal
        rw [evenCall] at evenVal
        rw [returnedCall] at returnedVal
        exact returnedVal.2.1.trans (by rw [evenVal.2.1, scaledVal.2.1, doubledVal.2.2.1, diffVal.2.1]; rfl)

end Navier.FreeSurfaceResponseVerticalEnstrophy.Source

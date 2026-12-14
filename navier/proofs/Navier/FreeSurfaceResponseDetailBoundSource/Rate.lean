import Navier.FreeSurfaceResponseDetailBoundSource.ResultFacts
import Navier.FreeSurfaceResponseDetailBoundSource.WordMeaning
import Navier.FreeSurfaceResponseDetail.ExactComponents

/-! The actual endpoint-rate kernel, from original source/stage words.
No rounded native derivative array or recorded timestamp enters this theorem.
-/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseDetailBoundSource

namespace Navier.FreeSurfaceResponseDetailBoundSource.Rate

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail
open Navier.FreeSurfaceResponseDetailSource ArrayFacts
open Navier.FreeSurfaceResponseResidualSource
open ResultFacts WordMeaning
open free_surface.response.observation_bound

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

local instance : NeZero (2#usize).val := ⟨by decide⟩

local macro "extract_checked " first:term " as " value:ident ", " called:ident " at " actual:ident : tactic =>
  `(tactic|
    (have saved := $actual
     clear $actual
     obtain ⟨reply, $called, $actual⟩ := bind_success $first _ _ saved
     clear saved
     have has_value : ∃ input, reply = core.result.Result.Ok input := by
       cases reply with
       | Ok input => exact ⟨input, rfl⟩
       | Err error =>
         simp! [core.result.Result.Insts.CoreOpsTry.branch,
           core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
           core.convert.FromSame.from] at $actual:ident
     obtain ⟨$value, reply_value⟩ := has_value
     rw [reply_value] at $called:ident $actual:ident
     simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at $actual:ident))

private theorem widened_real (word : U64) (bits : U32) (bound : bits.val < 256)
    (small : free_surface.response.residual.arithmetic.Integer 4#usize)
    (wide : free_surface.response.residual.arithmetic.Integer 64#usize)
    (decoded : free_surface.response.residual.scaled_small word bits = ok (.Ok small))
    (widened : free_surface.response.residual.arithmetic.Integer.widen 64#usize small = ok (.Ok wide)) :
    (SignedArithmetic.denote wide : ℝ) = scale bits * wordValue word.val := by
  rw [SharedArithmetic.signed_widen_call] at widened
  have equation := SignedArithmetic.widen_successful 64#usize small wide widened
  have casted : (SignedArithmetic.denote wide : ℝ) = (SignedArithmetic.denote small : ℝ) := by
    exact_mod_cast equation
  exact casted.trans (small_real_mul word bits bound small decoded)

theorem successful (row : free_surface.response.words.RowWords) (index : Usize)
    (inside : index.val < 8) (right : Bool) (bits : U32) (bound : bits.val < 256)
    (output : free_surface.response.residual.arithmetic.Integer 64#usize)
    (actual : kernel.rate_numerator row index right bits = ok (.Ok output)) :
    (SignedArithmetic.denote output : ℝ) = scale bits *
      ExactComponents.rateNumerator row .poloidal ⟨index.val, inside⟩ right := by
  have stageZero : (0 : Fin (2#usize).val).val = 0 := by decide
  have stageOne : (1 : Fin (2#usize).val).val = 1 := by decide
  have guard : ¬ index >= free_surface.response.MAX_VERTICAL := by
    simp only [free_surface.response.MAX_VERTICAL]
    scalar_tac
  unfold kernel.rate_numerator at actual
  rw [if_neg guard, entry_call row.source_poloidal index inside, bind_tc_ok] at actual
  extract_checked (free_surface.response.residual.scaled_small (entry row.source_poloidal ⟨index.val, inside⟩) bits) as sourceSmall, sourceCall at actual
  extract_checked (free_surface.response.residual.arithmetic.Integer.widen 64#usize sourceSmall) as source, sourceWide at actual
  have sourceValue := widened_real _ bits bound sourceSmall source sourceCall sourceWide
  erw [entry_call row.stage_poloidal 0#usize (by decide), bind_tc_ok,
    entry_call (entry row.stage_poloidal 0) index inside, bind_tc_ok] at actual
  extract_checked (free_surface.response.residual.scaled_small (entry (entry row.stage_poloidal 0) ⟨index.val, inside⟩) bits) as firstSmall, firstCall at actual
  extract_checked (free_surface.response.residual.arithmetic.Integer.widen 64#usize firstSmall) as first, firstWide at actual
  have firstValue := widened_real _ bits bound firstSmall first firstCall firstWide
  by_cases method : row.temporal.stages = 1#usize
  · rw [if_pos method] at actual
    extract_checked (free_surface.response.residual.arithmetic.Integer.subtract first source) as difference, subtracted at actual
    rw [SharedArithmetic.signed_subtract_call] at subtracted
    rw [SharedArithmetic.scale_word_call] at actual
    have subValue := SignedArithmetic.subtract_successful first source difference subtracted
    have outputValue := SignedArithmetic.scale_word_successful difference output 2#u64 actual
    have methodValue : row.temporal.stages.val = 1 := by scalar_tac
    simp only [ExactComponents.rateNumerator, methodValue, ↓reduceIte,
      sectorSource, sectorStage, decoded]
    rw [outputValue, subValue]
    push_cast
    rw [firstValue, sourceValue]
    norm_num only [show (2#u64 : U64).val = 2 from rfl,
      show (4#u64 : U64).val = 4 from rfl, show (5#u64 : U64).val = 5 from rfl,
      show (8#u64 : U64).val = 8 from rfl, show (9#u64 : U64).val = 9 from rfl]; (unfold entry; norm_num only [stageZero, stageOne, Fin.val_zero, Fin.val_one]; ring)
  · rw [if_neg method] at actual
    by_cases two : row.temporal.stages = 2#usize
    · have flag : (row.temporal.stages != 2#usize) = false := by simp [two]
      simp only [flag, Bool.false_eq_true, ↓reduceIte] at actual
      erw [entry_call row.stage_poloidal 1#usize (by decide), bind_tc_ok,
        entry_call (entry row.stage_poloidal 1) index inside, bind_tc_ok] at actual
      extract_checked (free_surface.response.residual.scaled_small (entry (entry row.stage_poloidal 1) ⟨index.val, inside⟩) bits) as lastSmall, lastCall at actual
      extract_checked (free_surface.response.residual.arithmetic.Integer.widen 64#usize lastSmall) as last, lastWide at actual
      have lastValue := widened_real _ bits bound lastSmall last lastCall lastWide
      have methodValue : row.temporal.stages.val ≠ 1 := by scalar_tac
      cases right with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at actual
        extract_checked (free_surface.response.residual.arithmetic.Integer.scale_word first 9#u64) as first9, firstScale at actual
        extract_checked (free_surface.response.residual.arithmetic.Integer.scale_word source 8#u64) as source8, sourceScale at actual
        extract_checked (free_surface.response.residual.arithmetic.Integer.subtract first9 source8) as difference, subtracted at actual
        rw [SharedArithmetic.scale_word_call] at firstScale sourceScale
        rw [SharedArithmetic.signed_subtract_call] at subtracted actual
        have firstScaled := SignedArithmetic.scale_word_successful first first9 9#u64 firstScale
        have sourceScaled := SignedArithmetic.scale_word_successful source source8 8#u64 sourceScale
        have subValue := SignedArithmetic.subtract_successful first9 source8 difference subtracted
        have outputValue := SignedArithmetic.subtract_successful difference last output actual
        simp only [ExactComponents.rateNumerator, methodValue, ↓reduceIte,
          sectorSource, sectorStage, decoded]
        rw [outputValue, subValue, firstScaled, sourceScaled]
        push_cast
        rw [firstValue, sourceValue, lastValue]
        norm_num only [show (2#u64 : U64).val = 2 from rfl,
          show (4#u64 : U64).val = 4 from rfl, show (5#u64 : U64).val = 5 from rfl,
          show (8#u64 : U64).val = 8 from rfl, show (9#u64 : U64).val = 9 from rfl]; (unfold entry; norm_num only [stageZero, stageOne, Fin.val_zero, Fin.val_one]; ring)
      | true =>
        simp only [↓reduceIte] at actual
        extract_checked (free_surface.response.residual.arithmetic.Integer.scale_word source 4#u64) as source4, sourceScale at actual
        extract_checked (free_surface.response.residual.arithmetic.Integer.scale_word first 9#u64) as first9, firstScale at actual
        extract_checked (free_surface.response.residual.arithmetic.Integer.subtract source4 first9) as difference, subtracted at actual
        extract_checked (free_surface.response.residual.arithmetic.Integer.scale_word last 5#u64) as last5, lastScale at actual
        rw [SharedArithmetic.scale_word_call] at sourceScale firstScale lastScale
        rw [SharedArithmetic.signed_subtract_call] at subtracted
        rw [SharedArithmetic.signed_add_call] at actual
        have sourceScaled := SignedArithmetic.scale_word_successful source source4 4#u64 sourceScale
        have firstScaled := SignedArithmetic.scale_word_successful first first9 9#u64 firstScale
        have lastScaled := SignedArithmetic.scale_word_successful last last5 5#u64 lastScale
        have subValue := SignedArithmetic.subtract_successful source4 first9 difference subtracted
        have outputValue := SignedArithmetic.add_successful difference last5 output actual
        simp only [ExactComponents.rateNumerator, methodValue, ↓reduceIte,
          sectorSource, sectorStage, decoded]
        rw [outputValue, subValue, sourceScaled, firstScaled, lastScaled]
        push_cast
        rw [sourceValue, firstValue, lastValue]
        norm_num only [show (2#u64 : U64).val = 2 from rfl,
          show (4#u64 : U64).val = 4 from rfl, show (5#u64 : U64).val = 5 from rfl,
          show (8#u64 : U64).val = 8 from rfl, show (9#u64 : U64).val = 9 from rfl]; (unfold entry; norm_num only [stageZero, stageOne, Fin.val_zero, Fin.val_one]; ring)
    · have flag : (row.temporal.stages != 2#usize) = true := by simp [two]
      simp [flag] at actual

end
end Navier.FreeSurfaceResponseDetailBoundSource.Rate

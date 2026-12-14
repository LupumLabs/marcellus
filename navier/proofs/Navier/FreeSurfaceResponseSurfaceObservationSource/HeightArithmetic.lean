import Navier.FreeSurfaceResponseSurfaceObservationSource.WordMeaning
import Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
import Navier.FreeSurfaceResponseDetailSource.ArrayFacts

/-! Actual checked height numerators and positive denominator. The signed
reconstruction uses each original source/stage word before any energy square. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseSurfaceObservationSource

namespace Navier.FreeSurfaceResponseSurfaceObservationSource.HeightArithmetic

open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseResidualSource
open Navier.FreeSurfaceResponse (wordValue)
open SharedArithmetic
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open free_surface.response.catalogue_observation
open free_surface.response.residual.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

local instance : NeZero (2#usize).val := ⟨by decide⟩
local instance : NeZero (3#usize).val := ⟨by decide⟩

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

theorem denominator_successful (inputs : kernel.Inputs) (time : kernel.TimeChart)
    (output : reference.NonZeroRegister 96#usize)
    (actual : kernel.height_denominator inputs time = ok (.Ok output)) :
    0 < natDenote output ∧
      natDenote output = 2 * natDenote inputs.scale * natDenote time.denominator ^ 2 := by
  unfold kernel.height_denominator at actual
  extract_checked (multiply 96#usize time.denominator time.denominator) as square, squareCall at actual
  extract_checked (multiply 96#usize inputs.scale square) as scaled, scaledCall at actual
  extract_checked (mul_word scaled 2#u64) as doubled, doubledCall at actual
  obtain ⟨option, checked, meaning⟩ := spec_imp_exists (nonzero_spec doubled)
  rw [checked, bind_tc_ok] at actual
  cases option with
  | none => simp [core.option.Option.ok_or] at actual
  | some value =>
    simp only [core.option.Option.ok_or] at actual
    cases actual
    obtain ⟨same, positive⟩ := meaning
    have squareEq := multiply_successful 96#usize _ _ _ squareCall
    have scaledEq := multiply_successful 96#usize _ _ _ scaledCall
    have doubledEq := mul_word_successful _ _ _ doubledCall
    simp only [show (2#u64 : U64).val = 2 from rfl] at doubledEq
    refine ⟨positive, ?_⟩
    rw [same, doubledEq, scaledEq, squareEq]
    ring

theorem numerator_successful (row : free_surface.response.words.RowWords) (bits : U32)
    (bound : bits.val < 256) (weights : Array (Integer 96#usize) 3#usize)
    (output : Integer 96#usize)
    (actual : kernel.height_numerator row bits weights = ok (.Ok output)) :
    (intDenote output : ℝ) = WordMeaning.scale bits *
      ((intDenote (entry weights 0) : ℝ) * wordValue row.source_height.val +
        (intDenote (entry weights 1) : ℝ) * wordValue (entry row.stage_height 0).val +
        (intDenote (entry weights 2) : ℝ) * wordValue (entry row.stage_height 1).val) ∧
      WordAdmission.Normalized output := by
  unfold kernel.height_numerator at actual
  extract_checked (free_surface.response.residual.scaled_small row.source_height bits) as source, sourceCall at actual
  rw [entry_call row.stage_height 0#usize (by decide), bind_tc_ok] at actual
  extract_checked (free_surface.response.residual.scaled_small (entry row.stage_height 0) bits) as first, firstCall at actual
  rw [entry_call row.stage_height 1#usize (by decide), bind_tc_ok] at actual
  extract_checked (free_surface.response.residual.scaled_small (entry row.stage_height 1) bits) as last, lastCall at actual
  rw [entry_call weights 0#usize (by decide), bind_tc_ok] at actual
  extract_checked (Integer.multiply 96#usize (entry weights 0) source) as sourceTerm, sourceTermCall at actual
  rw [entry_call weights 1#usize (by decide), bind_tc_ok] at actual
  extract_checked (Integer.multiply 96#usize (entry weights 1) first) as firstTerm, firstTermCall at actual
  rw [entry_call weights 2#usize (by decide), bind_tc_ok] at actual
  extract_checked (Integer.multiply 96#usize (entry weights 2) last) as lastTerm, lastTermCall at actual
  extract_checked (Integer.add sourceTerm firstTerm) as combined, combinedCall at actual
  have final := signed_add_normalized_successful combined lastTerm output actual
  refine ⟨?_, final.2⟩
  have sourceEq : (intDenote sourceTerm : ℝ) =
      (intDenote (entry weights 0) : ℝ) * (intDenote source : ℝ) := by
    exact_mod_cast signed_multiply_successful 96#usize _ _ _ sourceTermCall
  have firstEq : (intDenote firstTerm : ℝ) =
      (intDenote (entry weights 1) : ℝ) * (intDenote first : ℝ) := by
    exact_mod_cast signed_multiply_successful 96#usize _ _ _ firstTermCall
  have lastEq : (intDenote lastTerm : ℝ) =
      (intDenote (entry weights 2) : ℝ) * (intDenote last : ℝ) := by
    exact_mod_cast signed_multiply_successful 96#usize _ _ _ lastTermCall
  have combinedEq : (intDenote combined : ℝ) = (intDenote sourceTerm : ℝ) + (intDenote firstTerm : ℝ) := by
    exact_mod_cast signed_add_successful _ _ _ combinedCall
  have finalEq : (intDenote output : ℝ) = (intDenote combined : ℝ) + (intDenote lastTerm : ℝ) := by
    exact_mod_cast final.1
  rw [finalEq, combinedEq, sourceEq, firstEq, lastEq,
    WordMeaning.small_real_mul _ _ bound source sourceCall,
    WordMeaning.small_real_mul _ _ bound first firstCall,
    WordMeaning.small_real_mul _ _ bound last lastCall]
  ring

end
end Navier.FreeSurfaceResponseSurfaceObservationSource.HeightArithmetic

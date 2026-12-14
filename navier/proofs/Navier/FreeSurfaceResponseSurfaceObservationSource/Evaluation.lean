import Navier.FreeSurfaceResponseSurfaceObservationSource.SharedArithmetic
import Navier.FreeSurfaceResponseSurfaceObservationSource.CapturedWords
import Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts

/-! Actual successful complete evaluation exposes all original-word producers
and all three native Q64 root calls, with the returned fields preserved. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseSurfaceObservationSource

namespace Navier.FreeSurfaceResponseSurfaceObservationSource.Evaluation

open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open free_surface.response.catalogue_observation

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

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

def energyTerms (output : Components) : kernel.EnergyTerms where
  full := output.full
  retained := output.retained
  omitted := output.omitted
  denominator := output.energy_denominator

structure Calls (words : CatalogueObservationWords) (output : Components)
    (inputs : kernel.Inputs) (time : kernel.TimeChart)
    (weights : Array (free_surface.response.residual.arithmetic.Integer 96#usize) 3#usize) : Prop where
  admission : kernel.admit_words words = ok (.Ok inputs)
  time_chart : kernel.time_chart words.time = ok (.Ok time)
  temporal : kernel.temporal_weights time (CapturedWords.rows words 0 0).temporal.stages = ok (.Ok weights)
  height_denominator : kernel.height_denominator inputs time = ok (.Ok output.height_denominator)
  reconstruct : kernel.reconstruct words inputs weights = ok (.Ok output.heights)
  energies : kernel.energies inputs output.heights output.height_denominator words.mask = ok (.Ok (energyTerms output))
  full_root : kernel.inverse_root output.full output.energy_denominator = ok (.Ok output.full_nz.lower_q64)
  retained_root : kernel.inverse_root output.retained output.energy_denominator = ok (.Ok output.retained_nz.lower_q64)
  difference_root : kernel.difference_root output.omitted output.energy_denominator = ok (.Ok output.difference_q64)

set_option backward.isDefEq.respectTransparency false in
private theorem admitted_successful (words : CatalogueObservationWords) (inputs : kernel.Inputs) (time : kernel.TimeChart)
    (output : Components) (actual : kernel.evaluate_admitted words inputs time = ok (.Ok output)) :
    ∃ weights,
      kernel.temporal_weights time (CapturedWords.rows words 0 0).temporal.stages = ok (.Ok weights) ∧
      kernel.height_denominator inputs time = ok (.Ok output.height_denominator) ∧
      kernel.reconstruct words inputs weights = ok (.Ok output.heights) ∧
      kernel.energies inputs output.heights output.height_denominator words.mask = ok (.Ok (energyTerms output)) ∧
      kernel.inverse_root output.full output.energy_denominator = ok (.Ok output.full_nz.lower_q64) ∧
      kernel.inverse_root output.retained output.energy_denominator = ok (.Ok output.retained_nz.lower_q64) ∧
      kernel.difference_root output.omitted output.energy_denominator = ok (.Ok output.difference_q64) := by
  unfold kernel.evaluate_admitted at actual
  rw [entry_call words.rows 0#usize (by decide),bind_tc_ok,
    entry_call (entry words.rows ⟨(0#usize : Usize).val,by decide⟩) 0#usize (by decide),bind_tc_ok] at actual
  extract_checked (kernel.temporal_weights time (CapturedWords.rows words 0 0).temporal.stages) as weights, weightsCall at actual
  extract_checked (kernel.height_denominator inputs time) as denominator, denominatorCall at actual
  extract_checked (kernel.reconstruct words inputs weights) as heights, heightsCall at actual
  extract_checked (kernel.energies inputs heights denominator words.mask) as energies, energiesCall at actual
  extract_checked (kernel.inverse_root energies.full energies.denominator) as full, fullCall at actual
  extract_checked (kernel.inverse_root energies.retained energies.denominator) as retained, retainedCall at actual
  extract_checked (kernel.difference_root energies.omitted energies.denominator) as difference, differenceCall at actual
  cases actual
  exact ⟨weights,weightsCall,denominatorCall,heightsCall,energiesCall,fullCall,retainedCall,differenceCall⟩

theorem successful (words : CatalogueObservationWords) (output : Components)
    (actual : kernel.evaluate words = ok (.Ok output)) : ∃ inputs time weights, Calls words output inputs time weights := by
  unfold kernel.evaluate at actual
  extract_checked (kernel.admit_words words) as inputs, inputsCall at actual
  extract_checked (kernel.time_chart words.time) as time, timeCall at actual
  obtain ⟨returned,admittedCall,mapped⟩ := bind_success (kernel.evaluate_admitted words inputs time) _ _ actual
  have same : returned = .Ok output := map_err_success _ returned () output mapped
  rw [same] at admittedCall
  obtain ⟨weights,weightsCall,denominatorCall,heightsCall,energiesCall,fullCall,retainedCall,differenceCall⟩ :=
    admitted_successful words inputs time output admittedCall
  exact ⟨inputs,time,weights,inputsCall,timeCall,weightsCall,denominatorCall,heightsCall,
    energiesCall,fullCall,retainedCall,differenceCall⟩

end Navier.FreeSurfaceResponseSurfaceObservationSource.Evaluation

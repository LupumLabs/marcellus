import Navier.FreeSurfaceResponsePiecewiseChargeSource.CellResults
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ChargeNormalization

/-! The complete emitted original-word cell evaluator returns exactly the
physical momentum charge, kinematic charge and endpoint reference energy.
No arithmetic, chart, flux, moment or output-identity premise is supplied.
-/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.Evaluation

open WordMeaning ReconstructionInterface
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem original_words_successful (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (output : ExactCellCharge) (actual : kernel.evaluate_cell packet dual=ok (.Ok output)) :
    OriginalWords.ChargesMeaning packet dual output := by
  obtain ⟨calls,normalized⟩ := ChargeNormalization.evaluate_cell_normalized packet dual output actual
  have modes := CellResults.modes_normalized calls.c2 packet dual calls.fractional calls.chart normalized.original
    calls.accumulated calls.c3 calls.modes
  rw [normalized.original.meaning.fractional_value] at modes
  exact ⟨normalized.momentum_denominator,normalized.kinematic_denominator,normalized.energy_denominator,
    normalized.momentum.trans modes.1,normalized.kinematic.trans modes.2.1,normalized.energy.trans modes.2.2⟩

theorem original_cell_valid (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (output : ExactCellCharge) (actual : kernel.evaluate_cell packet dual=ok (.Ok output)) :
    (OriginalWords.cellData packet dual).Valid := by
  obtain ⟨calls,_normalized⟩ := ChargeNormalization.evaluate_cell_normalized packet dual output actual
  exact (Admission.admission_successful calls.context packet dual calls.fractional calls.integer calls.c1 calls.admission).2.2

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.Evaluation

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.Evaluation.original_words_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.Evaluation.original_words_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.Evaluation.original_cell_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.Evaluation.original_cell_valid

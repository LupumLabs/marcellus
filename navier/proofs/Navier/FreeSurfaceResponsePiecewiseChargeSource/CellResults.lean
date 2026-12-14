import Navier.FreeSurfaceResponsePiecewiseChargeSource.CellCharges
import Navier.FreeSurfaceResponsePiecewiseChargeSource.BlockMoments

/-! Exact physical I, K and stage-two energy from the actual whole-cell mode
accumulators. Full signed spatial/time moments have no truncation premise.
-/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.CellResults

open WordMeaning ReconstructionInterface ChartMeaning ChartResults
open CellCharges ModeCharges PhaseCharges
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem kinematic_normalized (c : ChartAlgebra.Chart) (valid : c.Valid) (mode : Fin 3)
    (b : BlockData) (fractional : U32) (physical : b.physical=c.physical mode)
    (duration : b.duration=c.duration) :
    kinematicBlock c mode b fractional/ChartAlgebra.kDenominator c (shapeDenominator fractional)=b.K := by
  let C := shapeDenominator fractional
  let raw := 540*C^2*(c.a 6)^2*scalarTimeMoment b.kappa
  have nonzero : C≠0 := ne_of_gt (shapeDenominator_positive fractional)
  have nonzeroD : c.a 6≠0 := ne_of_gt (valid.2 6)
  have moment : raw/(C^2*(c.a 6)^2*540)=scalarTimeMoment b.kappa := by
    dsimp only [raw]
    field_simp [nonzero,nonzeroD]
  exact ChartAlgebra.kinematic_block c valid C nonzero mode b physical duration raw moment

theorem modes_normalized (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (fractional : U32) (chart : kernel.Chart) (original : OriginalChart packet dual fractional chart)
    (output : kernel.Accumulated) (next : Context)
    (actual : kernel.evaluate_modes ctx packet dual chart=ok (.Ok output,next)) :
    (model chart).a 6*(natDenote output.momentum : ℚ)/
      ChartAlgebra.iDenominator (model chart) (shapeDenominator chart.fractional) ChartMoments.normDenominator=
        (OriginalWords.cellData packet dual).I ∧
    (natDenote output.kinematic : ℚ)/
      ChartAlgebra.kDenominator (model chart) (shapeDenominator chart.fractional)=
        (OriginalWords.cellData packet dual).K ∧
    (natDenote output.energy : ℚ)/
      ChartAlgebra.eDenominator (model chart) (shapeDenominator chart.fractional) ChartMoments.normDenominator=
        (OriginalWords.cellData packet dual).endpointEnergy := by
  obtain ⟨momentum,kinematic,energy⟩ := CellCharges.evaluate_modes_successful ctx packet dual fractional chart original output next actual
  refine ⟨?_,?_,?_⟩
  · rw [momentum]
    simp only [momentumMode,momentumPhase,CellData.I,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro mode _
    apply Finset.sum_congr rfl
    intro phase _
    exact BlockMoments.original_momentum_normalized (model chart) original.valid mode packet dual phase
      chart.fractional (ChartResults.physical original mode phase) original.duration.symm
  · rw [kinematic]
    simp only [kinematicMode,kinematicPhase,CellData.K,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro mode _
    apply Finset.sum_congr rfl
    intro phase _
    exact kinematic_normalized (model chart) original.valid mode _ chart.fractional
      (ChartResults.physical original mode phase) original.duration.symm
  · rw [energy]
    simp only [energyMode,energyPhase,CellData.endpointEnergy,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro mode _
    apply Finset.sum_congr rfl
    intro phase _
    exact BlockMoments.original_energy_normalized (model chart) original.valid mode packet dual phase
      chart.fractional (ChartResults.physical original mode phase)

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.CellResults

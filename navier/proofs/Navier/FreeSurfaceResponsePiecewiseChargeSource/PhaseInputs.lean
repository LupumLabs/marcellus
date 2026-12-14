import Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartResults
import Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCharges
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementCharges

/-! Actual original-word phase calls construct every local physical, load,
primitive and scalar input invariant used by the charge folds.
-/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.PhaseInputs

open WordMeaning ReconstructionInterface ChartMeaning ChartResults
open FluxInterface KinematicCalls KinematicCharges
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem native_fractional_bound {packet : OriginalWords.CellWords} {dual : OriginalWords.DualWords}
    {fractional : U32} {chart : kernel.Chart}
    (original : OriginalChart packet dual fractional chart) : chart.fractional.val ≤ 256 := by
  rw [original.meaning.fractional_value]
  exact original.bounded

theorem longitudinal_scale {packet : OriginalWords.CellWords} {dual : OriginalWords.DualWords}
    {fractional : U32} {chart : kernel.Chart}
    (original : OriginalChart packet dual fractional chart) (mode : Fin 3) (phase : Fin 2) :
    (model chart).L mode=LoadReconstruction.longitudinalScale (OriginalWords.cellData packet dual) mode := by
  unfold ChartAlgebra.Chart.L LoadReconstruction.longitudinalScale
  rw [ChartResults.k0 original,←ChartResults.physical original mode phase]
  rfl

theorem actual_inputs (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (fractional : U32) (chart : kernel.Chart) (original : OriginalChart packet dual fractional chart)
    (data : kernel.ModeData) (initial : kernel.Accumulated) (phaseWord : Usize)
    (output : kernel.Accumulated) (next : Context) (mode : Fin 3) (phase : Fin 2)
    (phaseIndex : phaseWord.val=phase.val) (modeMeaning : ModeMeaning (model chart) mode data)
    (calls : PhaseCalls ctx packet dual chart data initial phaseWord output next) :
    KinematicInputs (model chart) mode ((OriginalWords.cellData packet dual).block mode phase)
      chart data calls.block
      (LoadReconstruction.rawS (OriginalWords.cellData packet dual) mode phase)
      (LoadReconstruction.rawT (OriginalWords.cellData packet dual) mode phase) := by
  have hm : data.index.val < 3 := by rw [modeMeaning.index]; exact mode.isLt
  have hp : phaseWord.val < 2 := by rw [phaseIndex]; exact phase.isLt
  have sameMode : (⟨data.index.val,hm⟩ : Fin 3)=mode := Fin.ext modeMeaning.index
  have samePhase : (⟨phaseWord.val,hp⟩ : Fin 2)=phase := Fin.ext phaseIndex
  have bounded := native_fractional_bound original
  have totals := ShapeReconstruction.totals_successful {ctx with stage := .Shapes} packet dual
    data.index phaseWord hm hp chart.fractional bounded calls.totals calls.c1 calls.totals_call
  have height := LoadReconstruction.height_successful calls.c1 packet dual data.index phaseWord hm hp
    chart.fractional bounded calls.eta calls.c2 calls.height_call
  have normal := LoadReconstruction.load_successful calls.c2 packet dual data.index phaseWord 0#usize hm hp
    (by decide) chart.fractional bounded calls.normal calls.c3 calls.normal_call
  have longitudinal := LoadReconstruction.longitudinal_successful calls.c3 packet dual data.index phaseWord hm hp
    chart.fractional bounded calls.longitudinal calls.c4 calls.longitudinal_call
  have transverse := LoadReconstruction.transverse_successful calls.c4 packet dual data.index phaseWord hm hp
    chart.fractional bounded calls.transverse calls.c5 calls.transverse_call
  rw [sameMode,samePhase] at totals height normal longitudinal transverse
  refine {
    valid := original.valid
    mode_meaning := modeMeaning
    block_meaning := {
      physical := ChartResults.physical original mode phase
      duration := original.duration.symm
      eta := ?_
      normal := ?_
      longitudinal := longitudinal
      transverse := transverse
      longitudinal_contact := ?_
      transverse_contact := ?_ }
    totals := totals
    p := original.meaning.p
    duration_numerator := signed_parameters original 6
    norm := original.meaning.norm }
  · intro time
    exact height time
  · intro time
    exact normal time
  · intro side
    rw [LoadReconstruction.block_S,←longitudinal_scale original mode phase]
  · intro side
    rw [LoadReconstruction.block_gt,ChartResults.k0 original]

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.PhaseInputs

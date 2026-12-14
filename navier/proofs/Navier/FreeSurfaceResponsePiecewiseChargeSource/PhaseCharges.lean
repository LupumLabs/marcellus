import Navier.FreeSurfaceResponsePiecewiseChargeSource.PhaseInputs

/-! The complete actual phase return, with all graph invariants discharged
from its original packet, chart, load and primitive calls. -/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.PhaseCharges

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

def kinematicBlock (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData) (fractional : U32) : ℚ :=
  ChartAlgebra.Rnum c mode*(540*(shapeDenominator fractional)^2*(c.a 6)^2*scalarTimeMoment b.kappa)

def surfaceBlock (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData) (fractional : U32) : ℚ :=
  (shapeDenominator fractional)^2*ChartMoments.normDenominator*ChartAlgebra.energyWeight c mode 3*
    (∑ time,scalarPowers b.eta time)^2

def energyBlock (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData) (fractional : U32) : ℚ :=
  ElementCharges.energyElements c mode b fractional+surfaceBlock c mode b fractional

structure PhaseIncrement (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData)
    (fractional : U32) (before after : kernel.Accumulated) : Prop where
  momentum : (natDenote after.momentum : ℚ)=(natDenote before.momentum : ℚ)+
    ElementCharges.momentumElements c mode b fractional
  kinematic : (natDenote after.kinematic : ℚ)=(natDenote before.kinematic : ℚ)+
    kinematicBlock c mode b fractional
  energy : (natDenote after.energy : ℚ)=(natDenote before.energy : ℚ)+
    energyBlock c mode b fractional
  kinematic_charge : ((natDenote after.kinematic : ℚ)-(natDenote before.kinematic : ℚ))/
    ChartAlgebra.kDenominator c (shapeDenominator fractional)=b.K

theorem evaluate_phase_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (fractional : U32) (chart : kernel.Chart) (original : OriginalChart packet dual fractional chart)
    (data : kernel.ModeData) (initial : kernel.Accumulated) (phase : Usize) (hp : phase.val < 2)
    (output : kernel.Accumulated) (next : Context) (mode : Fin 3)
    (modeMeaning : ModeMeaning (model chart) mode data)
    (actual : kernel.evaluate_phase ctx packet dual chart data initial phase=ok (.Ok (),next,output)) :
    PhaseIncrement (model chart) mode ((OriginalWords.cellData packet dual).block mode ⟨phase.val,hp⟩)
      chart.fractional initial output := by
  obtain ⟨calls⟩ := evaluate_phase_calls ctx packet dual chart data initial phase output next actual
  let phaseFin : Fin 2 := ⟨phase.val,hp⟩
  let b := (OriginalWords.cellData packet dual).block mode phaseFin
  let rawS := LoadReconstruction.rawS (OriginalWords.cellData packet dual) mode phaseFin
  let rawT := LoadReconstruction.rawT (OriginalWords.cellData packet dual) mode phaseFin
  have inputs := PhaseInputs.actual_inputs ctx packet dual fractional chart original data initial phase
    output next mode phaseFin rfl modeMeaning calls
  have elements := ElementCharges.evaluate_elements_successful calls.c5 packet dual chart data calls.block
    initial calls.elements calls.c6 (model chart) original.valid mode phaseFin rfl
    (PhaseInputs.native_fractional_bound original) rawS rawT modeMeaning inputs.block_meaning inputs.totals calls.elements_call
  have scalar := scalar_tail_successful (model chart) mode b chart data calls.block rawS rawT inputs
    {calls.c6 with stage := .Combine} calls.elements output next calls.scalar
  refine ⟨?_,?_,?_,?_⟩
  · rw [scalar.momentum,elements.momentum]
  · rw [scalar.kinematic,elements.kinematic]
    rfl
  · rw [scalar.energy,elements.energy]
    change (natDenote initial.energy : ℚ)+ElementCharges.energyElements (model chart) mode b chart.fractional+
      surfaceBlock (model chart) mode b chart.fractional =
      (natDenote initial.energy : ℚ)+energyBlock (model chart) mode b chart.fractional
    rw [energyBlock,add_assoc]
  · rw [←elements.kinematic]
    exact scalar.kinematic_charge

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.PhaseCharges

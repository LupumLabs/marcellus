import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CommonCalls
import Navier.FreeSurfaceResponsePiecewiseChargeSource.OriginalWords
import Navier.FreeSurfaceResponsePiecewiseChargeSource.BlockMoments
import Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra

/-! Original-word and raw-accumulator meanings for the mixed producer. Local
chart/block invariants are constructed from actual calls by the full graph;
they are not inputs to the public cell or physical-history theorem. -/

open Aeneas Aeneas.Std
open NavierFreeSurfaceResponsePiecewiseMixedChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Interface

open Navier.FreeSurfaceResponsePiecewiseChargeSource
open WordMeaning ReconstructionInterface FluxInterface
open Navier.FreeSurface
open Navier.FreeSurface.PiecewiseCharge
open free_surface.response.piecewise_flow.charge

set_option autoImplicit false
set_option warningAsError true

noncomputable section

abbrev CellWords := OriginalWords.CellWords
abbrev DualWords := OriginalWords.DualWords
abbrev Charge := kernel.mixed.ExactMixedCellCharge
abbrev Accumulated := kernel.mixed.MixedAccumulated
abbrev cellData := OriginalWords.cellData

abbrev originalBlock (packet : CellWords) (dual : DualWords) (mode : Fin 3) (phase : Fin 2) : BlockData :=
  (cellData packet dual).block mode phase

/-- The native output has distinct strain and full-Hilbert charges. -/
def ChargesMeaning (packet : CellWords) (dual : DualWords) (output : Charge) : Prop :=
  0 < natDenote output.strain_dual.denominator ∧
  0 < natDenote output.hilbert.denominator ∧
  0 < natDenote output.endpoint_energy.denominator ∧
  OriginalWords.quotient output.strain_dual = PiecewiseMixedCharge.cellIMix (cellData packet dual) ∧
  OriginalWords.quotient output.hilbert = PiecewiseMixedCharge.cellJ (cellData packet dual) ∧
  OriginalWords.quotient output.endpoint_energy = (cellData packet dual).endpointEnergy

def mixedFlux (b : BlockData) (component : Fin 4) : Fin 3 → Pieces :=
  ChartAlgebra.row4 (PiecewiseMixedCharge.alphaMix b) b.beta b.fluxA b.fluxB component

def momentumElement (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData)
    (fractional : U32) (element : Fin 9) : ℚ :=
  ∑ component, ChartAlgebra.weight c mode component * momentumScale c fractional *
    elementSquare (mixedFlux b component) element

def momentumElements (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData)
    (fractional : U32) : ℚ :=
  ∑ element, momentumElement c mode b fractional element

/-- The existing raw kinematic accumulator remains distinct from the added
normal-load accumulator. Original duration enters only final normalization. -/
def kinematicRaw (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData) (fractional : U32) : ℚ :=
  ChartAlgebra.Rnum c mode * (shapeDenominator fractional)^2 * (c.a 6)^2 * 540 * scalarTimeMoment b.kappa

def normalRaw (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData) (fractional : U32) : ℚ :=
  PiecewiseMixedCharge.ChartAlgebra.normalWeight c mode * ChartMoments.timeSquare
    (PiecewiseMixedCharge.ChartAlgebra.splitL (shapeDenominator fractional * PiecewiseMixedCharge.betaEta b))

def surfaceEnergyRaw (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData) (fractional : U32) : ℚ :=
  (shapeDenominator fractional)^2 * ChartMoments.normDenominator * ChartAlgebra.energyWeight c mode 3 *
    (∑ time, scalarPowers b.eta time)^2

def energyRaw (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData) (fractional : U32) : ℚ :=
  ElementCharges.energyElements c mode b fractional + surfaceEnergyRaw c mode b fractional

/-- Four actual native accumulator fields, with no denominator or physical
claim attached until the complete producer constructs the finite sum. -/
structure Increment (momentum kinematic energy normal : ℚ) (before after : Accumulated) : Prop where
  momentum : (natDenote after.base.momentum : ℚ) = (natDenote before.base.momentum : ℚ) + momentum
  kinematic : (natDenote after.base.kinematic : ℚ) = (natDenote before.base.kinematic : ℚ) + kinematic
  energy : (natDenote after.base.energy : ℚ) = (natDenote before.base.energy : ℚ) + energy
  normal : (natDenote after.normal : ℚ) = (natDenote before.normal : ℚ) + normal

end
end Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Interface

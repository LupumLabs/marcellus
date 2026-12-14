import Navier.FreeSurfaceResponsePiecewiseChargeSource.ShapeReconstruction
import Navier.FreeSurfaceResponsePiecewiseChargeSource.MomentResults
import Navier.FreeSurface.PiecewiseCharge.ChartAlgebra

/-! Local graph invariants for the actual flux/charge helpers. The complete
producer constructs them from actual chart, factor, load and shape returns;
they are not runtime certificate inputs or final consumer premises.
-/

open Aeneas Aeneas.Std
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxInterface

open WordMeaning ReconstructionInterface
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true

noncomputable section

structure ModeMeaning (c : ChartAlgebra.Chart) (mode : Fin 3) (data : kernel.ModeData) : Prop where
  index : data.index.val = mode.val
  factors : ∀ i : Fin 14, (natDenote (entry data.factors i) : ℚ) = ChartAlgebra.factor c mode i
  weights : ∀ i : Fin 4, (natDenote (entry data.weights i) : ℚ) = ChartAlgebra.weight c mode i
  energy : ∀ i : Fin 4, (natDenote (entry data.energy_weights i) : ℚ) = ChartAlgebra.energyWeight c mode i
  restoring : (natDenote data.restoring : ℚ) = ChartAlgebra.Rnum c mode

structure BlockMeaning (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData)
    (fractional : U32) (block : kernel.BlockValues) (rawS rawT : Fin 2 → ℚ) : Prop where
  physical : b.physical = c.physical mode
  duration : b.duration = c.duration
  eta : ∀ t, timeRational block.eta t = shapeDenominator fractional * scalarPowers b.eta t
  normal : ∀ t, timeRational block.normal t = shapeDenominator fractional * affinePowers b.N t
  longitudinal : ∀ t, timeRational block.longitudinal t = shapeDenominator fractional * affinePowers rawS t
  transverse : ∀ t, timeRational block.transverse t = shapeDenominator fractional * affinePowers rawT t
  longitudinal_contact : ∀ side, b.S side = c.L mode * rawS side
  transverse_contact : ∀ side, b.gt side = c.k0 * rawT side

def blockFlux (b : BlockData) (component : Fin 4) : Fin 3 → Pieces :=
  ChartAlgebra.row4 b.alpha b.beta b.fluxA b.fluxB component

def elementTensor (field : Fin 3 → Pieces) (element : Fin 9) : TensorMoments.Index → ℚ :=
  fun index => (field index.1 element).coeff index.2.val

def elementSquare (field : Fin 3 → Pieces) (element : Fin 9) : ℚ :=
  width element * TensorMoments.signedMoment (elementTensor field element) (elementTensor field element)

def endpointField (field : Fin 3 → Pieces) : Fin 3 → Pieces :=
  fun time => if time = 0 then ∑ t, field t else 0

def endpointSquare (field : Fin 3 → Pieces) (element : Fin 9) : ℚ :=
  elementSquare (endpointField field) element

def momentumScale (c : ChartAlgebra.Chart) (fractional : U32) : ℚ :=
  shapeDenominator fractional ^ 2 * ChartAlgebra.A c ^ 2 * ChartMoments.normDenominator

def energyScale (fractional : U32) : ℚ :=
  shapeDenominator fractional ^ 2 * ChartMoments.normDenominator

structure MomentumStep (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData)
    (fractional : U32) (element : Fin 9) (component : Fin 4)
    (before after : kernel.Accumulated) : Prop where
  momentum : (natDenote after.momentum : ℚ) = (natDenote before.momentum : ℚ) +
    ChartAlgebra.weight c mode component * momentumScale c fractional * elementSquare (blockFlux b component) element
  kinematic : after.kinematic = before.kinematic
  energy : after.energy = before.energy

structure EnergyStep (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData)
    (fractional : U32) (element : Fin 9) (before after : kernel.Accumulated) : Prop where
  energy : (natDenote after.energy : ℚ) = (natDenote before.energy : ℚ) +
    energyScale fractional * ∑ i : Fin 3, ChartAlgebra.energyWeight c mode ⟨i.val,by omega⟩ *
      endpointSquare (ChartAlgebra.row3 b.W b.V b.rotation i) element
  momentum : after.momentum = before.momentum
  kinematic : after.kinematic = before.kinematic

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxInterface

import Navier.FreeSurfaceResponsePiecewiseChargeSource.WordMeaning
import Navier.FreeSurfaceResponse.ResidualWords
import Navier.FreeSurface.PiecewiseCharge.Charges

/-! Physical cell data from the actual original words. Temporal entries are
VALUES at 0, 1/3, 1. Rounded clocks and rounded stage loads have no role in
these derivatives, affine loads, exact moments, or endpoint reference energy.
-/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.OriginalWords

open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurface.PiecewiseCharge
open WordMeaning (natDenote)
open free_surface.response.piecewise_flow

set_option autoImplicit false
set_option warningAsError true

noncomputable section

abbrev CellWords := words.PiecewiseCellWordsV1
abbrev DualWords := charge.DualNodeWords

def wordRational (word : U64) : ℚ :=
  Navier.FreeSurfaceResponse.ResidualWords.rationalWord word.val

def frames (packet : CellWords) : Fin 3 → Array words.PiecewiseModeWords 3#usize :=
  ![packet.source,entry packet.stages ⟨0,by decide⟩,entry packet.stages ⟨1,by decide⟩]

def stateValues (packet : CellWords) (time : Fin 3) : StateValues where
  poloidal := fun mode phase coordinate =>
    wordRational (entry (entry (entry (frames packet time) mode).poloidal coordinate) phase)
  transverse := fun mode phase coordinate =>
    wordRational (entry (entry (entry (frames packet time) mode).transverse coordinate) phase)
  height := fun mode phase => wordRational (entry (entry (frames packet time) mode).height phase)

def dualValues (packet : DualWords) (time : Fin 3) : DualValues where
  poloidal := fun mode phase coordinate =>
    wordRational (entry (entry (entry (entry packet.values time) mode).poloidal coordinate) phase)
  transverse := fun mode phase coordinate =>
    wordRational (entry (entry (entry (entry packet.values time) mode).transverse coordinate) phase)

def cellData (packet : CellWords) (dual : DualWords) : CellData where
  parameters := fun index => wordRational (entry packet.«parameters» index)
  duration := wordRational packet.duration
  states := stateValues packet
  dual := dualValues dual
  endpointLoad := fun side mode component phase =>
    wordRational (entry (entry (entry (entry packet.endpoint_load side) mode) component) phase)

def quotient (value : charge.ExactChargeRatio) : ℚ :=
  (natDenote value.numerator : ℚ) / (natDenote value.denominator : ℚ)

/-- A successful producer must establish every denominator and all three
equalities from its actual original-word call, with no supplied flux or charge.
-/
def ChargesMeaning (packet : CellWords) (dual : DualWords) (output : charge.ExactCellCharge) : Prop :=
  0 < natDenote output.momentum.denominator ∧
  0 < natDenote output.kinematic.denominator ∧
  0 < natDenote output.endpoint_energy.denominator ∧
  quotient output.momentum = (cellData packet dual).I ∧
  quotient output.kinematic = (cellData packet dual).K ∧
  quotient output.endpoint_energy = (cellData packet dual).endpointEnergy

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.OriginalWords

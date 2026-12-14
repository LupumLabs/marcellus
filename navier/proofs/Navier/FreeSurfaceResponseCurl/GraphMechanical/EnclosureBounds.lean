import Navier.FreeSurfaceResponseCurl.GraphMechanical.EnclosureSpectrum
import Navier.FreeSurfaceResponseCurl.GraphMechanical.Spectrum

/-! Rational shifts applied to the exact radical centers before directed
rounding. The cubic area overestimates the physical graph area. -/

namespace Navier.FreeSurfaceResponseCurl.GraphMechanical

open GraphFlux (Radical)
open GraphFlux.ExactSpectrum (realRadical)

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def areaErrorQ (M : ℚ) : ℚ := 5 * M ^ 4 / 128

def slopeErrorQ (M : ℚ) : ℚ := 5 * M ^ 3 / 16

def hessianErrorQ (M : ℚ) : ℚ := 15 * M ^ 2 / 8

def energyError (o : Operands) : ℚ := capillaryWeight o * areaErrorQ o.stress.slopeCap

def rateError (o : Operands) : ℚ :=
  capillaryWeight o * slopeErrorQ o.stress.slopeCap * spectrumL1 (slopeRate o)

def windError (o : Operands) : ℚ := areaErrorQ o.stress.slopeCap * spectrumL1 (loadPower o)

def tractionError (o : Operands) : ℚ :=
  windError o + capillaryWeight o *
    (slopeErrorQ o.stress.slopeCap * spectrumL1 (laplacianFlux o) +
      hessianErrorQ o.stress.slopeCap * spectrumL1 (hessianFlux o))

def kinematicError (o : Operands) : ℚ :=
  capillaryWeight o *
    (slopeErrorQ o.stress.slopeCap * spectrumL1 (laplacianSlip o) +
      hessianErrorQ o.stress.slopeCap * spectrumL1 (hessianSlip o))

def intervalShifts (o : Operands) : Ledger (ℚ × ℚ) where
  gravityEnergy := (0, 0)
  capillaryEnergy := (-energyError o, 0)
  totalEnergy := (-energyError o, 0)
  gravityRate := (0, 0)
  capillaryRate := (-rateError o, rateError o)
  totalRate := (-rateError o, rateError o)
  windWork := (-windError o, windError o)
  tractionDefectWork := (-tractionError o, tractionError o)
  surfaceKinematicWork := (-kinematicError o, kinematicError o)
  dissipation := (0, 0)
  linearBulkWork := (0, 0)
  advectiveBulkWork := (0, 0)
  kineticSurfaceSlip := (0, 0)

def shiftedInterval (center : Radical) (shift : ℚ × ℚ) : ℝ × ℝ :=
  (realRadical center + (shift.1 : ℝ), realRadical center + (shift.2 : ℝ))

def physicalIntervals (o : Operands) : Ledger (ℝ × ℝ) :=
  (proxyMeans o).zipWith shiftedInterval (intervalShifts o)

def Encloses (interval : ℝ × ℝ) (value : ℝ) : Prop := interval.1 ≤ value ∧ value ≤ interval.2

end
end Navier.FreeSurfaceResponseCurl.GraphMechanical

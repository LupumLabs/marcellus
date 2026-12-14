import Navier.FreeSurfaceResponseCurl.GraphMechanical.SpectrumFields

/-! The exact proxy ledger uses the cubic area and its differentiated
slope and curvature. Volume work stays in the original kinetic ledger. -/

namespace Navier.FreeSurfaceResponseCurl.GraphMechanical

open GraphFlux (ExactSpectrum Radical)
open GraphFlux.ExactSpectrum (band rational realRadical)
open GraphKinetic (constantCoefficient)

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def gravityEnergySpectrum (o : Operands) : ExactSpectrum :=
  rational (gravityWeight o / 2) * band o.stress.height ^ 2

def capillaryEnergySpectrum (o : Operands) : ExactSpectrum :=
  rational (capillaryWeight o) * (areaSpectrum o.stress.slopeSquareSpectrum - 1)

def gravityRateSpectrum (o : Operands) : ExactSpectrum :=
  rational (gravityWeight o) * band o.stress.height * band o.heightRate

def capillaryRateSpectrum (o : Operands) : ExactSpectrum :=
  rational (capillaryWeight o) * (slopeFactorSpectrum o.stress.slopeSquareSpectrum * slopeRate o)

def curvaturePowerSpectrum (o : Operands) : ExactSpectrum :=
  -(rational (capillaryWeight o) * curvatureSpectrum o) * band o.heightRate

def surfaceKinematicSpectrum (o : Operands) : ExactSpectrum :=
  restoringSpectrum o * slipSpectrum o

def spectra (o : Operands) : Ledger ExactSpectrum where
  gravityEnergy := gravityEnergySpectrum o
  capillaryEnergy := capillaryEnergySpectrum o
  totalEnergy := o.spectra.energy + gravityEnergySpectrum o + capillaryEnergySpectrum o
  gravityRate := gravityRateSpectrum o
  capillaryRate := capillaryRateSpectrum o
  totalRate := o.spectra.rate + gravityRateSpectrum o + capillaryRateSpectrum o
  windWork := windSpectrum o
  tractionDefectWork := tractionDefectSpectrum o
  surfaceKinematicWork := surfaceKinematicSpectrum o
  dissipation := o.spectra.dissipation
  linearBulkWork := o.spectra.linearBulk
  advectiveBulkWork := o.spectra.advection
  kineticSurfaceSlip := o.spectra.slip

def proxyMeans (o : Operands) : Ledger Radical := (spectra o).map constantCoefficient

def realDC (a : ExactSpectrum) : ℝ := realRadical (constantCoefficient a)

theorem realDC_add (a b : ExactSpectrum) : realDC (a + b) = realDC a + realDC b :=
  map_add realRadical _ _

end
end Navier.FreeSurfaceResponseCurl.GraphMechanical

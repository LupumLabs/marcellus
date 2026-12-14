import Navier.FreeSurfaceResponseCurl.GraphMechanical.Spectrum
import Navier.FreeSurfaceResponseCurl.GraphKinetic.Report

/-! The native report reduces weighted opposite-frequency pairs. Its total
centers reuse the column contractions and the individual storage centers. -/

namespace Navier.FreeSurfaceResponseCurl.GraphMechanical

open GraphFlux (ExactSpectrum IntegerSpectrum Radical)
open GraphFlux.ExactSpectrum (band rational)
open GraphKinetic (ColumnSizes WeightedPair accumulatePairs accumulatePairs_eq spectraOfPairs)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

structure CenterPairs (α : Type) where
  kinetic : GraphKinetic.Ledger (List (WeightedPair α))
  gravityEnergy : List (WeightedPair α)
  capillaryEnergy : List (WeightedPair α)
  gravityRate : List (WeightedPair α)
  capillaryRate : List (WeightedPair α)
  windWork : List (WeightedPair α)
  tractionDefectWork : List (WeightedPair α)
  surfaceKinematicWork : List (WeightedPair α)

def CenterPairs.rows {α : Type} (pairs : CenterPairs α) : Ledger (List (WeightedPair α)) where
  gravityEnergy := pairs.gravityEnergy
  capillaryEnergy := pairs.capillaryEnergy
  totalEnergy := (pairs.kinetic.energy ++ pairs.gravityEnergy) ++ pairs.capillaryEnergy
  gravityRate := pairs.gravityRate
  capillaryRate := pairs.capillaryRate
  totalRate := (pairs.kinetic.rate ++ pairs.gravityRate) ++ pairs.capillaryRate
  windWork := pairs.windWork
  tractionDefectWork := pairs.tractionDefectWork
  surfaceKinematicWork := pairs.surfaceKinematicWork
  dissipation := pairs.kinetic.dissipation
  linearBulkWork := pairs.kinetic.linearBulk
  advectiveBulkWork := pairs.kinetic.advection
  kineticSurfaceSlip := pairs.kinetic.slip

/-- One Cartesian component of the force defect computed before reduction.
Pressure, viscous traction and restoring stress use the same graph normal. -/
def tractionComponent (o : Operands) (i : Fin 3) : ExactSpectrum :=
  let r := o.stress.volume.chart
  let n := o.stress.normalSpectrum
  let b := o.stress.stressSpectrum r
  let p := GraphStress.pressureSpectrum o.stress.parameters o.stress.poloidal o.stress.poloidalRate r
  (∑ j, b i j * n j) - p * n i + restoringSpectrum o * n i -
    areaSpectrum o.stress.slopeSquareSpectrum * o.stress.appliedSpectrum i

def referencePairs (o : Operands) (sizes : ColumnSizes) : CenterPairs ExactSpectrum :=
  let η := band o.stress.height
  let e := band o.heightRate
  let q := o.stress.slopeSquareSpectrum
  let A := areaSpectrum q
  { kinetic := o.referencePairs sizes
    gravityEnergy := [⟨gravityWeight o / 2, η, η⟩]
    capillaryEnergy := [⟨capillaryWeight o, A - 1, 1⟩]
    gravityRate := [⟨gravityWeight o, η, e⟩]
    capillaryRate := [⟨capillaryWeight o, slopeFactorSpectrum q, slopeRate o⟩]
    windWork := [⟨1, loadPower o, A⟩]
    tractionDefectWork := List.ofFn fun i : Fin 3 => ⟨1, topVelocitySpectrum o i, tractionComponent o i⟩
    surfaceKinematicWork := [⟨1, restoringSpectrum o, slipSpectrum o⟩] }

abbrev NativePairs := CenterPairs IntegerSpectrum

structure NativePairs.Matches (native : NativePairs) (reference : CenterPairs ExactSpectrum) : Prop where
  kinetic : GraphKinetic.Ledger.Rel (List.Forall₂ WeightedPair.Matches) native.kinetic reference.kinetic
  gravityEnergy : List.Forall₂ WeightedPair.Matches native.gravityEnergy reference.gravityEnergy
  capillaryEnergy : List.Forall₂ WeightedPair.Matches native.capillaryEnergy reference.capillaryEnergy
  gravityRate : List.Forall₂ WeightedPair.Matches native.gravityRate reference.gravityRate
  capillaryRate : List.Forall₂ WeightedPair.Matches native.capillaryRate reference.capillaryRate
  windWork : List.Forall₂ WeightedPair.Matches native.windWork reference.windWork
  tractionDefectWork : List.Forall₂ WeightedPair.Matches native.tractionDefectWork reference.tractionDefectWork
  surfaceKinematicWork : List.Forall₂ WeightedPair.Matches native.surfaceKinematicWork reference.surfaceKinematicWork

theorem NativePairs.Matches.rows {native : NativePairs} {reference : CenterPairs ExactSpectrum}
    (checked : native.Matches reference) :
    Ledger.Rel (List.Forall₂ WeightedPair.Matches) native.rows reference.rows where
  gravityEnergy := checked.gravityEnergy
  capillaryEnergy := checked.capillaryEnergy
  totalEnergy := List.rel_append (List.rel_append checked.kinetic.energy checked.gravityEnergy) checked.capillaryEnergy
  gravityRate := checked.gravityRate
  capillaryRate := checked.capillaryRate
  totalRate := List.rel_append (List.rel_append checked.kinetic.rate checked.gravityRate) checked.capillaryRate
  windWork := checked.windWork
  tractionDefectWork := checked.tractionDefectWork
  surfaceKinematicWork := checked.surfaceKinematicWork
  dissipation := checked.kinetic.dissipation
  linearBulkWork := checked.kinetic.linearBulk
  advectiveBulkWork := checked.kinetic.advection
  kineticSurfaceSlip := checked.kinetic.slip

def NativePairs.means (native : NativePairs) : Ledger Radical := native.rows.map accumulatePairs

private theorem spectraOfPairs_append (a b : List (WeightedPair ExactSpectrum)) :
    spectraOfPairs (a ++ b) = spectraOfPairs a + spectraOfPairs b := by
  simp [spectraOfPairs]

private theorem spectraOfPairs_gravityEnergy (o : Operands) (sizes : ColumnSizes) :
    spectraOfPairs (referencePairs o sizes).gravityEnergy = gravityEnergySpectrum o := by
  simp [referencePairs, spectraOfPairs, WeightedPair.spectrum, gravityEnergySpectrum, pow_two, mul_assoc]

private theorem spectraOfPairs_capillaryEnergy (o : Operands) (sizes : ColumnSizes) :
    spectraOfPairs (referencePairs o sizes).capillaryEnergy = capillaryEnergySpectrum o := by
  simp [referencePairs, spectraOfPairs, WeightedPair.spectrum, capillaryEnergySpectrum]

private theorem spectraOfPairs_gravityRate (o : Operands) (sizes : ColumnSizes) :
    spectraOfPairs (referencePairs o sizes).gravityRate = gravityRateSpectrum o := by
  simp [referencePairs, spectraOfPairs, WeightedPair.spectrum, gravityRateSpectrum]

private theorem spectraOfPairs_capillaryRate (o : Operands) (sizes : ColumnSizes) :
    spectraOfPairs (referencePairs o sizes).capillaryRate = capillaryRateSpectrum o := by
  simp [referencePairs, spectraOfPairs, WeightedPair.spectrum, capillaryRateSpectrum, mul_assoc]

private theorem spectraOfPairs_traction (o : Operands) (sizes : ColumnSizes) :
    spectraOfPairs (referencePairs o sizes).tractionDefectWork = tractionDefectSpectrum o := by
  simp only [referencePairs, spectraOfPairs, List.map_ofFn, List.sum_ofFn, Function.comp_def,
    WeightedPair.spectrum, map_one, one_mul, tractionDefectSpectrum, tractionComponent]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem referenceRows_spectra (o : Operands) (sizes : ColumnSizes) (covered : sizes.Covers o) :
    (referencePairs o sizes).rows.map spectraOfPairs = spectra o := by
  have kinetic := o.referencePairs_spectra sizes covered
  have energy : spectraOfPairs (o.referencePairs sizes).energy = o.spectra.energy :=
    congrArg GraphKinetic.Ledger.energy kinetic
  have rate : spectraOfPairs (o.referencePairs sizes).rate = o.spectra.rate :=
    congrArg GraphKinetic.Ledger.rate kinetic
  apply Ledger.ext
  · exact spectraOfPairs_gravityEnergy o sizes
  · exact spectraOfPairs_capillaryEnergy o sizes
  · change spectraOfPairs (((o.referencePairs sizes).energy ++ (referencePairs o sizes).gravityEnergy)
        ++ (referencePairs o sizes).capillaryEnergy) =
      o.spectra.energy + gravityEnergySpectrum o + capillaryEnergySpectrum o
    simp only [spectraOfPairs_append, energy, spectraOfPairs_gravityEnergy o sizes, spectraOfPairs_capillaryEnergy o sizes]
  · exact spectraOfPairs_gravityRate o sizes
  · exact spectraOfPairs_capillaryRate o sizes
  · change spectraOfPairs (((o.referencePairs sizes).rate ++ (referencePairs o sizes).gravityRate)
        ++ (referencePairs o sizes).capillaryRate) =
      o.spectra.rate + gravityRateSpectrum o + capillaryRateSpectrum o
    simp only [spectraOfPairs_append, rate, spectraOfPairs_gravityRate o sizes, spectraOfPairs_capillaryRate o sizes]
  · simp [Ledger.map, CenterPairs.rows, referencePairs, spectraOfPairs, WeightedPair.spectrum,
      spectra, windSpectrum, mul_comm]
  · exact spectraOfPairs_traction o sizes
  · simp [Ledger.map, CenterPairs.rows, referencePairs, spectraOfPairs, WeightedPair.spectrum,
      spectra, surfaceKinematicSpectrum]
  · exact congrArg GraphKinetic.Ledger.dissipation kinetic
  · exact congrArg GraphKinetic.Ledger.linearBulk kinetic
  · exact congrArg GraphKinetic.Ledger.advection kinetic
  · exact congrArg GraphKinetic.Ledger.slip kinetic

/-- The centers are obtained from the coefficient and support checks of
the native factors, including all raw depth integrand coefficients. -/
theorem nativeMeans_eq (o : Operands) (sizes : ColumnSizes) (native : NativePairs)
    (covered : sizes.Covers o) (checked : native.Matches (referencePairs o sizes)) :
    native.means = proxyMeans o := by
  have rows := checked.rows
  unfold proxyMeans
  rw [← referenceRows_spectra o sizes covered]
  apply Ledger.ext
  · exact accumulatePairs_eq rows.gravityEnergy
  · exact accumulatePairs_eq rows.capillaryEnergy
  · exact accumulatePairs_eq rows.totalEnergy
  · exact accumulatePairs_eq rows.gravityRate
  · exact accumulatePairs_eq rows.capillaryRate
  · exact accumulatePairs_eq rows.totalRate
  · exact accumulatePairs_eq rows.windWork
  · exact accumulatePairs_eq rows.tractionDefectWork
  · exact accumulatePairs_eq rows.surfaceKinematicWork
  · exact accumulatePairs_eq rows.dissipation
  · exact accumulatePairs_eq rows.linearBulkWork
  · exact accumulatePairs_eq rows.advectiveBulkWork
  · exact accumulatePairs_eq rows.kineticSurfaceSlip

end
end Navier.FreeSurfaceResponseCurl.GraphMechanical

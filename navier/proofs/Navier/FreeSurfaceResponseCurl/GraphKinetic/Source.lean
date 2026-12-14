import Navier.FreeSurfaceResponseCurl.GraphKinetic.SourceBoundary
import Navier.FreeSurfaceResponseCurl.GraphKinetic.Spectrum

/-! The original receipt supplies the motion and power in the signed kinetic
balance. Geometric flux and the stored graph rate enter independently. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseCurl.GraphKinetic

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters)
open GraphFlux.ExactSpectrum (phases realRadical)

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- Kinetic energy of the candidate reconstructed from the original method
and stages, with local time measured in seconds. -/
def storedKineticEnergy (receipt : Receipt) (admitted : AdmittedParameters receipt) (t : ℝ) : ℝ :=
  kineticEnergy (sourceOperands receipt admitted).p (storedVelocity receipt admitted t)
    (storedGraph receipt admitted t)

theorem storedKineticEnergy_end (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (durationPositive : PositiveWord receipt.duration.bits.val) :
    storedKineticEnergy receipt admitted (duration receipt) = (sourceOperands receipt admitted).physicalLedger.energy := by
  have dt : duration receipt ≠ 0 := by
    rw [duration_original]
    exact (wordValue_positive _ durationPositive).ne'
  rw [storedKineticEnergy, storedVelocity_end receipt admitted dt, storedGraph_end receipt admitted dt]
  rfl

/-- The exact signed rate is the terminal-side derivative of the moving-column
kinetic energy of the original BE or Radau candidate, in seconds. -/
theorem source_kineticEnergy_endLeft (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (durationPositive : PositiveWord receipt.duration.bits.val) :
    let dt := wordValue receipt.duration.bits.val
    let o := sourceOperands receipt admitted
    HasDerivWithinAt (storedKineticEnergy receipt admitted)
      (realRadical (constantCoefficient o.spectra.rate)) (Set.Icc 0 dt) dt := by
  dsimp only
  rw [← duration_original]
  have dt : duration receipt ≠ 0 := by
    rw [duration_original]
    exact (wordValue_positive _ durationPositive).ne'
  let o := sourceOperands receipt admitted
  have derivative := kineticEnergy_hasDerivAt o.p
    (storedVelocity receipt admitted) (storedGraph receipt admitted) (duration receipt)
    o.velocityRate o.graphRate (storedVelocity_smooth receipt admitted)
    (storedGraph_smooth receipt admitted) (storedVelocity_derivative receipt admitted dt)
    (storedGraph_derivative receipt admitted dt)
  rw [storedVelocity_end receipt admitted dt, storedGraph_end receipt admitted dt] at derivative
  have rate := congrArg Ledger.rate o.spectra_mean
  change realRadical (constantCoefficient o.spectra.rate) =
    kineticRate o.p o.velocity o.velocityRate o.graph o.graphRate at rate
  rw [show realRadical (constantCoefficient (sourceOperands receipt admitted).spectra.rate) =
    kineticRate o.p o.velocity o.velocityRate o.graph o.graphRate from rate]
  exact derivative.hasDerivWithinAt

/-- The independently formed volume-advection DC equals the outgoing
kinetic-energy flux DC on the moving graph. -/
theorem source_advection_eq_top_energy_flux (receipt : Receipt) (admitted : AdmittedParameters receipt) :
    let o := sourceOperands receipt admitted
    constantCoefficient o.spectra.advection = constantCoefficient (o.topEnergy * o.stress.volume.full) := by
  dsimp only
  let o := sourceOperands receipt admitted
  let w := Projection.realProfiles o.stress.poloidal
  let b := Projection.realProfiles o.stress.transverse
  let a := fun m => phases (o.stress.height m)
  have contact := congrArg Ledger.advection o.spectra_mean
  change realRadical (constantCoefficient o.spectra.advection) = advectiveBulk o.p o.velocity o.graph at contact
  apply GraphFlux.ExactSpectrum.realRadical_injective
  rw [contact, o.mean_topFluxEnergy]
  exact advectiveBulk_eq_top_flux o.p (Transport.physicalVelocity_smooth o.p w b)
    (GraphFlux.physicalHeight_smooth o.p a) (Transport.physicalVelocity_periodic o.p w b)
    (Transport.physicalHeight_periodic o.p a) (Transport.physicalVelocity_divergence_zero o.p w b)
    (fun x => sourceOperands_noSlip receipt admitted x 2)

theorem source_ledger_balance (receipt : Receipt) (admitted : AdmittedParameters receipt) :
    let a := (sourceOperands receipt admitted).physicalLedger
    a.rate + a.dissipation = a.pressureWork + a.viscousWork + a.linearBulk + a.advection + a.slip := by
  let o := sourceOperands receipt admitted
  exact physical_ledger_balance o.p
    (Projection.realProfiles o.stress.poloidal) (Projection.realProfiles o.stress.transverse)
    o.velocityRate o.pressure (fun m => phases (o.stress.height m)) o.graphRate
    (fun i => (o.velocityRate_smooth i).continuous) o.pressure_smooth o.graphRate_continuous
    o.pressure_periodic (sourceOperands_noSlip receipt admitted)

theorem source_spectra_balance (receipt : Receipt) (admitted : AdmittedParameters receipt) :
    let a := (sourceOperands receipt admitted).spectra.map constantCoefficient
    a.rate + a.dissipation = a.pressureWork + a.viscousWork + a.linearBulk + a.advection + a.slip := by
  dsimp only
  let o := sourceOperands receipt admitted
  apply GraphFlux.ExactSpectrum.realRadical_injective
  simp only [map_add]
  change (o.spectra.map (fun a => realRadical (constantCoefficient a))).rate +
      (o.spectra.map (fun a => realRadical (constantCoefficient a))).dissipation =
    (o.spectra.map (fun a => realRadical (constantCoefficient a))).pressureWork +
      (o.spectra.map (fun a => realRadical (constantCoefficient a))).viscousWork +
      (o.spectra.map (fun a => realRadical (constantCoefficient a))).linearBulk +
      (o.spectra.map (fun a => realRadical (constantCoefficient a))).advection +
      (o.spectra.map (fun a => realRadical (constantCoefficient a))).slip
  rw [o.spectra_mean]
  exact source_ledger_balance receipt admitted

end
end Navier.FreeSurfaceResponseCurl.GraphKinetic

import Navier.FreeSurfaceResponseCurl.GraphMechanical.SpectrumMean

/-! The original BE or Radau trajectory determines the mechanical storage
and its end-left derivative in physical seconds. -/

namespace Navier.FreeSurfaceResponseCurl.GraphMechanical

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceHorizontalRealization
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters)
open GraphFlux.ExactSpectrum (realRadical_injective)
open GraphKinetic (constantCoefficient)

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def storedEnergy (model : SurfaceModel) (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (t : ℝ) : ℝ :=
  let o := sourceOperands receipt admitted
  let eta := GraphKinetic.storedGraph receipt admitted t
  GraphKinetic.storedKineticEnergy receipt admitted t + gravitationalEnergy o.p eta +
    capillaryEnergy model o.p eta

theorem source_energy_end (model : SurfaceModel) (receipt : Receipt)
    (admitted : AdmittedParameters receipt) (durationPositive : PositiveWord receipt.duration.bits.val) :
    storedEnergy model receipt admitted (wordValue receipt.duration.bits.val) =
      (physicalLedger model (sourceOperands receipt admitted)).totalEnergy := by
  rw [← GraphKinetic.duration_original]
  have nonzero : GraphKinetic.duration receipt ≠ 0 := by
    rw [GraphKinetic.duration_original]
    exact (wordValue_positive _ durationPositive).ne'
  rw [storedEnergy, GraphKinetic.storedGraph_end receipt admitted nonzero,
    GraphKinetic.storedKineticEnergy_end receipt admitted durationPositive]
  rfl

/-- The true ledger specializes this result to `.exact`. The polynomial
ledger differentiates the same stored graph and velocity. -/
theorem source_energy_endLeft (model : SurfaceModel) (receipt : Receipt)
    (admitted : AdmittedParameters receipt) (durationPositive : PositiveWord receipt.duration.bits.val) :
    let dt := wordValue receipt.duration.bits.val
    let o := sourceOperands receipt admitted
    HasDerivWithinAt (storedEnergy model receipt admitted)
      (physicalLedger model o).totalRate (Set.Icc 0 dt) dt := by
  dsimp only
  rw [← GraphKinetic.duration_original]
  let dt := GraphKinetic.duration receipt
  let o := sourceOperands receipt admitted
  have nonzero : dt ≠ 0 := by
    rw [show dt = wordValue receipt.duration.bits.val from GraphKinetic.duration_original receipt]
    exact (wordValue_positive _ durationPositive).ne'
  have kg := GraphKinetic.kineticEnergy_hasDerivAt o.p (GraphKinetic.storedVelocity receipt admitted)
    (GraphKinetic.storedGraph receipt admitted) dt o.velocityRate o.graphRate
    (GraphKinetic.storedVelocity_smooth receipt admitted)
    (GraphKinetic.storedGraph_smooth receipt admitted)
    (GraphKinetic.storedVelocity_derivative receipt admitted nonzero)
    (GraphKinetic.storedGraph_derivative receipt admitted nonzero)
  have pg := potentialEnergy_hasDerivAt model o.p (GraphKinetic.storedGraph receipt admitted)
    dt o.graphRate (GraphKinetic.storedGraph_smooth receipt admitted)
    (GraphKinetic.storedGraph_derivative receipt admitted nonzero)
  have atEnd := GraphKinetic.storedGraph_end receipt admitted nonzero
  have vEnd := GraphKinetic.storedVelocity_end receipt admitted nonzero
  have d := (kg.fun_add pg).hasDerivWithinAt (s := Set.Icc 0 dt)
  change HasDerivWithinAt _ _ _ (GraphKinetic.duration receipt) at d
  rw [atEnd, vEnd] at d
  unfold storedEnergy GraphKinetic.storedKineticEnergy physicalLedger GraphKinetic.Operands.physicalLedger
  dsimp only
  simpa only [add_assoc] using! d

theorem source_capillaryPower_eq_curvature (model : SurfaceModel) (receipt : Receipt)
    (admitted : AdmittedParameters receipt) :
    let o := sourceOperands receipt admitted
    (physicalLedger model o).capillaryRate =
      normalizedMean o.p (fun x => -(o.p.physical.1.surfaceTension *
        model.curvature (o.stress.slope x) (o.stress.hessian x)) * o.graphRate x) := by
  let o := sourceOperands receipt admitted
  exact capillaryPower_eq_curvature model o.p (graph_smooth o) (graphRate_smooth o)
    (graph_periodic o) (graphRate_periodic o)

theorem source_mechanical_balance (model : SurfaceModel) (receipt : Receipt)
    (admitted : AdmittedParameters receipt) :
    (physicalLedger model (sourceOperands receipt admitted)).Balanced := by
  let o := sourceOperands receipt admitted
  let k := o.physicalLedger
  let a := physicalLedger model o
  have kinetic := GraphKinetic.source_ledger_balance receipt admitted
  change k.rate + k.dissipation =
    k.pressureWork + k.viscousWork + k.linearBulk + k.advection + k.slip at kinetic
  have surface := waterWork_add_surfacePower model o.p (velocity_smooth o)
    o.pressure_smooth.continuous (graph_smooth o) (graphRate_smooth o)
    (fun i => (applied_smooth o i).continuous) (graph_periodic o) (graphRate_periodic o)
  change k.pressureWork + k.viscousWork + a.gravityRate + a.capillaryRate =
    a.windWork + a.tractionDefectWork + a.surfaceKinematicWork at surface
  change k.rate + a.gravityRate + a.capillaryRate + k.dissipation =
    a.windWork + a.tractionDefectWork + a.surfaceKinematicWork + k.linearBulk + k.advection + k.slip
  linarith only [kinetic, surface]

/-- Periodic capillary cancellation and the signed mechanical balance hold
in exact radical arithmetic for the Fourier proxy. -/
theorem source_proxy_balance (receipt : Receipt) (admitted : AdmittedParameters receipt) :
    (proxyMeans (sourceOperands receipt admitted)).Balanced := by
  unfold Ledger.Balanced
  apply realRadical_injective
  simp only [map_add]
  change ((spectra (sourceOperands receipt admitted)).map realDC).Balanced
  rw [spectra_mean]
  exact source_mechanical_balance .polynomial receipt admitted

/-- Zero mean normal volume flux follows from the same incompressible
stored velocity and its impermeable bed contact. -/
theorem source_volumeFlux_dc_zero (receipt : Receipt) (admitted : AdmittedParameters receipt) :
    constantCoefficient (sourceOperands receipt admitted).stress.volume.full = 0 := by
  let o := sourceOperands receipt admitted
  let w := Projection.realProfiles o.stress.poloidal
  let b := Projection.realProfiles o.stress.transverse
  apply realRadical_injective
  rw [map_zero]
  change realDC o.stress.volume.full = 0
  rw [mean_of_value o o.value_full]
  exact GraphKinetic.volumeFlux_mean_zero o.p (velocity_smooth o) (graph_smooth o)
    (Transport.physicalVelocity_periodic o.p w b) (graph_periodic o)
    (Transport.physicalVelocity_divergence_zero o.p w b)
    (fun x => GraphKinetic.sourceOperands_noSlip receipt admitted x 2)

end
end Navier.FreeSurfaceResponseCurl.GraphMechanical

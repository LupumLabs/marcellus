import Navier.FreeSurfaceResponseCurl.ProjectedKineticPower.Projection
import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.GeometryContact

/-! Moving-boundary power and positive Cartesian advection at a frozen graph. -/

namespace Navier.FreeSurfaceResponseCurl.ProjectedKineticPower

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open GraphFlux (graphFlux)
open GraphKinetic (advectiveBulk advectiveBulk_eq_top_flux kineticDensity movingBoundaryPower
  PeriodicVelocity value_continuous kineticDensity_smooth graphFlux_continuous)
open ReciprocalGraph (Coordinates PhaseIndex Trace rowMap heightPhases IsGraphTrace surface)
open Stretching (cartesianGradient)
open Transport (SlabVelocity SmoothVelocity)
open scoped BigOperators ContDiff

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable {ι : Type} [Fintype ι]

/-- The boundary term in the Reynolds derivative from LawRate, minus the
positive-sign Cartesian advection term from Law, is the omitted pairing. -/
theorem projected_boundary_gap (p : Parameters) (band : Band ι)
    {u : SlabVelocity} {eta : Horizontal → ℝ} (hu : SmoothVelocity u) (heta : ContDiff ℝ ∞ eta)
    (periodicU : PeriodicVelocity p u)
    (periodicEta : ∀ x j, eta (x + p.period • Pi.single j 1) = eta x)
    (divergence : ∀ z x, ∑ j, cartesianGradient u z x j j = 0)
    (bed : ∀ x, u (-p.physical.1.depth) x 2 = 0) :
    let q := graphFlux u eta
    let kappa := fun x => kineticDensity p.physical.1.density u (eta x) x
    let e := projectField p band q
    movingBoundaryPower p u eta e - advectiveBulk p u eta =
        -meanProduct p (omitted p band kappa) (omitted p band q) ∧
    |movingBoundaryPower p u eta e - advectiveBulk p u eta| ≤
        rms p (omitted p band kappa) * rms p (omitted p band q) := by
  dsimp only
  have kappaContinuous := value_continuous (kineticDensity_smooth hu p.physical.1.density).continuous heta.continuous
  have qContinuous := graphFlux_continuous heta fun i => (hu i).continuous
  have identity : movingBoundaryPower p u eta (projectField p band (graphFlux u eta)) - advectiveBulk p u eta =
      -meanProduct p (omitted p band (fun x => kineticDensity p.physical.1.density u (eta x) x))
        (omitted p band (graphFlux u eta)) := by
    rw [advectiveBulk_eq_top_flux p hu heta periodicU periodicEta divergence bed, movingBoundaryPower]
    exact projected_pair_gap p band kappaContinuous qContinuous
  refine ⟨identity, ?_⟩
  rw [identity, abs_neg]
  exact abs_meanProduct_le p (omitted_continuous p band kappaContinuous) (omitted_continuous p band qContinuous)

/-- For a matched weak trace the reconstructed output supplies exactly the
projected height rate of the same velocity at the same graph. -/
theorem matched_trace_boundary_gap {ν : Type} [Fintype ν] [DecidableEq ν]
    (p : Parameters) (band : Band ι) (trace : Trace ν (PhaseIndex ι))
    {eta : Horizontal → ℝ} (u : Coordinates ν → SlabVelocity) (a : Coordinates ν)
    (matched : IsGraphTrace p band trace eta u) (hu : SmoothVelocity (u a)) (heta : ContDiff ℝ ∞ eta)
    (periodicU : PeriodicVelocity p (u a))
    (periodicEta : ∀ x j, eta (x + p.period • Pi.single j 1) = eta x)
    (divergence : ∀ z x, ∑ j, cartesianGradient (u a) z x j j = 0)
    (bed : ∀ x, u a (-p.physical.1.depth) x 2 = 0) :
    let q := graphFlux (u a) eta
    let kappa := fun x => kineticDensity p.physical.1.density (u a) (eta x) x
    let e := surface p band (heightPhases (rowMap trace.matrix a))
    movingBoundaryPower p (u a) eta e - advectiveBulk p (u a) eta =
        -meanProduct p (omitted p band kappa) (omitted p band q) ∧
    |movingBoundaryPower p (u a) eta e - advectiveBulk p (u a) eta| ≤
        rms p (omitted p band kappa) * rms p (omitted p band q) := by
  dsimp only
  rw [matched a]
  exact projected_boundary_gap p band hu heta periodicU periodicEta divergence bed

end
end Navier.FreeSurfaceResponseCurl.ProjectedKineticPower

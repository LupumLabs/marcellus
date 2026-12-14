import Navier.FreeSurfaceResponse.CatalogueObservation.Rounding
import Navier.FreeSurfaceResponse.CatalogueObservation.Temporal
import Navier.FreeSurfaceResponse.CatalogueObservation.TimeWord

/-! Finite-catalogue, whole-torus slope and vertical-normal observation bounds.
The selected-source lane supplies exact original-word temporal coefficients
and outward Q64 comparisons to this analytic consumer. -/

namespace Navier.FreeSurfaceResponse.CatalogueObservation

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- Public finite-catalogue contract on one full normalized torus. -/
theorem catalogue_contract (k0 : ℝ) (mask : Mask) (a : Coefficients) :
    energy k0 a = energy k0 (retain mask a) + energy k0 (omitted mask a) ∧
      (invRoot (energy k0 a) ≤ meanNz k0 a ∧ meanNz k0 a ≤ 1) ∧
      (invRoot (energy k0 (retain mask a)) ≤ meanNz k0 (retain mask a) ∧ meanNz k0 (retain mask a) ≤ 1) ∧
      |meanNz k0 a - meanNz k0 (retain mask a)| ≤ min 1 (Real.sqrt (energy k0 (omitted mask a))) :=
  ⟨energy_partition k0 mask a,meanNz_bounds k0 a,meanNz_bounds k0 (retain mask a),meanNz_retention k0 mask a⟩

end
end Navier.FreeSurfaceResponse.CatalogueObservation

import Navier.FreeSurfaceResponseCurl.Stretching.Kinematics
import Navier.FreeSurfaceResponseCurl.Stretching.Triad

/-! Exact periodic-area averaging of the vertical advective flux of Cartesian
enstrophy in the three-wave response catalogue. -/

namespace Navier.FreeSurfaceResponseCurl.Transport

open Navier.FreeSurfaceResponse Navier.Semantics Stretching
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

/-- The cubic coefficient before the phase normalization and the factor of
one half in enstrophy. The fold includes all six assignments, even though the
two curl operands are equal. -/
def fluxFold {R : Type*} [CommRing R] (vertical : Fin 3 → Fin 2 → R)
    (curl : Fin 3 → Fin 3 → Fin 2 → R) : R :=
  ∑ i, triadFold vertical (fun mode => curl mode i) (fun mode => curl mode i)

theorem fluxFold_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (vertical : Fin 3 → Fin 2 → R) (curl : Fin 3 → Fin 3 → Fin 2 → R) :
    f (fluxFold vertical curl) =
      fluxFold (fun m ph => f (vertical m ph)) (fun m i ph => f (curl m i ph)) := by
  simp only [fluxFold, map_sum, triadFold_map]

noncomputable section

theorem normalizedMean_modal_flux (p : Parameters) (vertical : Fin 3 → PhaseVector)
    (curl : Fin 3 → Fin 3 → PhaseVector) :
    normalizedMean p (fun x => physicalHeight p vertical x *
      ((∑ i, (physicalHeight p (fun mode => curl mode i) x) ^ 2) / 2)) =
      (Real.sqrt 2 / 2) * (fluxFold (fun m ph => vertical m ph) (fun m i ph => curl m i ph) / 2) := by
  let term (i : Fin 3) (x : Horizontal) := physicalHeight p vertical x *
    physicalHeight p (fun mode => curl mode i) x * physicalHeight p (fun mode => curl mode i) x
  have distribute : (fun x => physicalHeight p vertical x *
      ((∑ i, (physicalHeight p (fun mode => curl mode i) x) ^ 2) / 2)) =
      fun x => ∑ i, (1 / 2 : ℝ) * term i x := by
    funext x
    rw [div_eq_mul_inv, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [term]
    ring
  have continuous (i : Fin 3) : Continuous (term i) :=
    ((physicalHeight_continuous _ _).mul (physicalHeight_continuous _ _)).mul
      (physicalHeight_continuous _ _)
  have average (i : Fin 3) : normalizedMean p (fun x => (1 / 2 : ℝ) * term i x) =
      (1 / 2 : ℝ) * normalizedMean p (term i) := by
    unfold normalizedMean
    exact patchMean_smul _ _
  rw [distribute, normalizedMean_sum p (fun i x => (1 / 2 : ℝ) * term i x)
    (fun i => continuous_const.mul (continuous i))]
  simp only [average, term, physicalHeight_product_three_mean, ← Finset.mul_sum, fluxFold]
  ring

/-- The vertical component and the three Cartesian curl components use the
same physical horizontal phases at any reference depth. -/
theorem physicalAreaFlux_eq (p : Parameters) (w b : DepthPolynomials) (r : ℝ) :
    let z := p.physical.1.depth * r - p.physical.1.depth
    normalizedMean p (fun x => physicalVelocity p w b z x 2 *
      ((∑ i, (cartesianCurl (physicalVelocity p w b) z x i) ^ 2) / 2)) =
      (Real.sqrt 2 / 2) * (fluxFold (fun m ph => evaluateDepth w m r ph)
        (fun m i ph => depthCoefficient p w b r m i ph) / 2) := by
  intro z
  have vertical (x : Horizontal) : physicalVelocity p w b z x 2 =
      physicalHeight p (fun m => evaluateDepth w m r) x := by
    change physicalHeight p (fun m => evaluateDepth w m (depthCoordinate p z)) x = _
    rw [depthCoordinate_at]
  simp only [vertical, cartesianCurl_eq, z, depthCoordinate_at]
  exact normalizedMean_modal_flux p _ _

end
end Navier.FreeSurfaceResponseCurl.Transport

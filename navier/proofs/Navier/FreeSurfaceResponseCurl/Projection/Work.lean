import Navier.FreeSurfaceResponseCurl.Projection.Source

/-! Kinetic work against the source velocity on the periodic reference slab. -/

namespace Navier.FreeSurfaceResponseCurl.Projection

open Navier.FreeSurfaceResponse Navier.Semantics Transport
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters capturedRows originalParameters)
open Transport.Source (Endpoint endpointVelocity endpointVelocity_eq poloidal_row_bed)
open FreeSurfaceHorizontalRealization Stretching
open scoped BigOperators ContDiff

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def kineticDensity (v : SlabVelocity) (z : ℝ) (x : Horizontal) : ℝ :=
  (∑ i, v z x i ^ 2) / 2

private def kineticFluxComponent (v : SlabVelocity) (j : Fin 3) : SlabScalar :=
  fun z x => v z x j * kineticDensity v z x

/-- Upward flux of kinetic energy per unit mass through a horizontal plane. -/
def kineticAreaFlux (p : Parameters) (v : SlabVelocity) (z : ℝ) : ℝ :=
  normalizedMean p (kineticFluxComponent v 2 z)

private theorem kineticDensity_smooth {v : SlabVelocity} (smooth : SmoothVelocity v) :
    ContDiff ℝ ∞ (packed (kineticDensity v)) := by
  change ContDiff ℝ ∞ (fun q : SlabPoint => (∑ i, (packed (fun z x => v z x i) q) ^ 2) / 2)
  exact (ContDiff.sum (fun i _ => (smooth i).pow 2)).div_const 2

private theorem kineticDensity_derivative {v : SlabVelocity} (smooth : SmoothVelocity v)
    (j : Fin 3) (z : ℝ) (x : Horizontal) :
    derivative (kineticDensity v) j z x = ∑ i, v z x i * cartesianGradient v z x i j := by
  let q := position z x
  let f (i : Fin 3) := packed (fun z x => v z x i)
  have squared (i : Fin 3) : HasDerivAt (fun t : ℝ => (f i (q + t • axisVector j)) ^ 2)
      (2 * f i q * coordinateDerivative (f i) j q) 0 := by
    simpa [f] using (coordinateDerivative_hasDerivAt ((smooth i).differentiable (by simp)) j q).fun_pow 2
  have sum := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => squared i)).div_const 2
  have original := coordinateDerivative_hasDerivAt ((kineticDensity_smooth smooth).differentiable (by simp)) j q
  have unique := original.unique sum
  change derivative (kineticDensity v) j z x = _ at unique
  rw [unique, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gradient_eq_derivative _ _ _ _ _ ((smooth i).differentiable (by simp))]
  change (2 * f i q * derivative (fun z x => v z x i) j z x) / 2 = _
  dsimp only [f, q]
  rw [packed_position]
  ring

private theorem kineticFlux_smooth {v : SlabVelocity} (smooth : SmoothVelocity v) (j : Fin 3) :
    ContDiff ℝ ∞ (packed (kineticFluxComponent v j)) :=
  (smooth j).mul (kineticDensity_smooth smooth)

private theorem kineticFlux_derivative {v : SlabVelocity} (smooth : SmoothVelocity v)
    (j : Fin 3) (z : ℝ) (x : Horizontal) :
    derivative (kineticFluxComponent v j) j z x =
      cartesianGradient v z x j j * kineticDensity v z x +
        v z x j * ∑ i, v z x i * cartesianGradient v z x i j := by
  let q := position z x
  have u := coordinateDerivative_hasDerivAt ((smooth j).differentiable (by simp)) j q
  have e := coordinateDerivative_hasDerivAt ((kineticDensity_smooth smooth).differentiable (by simp)) j q
  have original := coordinateDerivative_hasDerivAt ((kineticFlux_smooth smooth j).differentiable (by simp)) j q
  have product := original.unique (u.mul e)
  change derivative (kineticFluxComponent v j) j z x =
    derivative (fun z x => v z x j) j z x * packed (kineticDensity v) (q + (0 : ℝ) • axisVector j) +
      packed (fun z x => v z x j) (q + (0 : ℝ) • axisVector j) * derivative (kineticDensity v) j z x
    at product
  rw [product, zero_smul, add_zero]
  simp only [q, packed_position, kineticDensity_derivative smooth,
    ← gradient_eq_derivative _ _ _ _ _ ((smooth j).differentiable (by simp))]

private theorem workDensity_eq_neg_divergence {v : SlabVelocity} (smooth : SmoothVelocity v)
    (z : ℝ) (x : Horizontal) (divergence : ∑ j, cartesianGradient v z x j j = 0) :
    ∑ i, v z x i * convectiveAcceleration v z x i =
      -∑ j, derivative (kineticFluxComponent v j) j z x := by
  have flux : ∑ j, derivative (kineticFluxComponent v j) j z x =
      ∑ j, v z x j * ∑ i, v z x i * cartesianGradient v z x i j := by
    simp only [kineticFlux_derivative smooth, Finset.sum_add_distrib, ← Finset.sum_mul,
      divergence, zero_mul, zero_add]
  rw [flux]
  simp only [convectiveAcceleration, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem kineticFlux_periodic (p : Parameters) (w b : DepthPolynomials) (i : Fin 3)
    (j : Fin 2) (z : ℝ) (x : Horizontal) :
    kineticFluxComponent (physicalVelocity p w b) i z (x + p.period • Pi.single j 1) =
      kineticFluxComponent (physicalVelocity p w b) i z x := by
  simp only [kineticFluxComponent, kineticDensity, physicalVelocity_periodic]

/-- Incompressible convection does work only through the planes of the slab.
Positive upward flux at the top decreases the volume-mean kinetic energy. -/
theorem physical_convective_work_flux (p : Parameters) (w b : DepthPolynomials) :
    let v := physicalVelocity p w b
    kineticPair p v (convectiveAcceleration v) =
      -(kineticAreaFlux p v 0 - kineticAreaFlux p v (-p.physical.1.depth)) / p.physical.1.depth := by
  intro v
  have smooth : SmoothVelocity v := physicalVelocity_smooth p w b
  let d (i : Fin 3) : SlabScalar := fun z x => derivative (kineticFluxComponent v i) i z x
  have continuous (i : Fin 3) : Continuous (packed (d i)) := by
    dsimp only [d]
    rw [packed_derivative]
    exact (coordinateDerivative_smooth (kineticFlux_smooth smooth i) i).continuous
  have pointwise : (fun z x => ∑ i, v z x i * convectiveAcceleration v z x i) =
      (fun z x => (-1 : ℝ) * ∑ i, d i z x) := by
    funext z x
    rw [neg_one_mul]
    exact workDensity_eq_neg_divergence smooth z x (physicalVelocity_divergence_zero p w b z x)
  rw [kineticPair, pointwise, Transport.columnMean_const_mul, columnMean_sum p d continuous, Fin.sum_univ_three]
  have horizontalX : columnMean p (d 0) = 0 := columnMean_horizontal_derivative_zero p
    (kineticFlux_smooth smooth 0) 0 (kineticFlux_periodic p w b 0 0)
  have horizontalY : columnMean p (d 1) = 0 := columnMean_horizontal_derivative_zero p
    (kineticFlux_smooth smooth 1) 1 (kineticFlux_periodic p w b 1 1)
  have vertical : columnMean p (d 2) =
      (kineticAreaFlux p v 0 - kineticAreaFlux p v (-p.physical.1.depth)) / p.physical.1.depth :=
    columnMean_vertical_derivative p (kineticFlux_smooth smooth 2)
  rw [horizontalX, horizontalY, vertical, zero_add, zero_add, neg_one_mul, neg_div]

theorem kineticAreaFlux_bed_zero (p : Parameters) (w b : DepthPolynomials)
    (bed : ∀ m s, (w m s).eval 0 = 0) :
    kineticAreaFlux p (physicalVelocity p w b) (-p.physical.1.depth) = 0 := by
  have value : (fun m => evaluateDepth w m (depthCoordinate p (-p.physical.1.depth))) = 0 := by
    funext m
    apply PiLp.ext
    intro s
    simpa [evaluateDepth, depthCoordinate] using bed m s
  have flux : kineticFluxComponent (physicalVelocity p w b) 2 (-p.physical.1.depth) = fun _ => 0 := by
    funext x
    change physicalHeight p (fun m => evaluateDepth w m (depthCoordinate p (-p.physical.1.depth))) x * _ = _
    rw [value]
    simp [physicalHeight, bandHeight, height]
  simp [kineticAreaFlux, flux, normalizedMean, patchMean_const]

/-- Test the projection with the source velocity in its own retained space. -/
theorem kinetic_projection_preserves_work (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (order : Order) (source rate : Rate)
    (fit : Fits h k₀ order (activeProfile order source .poloidal)
      (activeProfile order source .transverse) rate) :
    let v := activeVelocity p order (fun s m ph i => (source s m ph i : ℝ))
    kineticPair p v (projectedAcceleration p order rate) =
      kineticPair p v (convectiveAcceleration v) := by
  intro v
  simpa only [v, activeVelocity_rational p order source] using
    (kineticProjection p h k₀ hh hk order _ _ rate fit (fun s m ph i => (source s m ph i : ℝ)))

/-- A successful receipt's projected acceleration has exactly the open-top
kinetic work of its original velocity. The clamped bed contributes zero. -/
theorem successful_projected_kinetic_work {receipt : Receipt} (endpoint : Endpoint receipt)
    (admitted : AdmittedParameters receipt) (durationPositive : PositiveWord receipt.duration.bits.val)
    (rate : Rate) (fit : sourceFits endpoint rate) :
    let p := originalParameters receipt admitted
    let v := endpointVelocity admitted
    kineticPair p v (projectedAcceleration p (sourceOrder endpoint) rate) =
      -kineticAreaFlux p v 0 / p.physical.1.depth := by
  intro p v
  have test_eq : activeVelocity p (sourceOrder endpoint)
      (fun s m ph i => (sourceRate endpoint s m ph i : ℝ)) = v := by
    rw [activeVelocity_rational, ← sourceProfile_eq_activeProfile endpoint .poloidal,
      ← sourceProfile_eq_activeProfile endpoint .transverse]
    exact (sourceEndpointVelocity_eq endpoint admitted durationPositive).symm
  have weak := successful_source_projection endpoint admitted durationPositive rate fit
    (fun s m ph i => (sourceRate endpoint s m ph i : ℝ))
  change kineticPair p _ _ = kineticPair p _ (convectiveAcceleration v) at weak
  rw [test_eq] at weak
  let w := rowPolynomials .poloidal (capturedRows receipt) 1
  let b := rowPolynomials .transverse (capturedRows receipt) 1
  have stored : v = physicalVelocity p w b := endpointVelocity_eq admitted durationPositive
  rw [weak, stored, physical_convective_work_flux,
    kineticAreaFlux_bed_zero p w b (fun m ph => poloidal_row_bed (capturedRows receipt m ph) 1), sub_zero]

end
end Navier.FreeSurfaceResponseCurl.Projection

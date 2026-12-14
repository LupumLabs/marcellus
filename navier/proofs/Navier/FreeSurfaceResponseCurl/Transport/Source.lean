import Navier.FreeSurfaceResponseCurl.Transport.BalanceMomentum
import Navier.FreeSurfaceResponseCurl.Transport.SourceEndpoint

/-! Physical correspondence for the endpoint of the stored reference-slab
response. The tendency is the instantaneous nonlinear vorticity direction
at the stored velocity. -/

namespace Navier.FreeSurfaceResponseCurl.Transport.Source

open Navier.FreeSurfaceResponse Navier.Semantics Stretching
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters capturedRows originalParameters)
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The end of the original physical cell, obtained from start and duration. -/
def endpointVelocity {receipt : Receipt} (admitted : AdmittedParameters receipt) : SlabVelocity :=
  MatchedPoint.velocityAt receipt admitted (TimeQuadratic.cellSeconds receipt 1)

theorem endpointVelocity_eq {receipt : Receipt} (admitted : AdmittedParameters receipt)
    (durationPositive : PositiveWord receipt.duration.bits.val) :
    endpointVelocity admitted = physicalVelocity (originalParameters receipt admitted)
      (rowPolynomials .poloidal (capturedRows receipt) 1)
      (rowPolynomials .transverse (capturedRows receipt) 1) := by
  simp [endpointVelocity, MatchedPoint.velocityAt, TimeQuadratic.cellSeconds,
    (wordValue_positive _ durationPositive).ne']

/-- The two curl factors come from the successful native modal return. The
vertical factor comes from the same capture's endpoint poloidal coefficient. -/
theorem successful_top_flux {receipt : Receipt} (admitted : AdmittedParameters receipt)
    (endpoint : Endpoint receipt) (durationPositive : PositiveWord receipt.duration.bits.val) :
    areaFlux (originalParameters receipt admitted) (endpointVelocity admitted) 0 =
      (Real.sqrt 2 / 2) * (topFluxCoefficient endpoint.input endpoint.output : ℝ) := by
  let p := originalParameters receipt admitted
  let w := rowPolynomials .poloidal (capturedRows receipt) 1
  let b := rowPolynomials .transverse (capturedRows receipt) 1
  have surface := physicalAreaFlux_eq p w b 1
  simp only [mul_one, sub_self] at surface
  rw [endpointVelocity_eq admitted durationPositive]
  unfold areaFlux enstrophyFluxDensity enstrophyDensity
  rw [surface, topFluxCoefficient, Rat.cast_div, Rat.cast_ofNat]
  change _ = (Real.sqrt 2 / 2) * ((algebraMap ℚ ℝ) (fluxFold _ _) / 2)
  rw [fluxFold_map]
  change _ = (Real.sqrt 2 / 2) * (fluxFold
    (fun m ph => (topVerticalCoefficient endpoint.input m ph : ℝ))
    (fun m i ph => (curlCoefficient endpoint.output m i ph : ℝ)) / 2)
  simp only [topVerticalCoefficient_cast endpoint, curlCoefficient_cast admitted endpoint,
    VolumeSource.receiptDepthCoefficient, p, w, b]

theorem successful_bed_flux {receipt : Receipt} (admitted : AdmittedParameters receipt)
    (durationPositive : PositiveWord receipt.duration.bits.val) :
    let p := originalParameters receipt admitted
    areaFlux p (endpointVelocity admitted) (-p.physical.1.depth) = 0 := by
  intro p
  rw [endpointVelocity_eq admitted durationPositive]
  exact areaFlux_bed_zero p _ _ (fun mode phase => poloidal_row_bed (capturedRows receipt mode phase) 1)

theorem successful_outward_flux_per_depth {receipt : Receipt} (admitted : AdmittedParameters receipt)
    (endpoint : Endpoint receipt) (durationPositive : PositiveWord receipt.duration.bits.val) :
    let p := originalParameters receipt admitted
    (areaFlux p (endpointVelocity admitted) 0 -
      areaFlux p (endpointVelocity admitted) (-p.physical.1.depth)) / p.physical.1.depth =
      (Real.sqrt 2 / 2) * (fluxCoefficient endpoint.input endpoint.output : ℝ) := by
  dsimp only
  rw [successful_top_flux admitted endpoint durationPositive, successful_bed_flux admitted durationPositive,
    sub_zero, fluxCoefficient, Rat.cast_div, physicalDepthQ_cast admitted endpoint, mul_div_assoc]

theorem successful_column_stretching {receipt : Receipt} (admitted : AdmittedParameters receipt)
    (endpoint : Endpoint receipt) (durationPositive : PositiveWord receipt.duration.bits.val) :
    columnMean (originalParameters receipt admitted) (stretchingDensity (endpointVelocity admitted)) =
      (Real.sqrt 2 / 2) * (stretchingCoefficient endpoint.input : ℝ) := by
  change CellSource.columnStretching receipt admitted (TimeQuadratic.cellSeconds receipt 1) = _
  rw [CellSource.successful_column_timePolynomial admitted endpoint.sample durationPositive 1,
    stretchingCoefficient_value]
  rfl

/-- The reported signed factor represents the column mean pairing of curl
with the actual spatial derivative in the inviscid vorticity equation. -/
theorem successful_endpoint_tendency {receipt : Receipt} (admitted : AdmittedParameters receipt)
    (endpoint : Endpoint receipt) (durationPositive : PositiveWord receipt.duration.bits.val) :
    columnMean (originalParameters receipt admitted) (transportDensity (endpointVelocity admitted)) =
      (Real.sqrt 2 / 2) * (tendencyCoefficient endpoint.input endpoint.output : ℝ) := by
  have balance := physical_column_transport_balance (originalParameters receipt admitted)
    (rowPolynomials .poloidal (capturedRows receipt) 1)
    (rowPolynomials .transverse (capturedRows receipt) 1)
  dsimp only at balance
  rw [← endpointVelocity_eq admitted durationPositive] at balance
  rw [balance, successful_column_stretching admitted endpoint durationPositive,
    successful_outward_flux_per_depth admitted endpoint durationPositive, tendencyCoefficient, Rat.cast_sub, mul_sub]

/-- The same endpoint factors describe the curl of the unprojected nonlinear
momentum direction `−(v · ∇)v` at the receipt velocity. -/
theorem successful_endpoint_momentum_tendency {receipt : Receipt} (admitted : AdmittedParameters receipt)
    (endpoint : Endpoint receipt) (durationPositive : PositiveWord receipt.duration.bits.val) :
    let v := endpointVelocity admitted
    columnMean (originalParameters receipt admitted) (fun z x =>
      ∑ i, cartesianCurl v z x i * cartesianCurl (convectiveAcceleration v) z x i) =
      (Real.sqrt 2 / 2) * (tendencyCoefficient endpoint.input endpoint.output : ℝ) := by
  dsimp only
  have curlMomentum (z : ℝ) (x : Horizontal) (i : Fin 3) :
      cartesianCurl (convectiveAcceleration (endpointVelocity admitted)) z x i =
        vorticityTendency (endpointVelocity admitted) z x i := by
    rw [endpointVelocity_eq admitted durationPositive]
    exact physical_curl_convectiveAcceleration _ _ _ z x i
  simp only [curlMomentum]
  exact successful_endpoint_tendency admitted endpoint durationPositive

/-- The optimized standalone calculation with one endpoint depth polynomial
has the same momentum interpretation. -/
theorem successful_native_endpoint_momentum_tendency {receipt : Receipt} (admitted : AdmittedParameters receipt)
    (endpoint : Endpoint receipt) (durationPositive : PositiveWord receipt.duration.bits.val)
    (active : 0 < receipt.operator.order.poloidal.val) :
    let v := endpointVelocity admitted
    columnMean (originalParameters receipt admitted) (fun z x =>
      ∑ i, cartesianCurl v z x i * cartesianCurl (convectiveAcceleration v) z x i) =
      (Real.sqrt 2 / 2) * (endpointOnlyTendencyCoefficient endpoint : ℝ) := by
  rw [endpointOnlyTendencyCoefficient_eq endpoint active]
  exact successful_endpoint_momentum_tendency admitted endpoint durationPositive

end
end Navier.FreeSurfaceResponseCurl.Transport.Source

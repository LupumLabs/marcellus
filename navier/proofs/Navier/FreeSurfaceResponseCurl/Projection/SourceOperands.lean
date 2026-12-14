import Navier.FreeSurfaceResponseCurl.Projection.Basis
import Navier.FreeSurfaceResponseCurl.Transport.Source

/-! Exact projection operands from a successful capture of the original receipt. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseCurl.Projection

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics
open Navier.FreeSurfaceResponseDetail (Receipt Sector RowWords sectorStage cell_endpoint decoded spatial)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters amplitude capturedRows captured_frequency
  originalParameters same_base_fields)
open Navier.FreeSurfaceResponse.ResidualWords (rationalWord rationalWord_cast)
open Transport.Source (Endpoint captured_rows_eq endpointAmplitude endpointProfile endpointVelocity
  endpointVelocity_eq endpointWords_stored_stage lastStage physicalDepthQ physicalDepthQ_cast)
open Stretching (shapeQ_map)

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def sourceOrder {receipt : Receipt} (endpoint : Endpoint receipt) : Order :=
  fun s => (entry (Source.rows endpoint.input 0 0).order s.index).val

def sourceDepth {receipt : Receipt} (endpoint : Endpoint receipt) : ℚ := physicalDepthQ endpoint.input

def sourceFundamental {receipt : Receipt} (endpoint : Endpoint receipt) : ℚ :=
  rationalWord (entry (Source.rows endpoint.input 0 0).«parameters» (5 : Fin 6)).val

def sourceDuration {receipt : Receipt} (endpoint : Endpoint receipt) : ℚ :=
  rationalWord (Source.rows endpoint.input 0 0).duration.val

/-- The exact last-stage words, before using the active-order mask. -/
def sourceRate {receipt : Receipt} (endpoint : Endpoint receipt) : Rate := fun s m ph i =>
  rationalWord (entry (sectorStage (Source.rows endpoint.input m ph) (lastStage receipt) s) i).val

def sourceProfile {receipt : Receipt} (endpoint : Endpoint receipt) (s : Sector) : RatModes :=
  fun m ph => endpointProfile s (Source.rows endpoint.input m ph)

theorem sourceOrder_row {receipt : Receipt} (endpoint : Endpoint receipt) (s : Sector)
    (m : Fin 3) (ph : Fin 2) :
    (entry (Source.rows endpoint.input m ph).order s.index).val = sourceOrder endpoint s := by
  simp only [sourceOrder, captured_rows_eq endpoint.captured]
  rw [(same_base_fields receipt m ph).2.1]

theorem sourceOrder_original {receipt : Receipt} (endpoint : Endpoint receipt) (s : Sector) :
    sourceOrder endpoint s = match s with
      | .poloidal => receipt.operator.order.poloidal.val
      | .transverse => receipt.operator.order.transverse.val := by
  simp only [sourceOrder, captured_rows_eq endpoint.captured]
  cases s <;> rfl

theorem sourceDepth_cast {receipt : Receipt} (endpoint : Endpoint receipt)
    (admitted : AdmittedParameters receipt) :
    (sourceDepth endpoint : ℝ) = (originalParameters receipt admitted).physical.1.depth :=
  physicalDepthQ_cast admitted endpoint

theorem sourceFundamental_cast {receipt : Receipt} (endpoint : Endpoint receipt)
    (admitted : AdmittedParameters receipt) :
    (sourceFundamental endpoint : ℝ) = (originalParameters receipt admitted).fundamental := by
  rw [sourceFundamental, rationalWord_cast, captured_rows_eq endpoint.captured]
  rfl

theorem sourceDuration_cast {receipt : Receipt} (endpoint : Endpoint receipt) :
    (sourceDuration endpoint : ℝ) = wordValue receipt.duration.bits.val := by
  rw [sourceDuration, rationalWord_cast, captured_rows_eq endpoint.captured]
  rfl

theorem sourceWave_original {receipt : Receipt} (endpoint : Endpoint receipt) (m : Fin 3)
    (ph axis : Fin 2) :
    (entry (Source.rows endpoint.input m ph).integer_wave axis).val =
      (responseBand.frequency m).wavevector axis := by
  rw [captured_rows_eq endpoint.captured]
  exact captured_frequency receipt m ph axis

theorem sourceProfile_eq_activeProfile {receipt : Receipt} (endpoint : Endpoint receipt) (s : Sector) :
    sourceProfile endpoint s = activeProfile (sourceOrder endpoint) (sourceRate endpoint) s := by
  funext m ph
  simp only [sourceProfile, endpointProfile, endpointAmplitude, endpointWords_stored_stage endpoint,
    sourceOrder_row endpoint, sourceRate, activeProfile]

private theorem endpointAmplitude_cast (row : RowWords) (s : Sector) (i : Fin 8) :
    (endpointAmplitude row s i : ℝ) = amplitude row s i 1 := by
  simp only [endpointAmplitude, amplitude, cell_endpoint, decoded]
  split_ifs <;> simp [rationalWord_cast]

theorem sourceProfile_real {receipt : Receipt} (endpoint : Endpoint receipt) (s : Sector) :
    realProfiles (sourceProfile endpoint s) = rowPolynomials s (capturedRows receipt) 1 := by
  funext m ph
  simp only [realProfiles, sourceProfile, endpointProfile, captured_rows_eq endpoint.captured,
    rowPolynomials, rowPolynomial, spatial, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (Stretching.shapeQ s i).map (algebraMap ℚ ℝ) =
    Navier.FreeSurfaceResponseDetail.shape s i from shapeQ_map s i]
  rw [show (algebraMap ℚ ℝ) (endpointAmplitude (capturedRows receipt m ph) s i) =
    (endpointAmplitude (capturedRows receipt m ph) s i : ℝ) from map_ratCast _ _]
  rw [endpointAmplitude_cast, smul_eq_C_mul]

theorem sourceEndpointVelocity_eq {receipt : Receipt} (endpoint : Endpoint receipt)
    (admitted : AdmittedParameters receipt) (durationPositive : PositiveWord receipt.duration.bits.val) :
    endpointVelocity admitted = physicalVelocity (originalParameters receipt admitted)
      (realProfiles (sourceProfile endpoint .poloidal)) (realProfiles (sourceProfile endpoint .transverse)) := by
  rw [endpointVelocity_eq admitted durationPositive, sourceProfile_real, sourceProfile_real]

end
end Navier.FreeSurfaceResponseCurl.Projection

import Navier.FreeSurfaceResponseDetail.ExactComponents
import Navier.FreeSurfaceResponse.SurfaceNormalBalance

/-! Original-word endpoint semantics for one modal/phase surface-normal query.

The row's own method and duration supply its physical-time rate. The reference
stress is the existing bulk stress formula at the top; it is not replaced by
the imposed boundary balance. No floating diagnostic is an input.
-/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseSurfaceNormalSource.OriginalWords

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.Semantics FreeSurfaceVertical FreeSurfaceCellCertificate FreeSurfaceModeFamily
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

local instance : NeZero (2#usize).val := ⟨by decide⟩
local instance : NeZero (3#usize).val := ⟨by decide⟩

def endpointTheta (right : Bool) : ℝ := if right then 1 else 0

def endpointCoefficients (row : RowWords) (right : Bool) : Array U64 8#usize :=
  if right then endpointWords row .poloidal else row.source_poloidal

def endpointHeightWord (row : RowWords) (right : Bool) : U64 :=
  if right then entry row.stage_height (if row.temporal.stages.val = 1 then 0 else 1)
  else row.source_height

def endpointNormalWord (row : RowWords) (phase : Fin 2) (right : Bool) : U64 :=
  entry (entry (entry row.original_load (if right then 1 else 0)) 0) phase

def active (row : RowWords) (i : Fin 8) : Prop := i.val < (entry row.order 0).val

instance (row : RowWords) (i : Fin 8) : Decidable (active row i) :=
  inferInstanceAs (Decidable (_ < _))

def value (row : RowWords) (right : Bool) (i : Fin 8) : ℝ :=
  if active row i then decoded (endpointCoefficients row right) i else 0

def rateNumerator (row : RowWords) (right : Bool) (i : Fin 8) : ℝ :=
  if active row i then ExactComponents.rateNumerator row .poloidal i right else 0

def slopeWeight (i : Fin 8) : ℝ := if i = 0 then 2 else if i = 1 then 1 else 0

def thirdWeight (i : Fin 8) : ℝ := ![0,6,6,12,20,30,42,56] i

theorem slope_weight (i : Fin 8) : FiniteObservation.slope 8 1 i = slopeWeight i := by
  rw [FiniteObservation.slope, IntegratedLegendre.poloidal_first_eight]
  exact (poloidal_traces i).2

theorem third_weight (i : Fin 8) : FiniteObservation.third 8 1 i = thirdWeight i := by
  rw [FiniteObservation.third, IntegratedLegendre.poloidal_first_eight]
  fin_cases i <;> norm_num [thirdWeight, poloidal, beta0, beta1, doublePrimitiveProfile,
    doublePrimitive, legendreCoefficients, realPolynomial, Fin.sum_univ_succ]

def slope (row : RowWords) (right : Bool) : ℝ := ∑ i, slopeWeight i * value row right i
def third (row : RowWords) (right : Bool) : ℝ := ∑ i, thirdWeight i * value row right i
def rateSlopeNumerator (row : RowWords) (right : Bool) : ℝ :=
  ∑ i, slopeWeight i * rateNumerator row right i
def rateSlope (row : RowWords) (right : Bool) : ℝ :=
  rateSlopeNumerator row right / (2 * duration row)
def height (row : RowWords) (right : Bool) : ℝ := wordValue (endpointHeightWord row right).val
def normal (row : RowWords) (phase : Fin 2) (right : Bool) : ℝ :=
  wordValue (endpointNormalWord row phase right).val

theorem height_original (row : RowWords) (right : Bool) :
    height row right = heightValue row (endpointTheta right) := by
  cases right <;> simp only [height, endpointHeightWord, endpointTheta, Bool.false_eq_true,
    ↓reduceIte, height_start, height_endpoint]

theorem value_original (row : RowWords) (right : Bool) (i : Fin 8) :
    value row right i = if active row i then cellValue row .poloidal i (endpointTheta right) else 0 := by
  cases right <;> simp only [value, endpointCoefficients, endpointTheta, Bool.false_eq_true,
    ↓reduceIte, cell_start, cell_endpoint, sectorSource]

theorem slope_original (row : RowWords) (right : Bool) :
    slope row right = FiniteObservation.slopeRow 8 1 (receiptState row (endpointTheta right)) := by
  rw [receiptState, ExactComponents.slope_state]
  simp only [slope, ExactComponents.slopeJet, slope_weight, value_original, active]
  rfl

theorem third_original (row : RowWords) (right : Bool) :
    third row right = FiniteObservation.thirdRow 8 1 (receiptState row (endpointTheta right)) := by
  rw [receiptState, ExactComponents.third_state]
  simp only [third, ExactComponents.thirdJet, third_weight, value_original, active]
  rfl

theorem rateSlope_original (row : RowWords) (right : Bool) :
    rateSlope row right = FiniteObservation.slopeRow 8 1 (receiptRate row (endpointTheta right)) := by
  rw [receiptRate, ExactComponents.slope_state]
  simp only [rateSlope, rateSlopeNumerator, ExactComponents.slopeJet, slope_weight,
    endpointTheta, ExactComponents.endpoint_rate, rateNumerator, active, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp [mul_div_assoc]

/-- The exact scalar bulk-reference stress, with pressure eliminated only by
the current algebraic readout formula, never by a boundary-balance assumption. -/
def referenceStress (h rho mu q : ℝ) (row : RowWords) (right : Bool) : ℝ :=
  3 * mu / h * slope row right - mu / (q * h ^ 3) * third row right +
    rho / (q * h) * rateSlope row right

theorem current_readout_denotation (p : Parameters) (k : Frequency) (row : RowWords)
    (right : Bool) (phase : Fin 2) :
    (FreeSurfaceResponseResidualSource.StoredPressureObservation.rawNormalStress p k 1
      (fun _ => receiptState row (endpointTheta right))
      (fun _ => receiptRate row (endpointTheta right))) phase =
        referenceStress p.physical.1.depth p.physical.1.density p.physical.1.viscosity
          (p.waveSquare k) row right := by
  simp only [FreeSurfaceResponseResidualSource.StoredPressureObservation.rawNormalStress,
    PressureTransfer.phaseNormalStress, PressureTransfer.phasePressure,
    FiniteObservation.phaseSlope, FiniteObservation.phaseThird,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, referenceStress,
    slope_original, third_original, rateSlope_original]
  have depth := p.physical.2.depth.ne'
  have wave : p.waveSquare k ≠ 0 := by
    rw [← p.waveNumber_sq k]
    exact pow_ne_zero _ (p.waveNumber_pos k).ne'
  field_simp [depth, wave]
  ring

def restoring (rho gravity tension q : ℝ) : ℝ := rho * gravity + tension * q

def balanceCenter (rho gravity tension q : ℝ) (row : RowWords)
    (phase : Fin 2) (right : Bool) : ℝ :=
  SurfaceNormalBalance.center (normal row phase right)
    (restoring rho gravity tension q) (height row right)

def normalDefect (h rho mu gravity tension q : ℝ) (row : RowWords)
    (phase : Fin 2) (right : Bool) : ℝ :=
  balanceCenter rho gravity tension q row phase right - referenceStress h rho mu q row right

def parameter (row : RowWords) (index : Fin 6) : ℝ := wordValue (entry row.«parameters» index).val

def waveSquare (row : RowWords) (multiplier : ℝ) : ℝ := multiplier * parameter row 5 ^ 2

def rowRestoring (row : RowWords) (multiplier : ℝ) : ℝ :=
  restoring (parameter row 1) (parameter row 3) (parameter row 4) (waveSquare row multiplier)

def rowStress (row : RowWords) (multiplier : ℝ) (right : Bool) : ℝ :=
  referenceStress (parameter row 0) (parameter row 1) (parameter row 2)
    (waveSquare row multiplier) row right

def rowCenter (row : RowWords) (multiplier : ℝ) (phase : Fin 2) (right : Bool) : ℝ :=
  SurfaceNormalBalance.center (normal row phase right) (rowRestoring row multiplier) (height row right)

def rowDefect (row : RowWords) (multiplier : ℝ) (phase : Fin 2) (right : Bool) : ℝ :=
  rowCenter row multiplier phase right - rowStress row multiplier right

theorem row_diagnostic_sign (row : RowWords) (multiplier : ℝ) (phase : Fin 2) (right : Bool) :
    rowStress row multiplier right + rowRestoring row multiplier * height row right -
      normal row phase right = -rowDefect row multiplier phase right := by
  simp only [rowDefect, rowCenter, SurfaceNormalBalance.center]
  ring

theorem diagnostic_sign (h rho mu gravity tension q : ℝ) (row : RowWords)
    (phase : Fin 2) (right : Bool) :
    referenceStress h rho mu q row right + restoring rho gravity tension q * height row right -
        normal row phase right = -normalDefect h rho mu gravity tension q row phase right := by
  simp only [normalDefect, balanceCenter, SurfaceNormalBalance.center]
  ring

end
end Navier.FreeSurfaceResponseSurfaceNormalSource.OriginalWords

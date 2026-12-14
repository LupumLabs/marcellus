import Navier.FreeSurfaceResponseDetail.Observation
import Navier.FreeSurfaceResponse.ResidualWords

/-! Exact endpoint jets for the bounded detail observation producer.

Both charts retain their original durations. The successor supplies its own
left rate; cumulative masks are applied before forming the old endpoint jets.
The common-denominator identities below preserve signed cancellation at the
requested depth. Arithmetic and capture execution are separate source contacts.
-/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseDetailSource

namespace Navier.FreeSurfaceResponseDetail.ExactComponents

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetailSource ArrayFacts
open Navier.FreeSurfaceResponseResidualSource
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeFamily
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

local instance : NeZero (2#usize).val := ⟨by decide⟩

/-- The numerator is over twice this row's own original duration. -/
def rateNumerator (row : RowWords) (sector : Sector) (i : Fin 8) (right : Bool) : ℝ :=
  let old := decoded (sectorSource row sector) i
  let first := decoded (sectorStage row 0 sector) i
  let last := decoded (sectorStage row 1 sector) i
  if row.temporal.stages.val = 1 then 2 * (first - old)
  else if right then 4 * old - 9 * first + 5 * last
  else -8 * old + 9 * first - last

theorem endpoint_rate (row : RowWords) (sector : Sector) (i : Fin 8) (right : Bool) :
    cellRate row sector i (if right then 1 else 0) =
      rateNumerator row sector i right / (2 * duration row) := by
  by_cases zero : duration row = 0
  · cases right <;> simp [cellRate, ResidualMoments.rateCoefficients, zero,
      ResidualMoments.path, Fin.sum_univ_three]
  · cases right <;> by_cases method : row.temporal.stages.val = 1
    all_goals simp [cellRate, rateNumerator, sectorCoefficients, temporalCoefficients,
      ResidualMoments.rateCoefficients, ResidualMoments.eulerCoefficients,
      ResidualMoments.radauCoefficients, ResidualMoments.path, method, Fin.sum_univ_three]
    all_goals field_simp
    all_goals ring

def slopeJet (r : ℝ) (values : Fin 8 → ℝ) : ℝ :=
  ∑ i, FiniteObservation.slope 8 r i * values i

def thirdJet (r : ℝ) (values : Fin 8 → ℝ) : ℝ :=
  ∑ i, FiniteObservation.third 8 r i * values i

theorem slope_state (r height : ℝ) (values : Fin 8 → ℝ) :
    FiniteObservation.slopeRow 8 r (state values height) = slopeJet r values := by
  simp [FiniteObservation.slopeRow, FiniteObservation.row,
    FiniteObservation.slopeCoefficients, dotProduct, Fintype.sum_sum_type,
    state, slopeJet]

theorem third_state (r height : ℝ) (values : Fin 8 → ℝ) :
    FiniteObservation.thirdRow 8 r (state values height) = thirdJet r values := by
  simp [FiniteObservation.thirdRow, FiniteObservation.row,
    FiniteObservation.thirdCoefficients, dotProduct, Fintype.sum_sum_type,
    state, thirdJet]

theorem slope_masked_divide (r divisor : ℝ) (selected : Fin 8 → Prop)
    [DecidablePred selected] (values : Fin 8 → ℝ) :
    slopeJet r (mask selected (fun i => values i / divisor)) =
      slopeJet r (mask selected values) / divisor := by
  simp only [slopeJet, mask, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  by_cases chosen : selected i <;> simp [chosen, mul_div_assoc]

def discardedSlope (packet : TransferWords) (r : ℝ) : ℝ :=
  slopeJet r (mask (lost packet .poloidal) (decoded (endpointWords packet.previous .poloidal)))

def discardedThird (packet : TransferWords) (r : ℝ) : ℝ :=
  thirdJet r (mask (lost packet .poloidal) (decoded (endpointWords packet.previous .poloidal)))

def discardedRateJet (packet : TransferWords) (r : ℝ) : ℝ :=
  slopeJet r (mask (lost packet .poloidal) (fun i => rateNumerator packet.previous .poloidal i true))

def keptRateJet (packet : TransferWords) (r : ℝ) : ℝ :=
  slopeJet r (mask (kept packet .poloidal) (fun i => rateNumerator packet.previous .poloidal i true))

def successorRateJet (row : RowWords) (r : ℝ) : ℝ :=
  slopeJet r (fun i => if i.val < (entry row.order 0).val then rateNumerator row .poloidal i false else 0)

theorem right_rate (row : RowWords) (sector : Sector) (i : Fin 8) :
    cellRate row sector i 1 = rateNumerator row sector i true / (2 * duration row) :=
  endpoint_rate row sector i true

theorem left_rate (row : RowWords) (sector : Sector) (i : Fin 8) :
    cellRate row sector i 0 = rateNumerator row sector i false / (2 * duration row) :=
  endpoint_rate row sector i false

theorem discarded_slope (packet : TransferWords) (r : ℝ) :
    FiniteObservation.slopeRow 8 r (discardedState packet 1) = discardedSlope packet r := by
  simp only [discardedState, slope_state, discardedSlope, cell_endpoint]

theorem discarded_third (packet : TransferWords) (r : ℝ) :
    FiniteObservation.thirdRow 8 r (discardedState packet 1) = discardedThird packet r := by
  simp only [discardedState, third_state, discardedThird, cell_endpoint]

theorem discarded_rate (packet : TransferWords) (r : ℝ) :
    FiniteObservation.slopeRow 8 r (discardedRate packet 1) =
      discardedRateJet packet r / (2 * duration packet.previous) := by
  simp only [discardedRate, slope_state, right_rate, slope_masked_divide, discardedRateJet]

theorem kept_rate (packet : TransferWords) (r : ℝ) :
    FiniteObservation.slopeRow 8 r (retainedRate packet 1) =
      keptRateJet packet r / (2 * duration packet.previous) := by
  simp only [retainedRate, slope_state, right_rate, slope_masked_divide, keptRateJet]

theorem successor_rate (row : RowWords) (r : ℝ) :
    FiniteObservation.slopeRow 8 r (receiptRate row 0) =
      successorRateJet row r / (2 * duration row) := by
  rw [receiptRate, slope_state]
  change slopeJet r (mask (fun i => i.val < (entry row.order 0).val)
      (fun i => cellRate row .poloidal i 0)) = _
  simp only [left_rate, slope_masked_divide, successorRateJet]
  rfl

theorem component_jets (transfer : Transfer) (successor : Receipt) (p : Parameters)
    (mode : Fin 3) (phase : Fin 2) (r : ℝ) :
    let packet := Capture.packet transfer mode phase
    let row := receiptPacket successor mode phase
    let h := p.physical.1.depth
    let q := p.waveSquare (responseBand.frequency mode)
    let mu := p.physical.1.viscosity
    let rho := p.physical.1.density
    discardedPressure transfer p mode r phase =
        mu / h * ((q * h ^ 2)⁻¹ * discardedThird packet r - discardedSlope packet r) -
          rho / (q * h) * (discardedRateJet packet r / (2 * duration packet.previous)) ∧
      discardedStress transfer p mode r phase =
        2 * mu / h * discardedSlope packet r - discardedPressure transfer p mode r phase ∧
      signedRateJump transfer successor p mode r phase =
        rho / (q * h) * (successorRateJet row r / (2 * duration row) -
          keptRateJet packet r / (2 * duration packet.previous)) := by
  simp only [discardedPressure, discardedStress, signedRateJump,
    StoredPressureObservation.rawPressure, StoredPressureObservation.rawNormalStress,
    PressureTransfer.phasePressure, PressureTransfer.phaseNormalStress,
    FiniteObservation.phaseSlope, FiniteObservation.phaseThird,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, discarded_slope, discarded_third,
    discarded_rate, kept_rate, successor_rate]
  exact ⟨trivial, trivial, trivial⟩

/-- The denominator used by the producer; all positive input factors remain explicit. -/
def denominator (A B m K H S : ℝ) : ℝ := 2 * A * B * 5040 * m * K ^ 2 * H ^ 3 * S ^ 9

def pressureNumerator (A B U m K H R S J1 J3 Jo : ℝ) : ℝ :=
  2 * A * B * U * S ^ 4 * J3 - 2 * A * B * U * m * K ^ 2 * H ^ 2 * J1 -
    B * R * H ^ 2 * S ^ 3 * Jo

def stressNumerator (A B U m K H R S J1 J3 Jo : ℝ) : ℝ :=
  6 * A * B * U * m * K ^ 2 * H ^ 2 * J1 - 2 * A * B * U * S ^ 4 * J3 +
    B * R * H ^ 2 * S ^ 3 * Jo

def correctionNumerator (A B R H S Jk Jn : ℝ) : ℝ :=
  R * H ^ 2 * S ^ 3 * (A * Jn - B * Jk)

theorem denominator_positive (A B m K H S : ℝ) (a : 0 < A) (b : 0 < B)
    (wave : 0 < m) (k : 0 < K) (depth : 0 < H) (scale : 0 < S) :
    0 < denominator A B m K H S := by
  unfold denominator
  positivity

theorem cleared_components (A B U m K H R S J1 J3 Jo Jk Jn : ℝ)
    (a : A ≠ 0) (b : B ≠ 0) (wave : m ≠ 0) (k : K ≠ 0)
    (depth : H ≠ 0) (scale : S ≠ 0) :
    let h := H / S
    let q := m * (K / S) ^ 2
    let mu := U / S
    let rho := R / S
    let w1 := J1 / (5040 * S ^ 9)
    let w3 := J3 / (5040 * S ^ 9)
    let oldRate := Jo / (2 * A * 5040 * S ^ 8)
    let keptRate := Jk / (2 * A * 5040 * S ^ 8)
    let nextRate := Jn / (2 * B * 5040 * S ^ 8)
    let pressure := mu / h * ((q * h ^ 2)⁻¹ * w3 - w1) - rho / (q * h) * oldRate
    pressure = pressureNumerator A B U m K H R S J1 J3 Jo / denominator A B m K H S ∧
      2 * mu / h * w1 - pressure =
        stressNumerator A B U m K H R S J1 J3 Jo / denominator A B m K H S ∧
      rho / (q * h) * (nextRate - keptRate) =
        correctionNumerator A B R H S Jk Jn / denominator A B m K H S := by
  dsimp only
  unfold denominator pressureNumerator stressNumerator correctionNumerator
  constructor
  · field_simp
  constructor
  · field_simp
    ring
  · field_simp

end
end Navier.FreeSurfaceResponseDetail.ExactComponents

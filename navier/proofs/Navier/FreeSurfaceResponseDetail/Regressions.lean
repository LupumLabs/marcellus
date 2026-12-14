import Navier.FreeSurfaceResponseDetail.Observation

/-! Independent masks, original clocks and a nonzero pressure switch at equal state. -/

open Aeneas Aeneas.Std NavierFreeSurfaceResponseDetailSource

namespace Navier.FreeSurfaceResponseDetail.Regressions

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetailSource ArrayFacts
open Navier.FreeSurfaceResponseResidualSource
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeFamily
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

noncomputable section

local instance : NeZero (2#usize).val := ⟨by decide⟩

def mixed (packet : TransferWords) : TransferWords :=
  {packet with
    previous := {packet.previous with order := Array.make 2#usize [4#usize, 2#usize]}
    source_order := Array.make 2#usize [4#usize, 2#usize]
    source_surviving := Array.make 2#usize [4#usize, 2#usize]
    target_order := Array.make 2#usize [2#usize, 4#usize]}

theorem independent_sector_masks (packet : TransferWords) (values : Fin 2 → Fin 8 → ℝ) (phase : Fin 2) :
    mask (kept (mixed packet) .poloidal) (values phase) 1 = values phase 1 ∧
      mask (lost (mixed packet) .poloidal) (values phase) 2 = values phase 2 ∧
      mask (kept (mixed packet) .transverse) (values phase) 1 = values phase 1 ∧
      mask (kept (mixed packet) .transverse) (values phase) 2 = 0 := by
  norm_num [mask, kept, lost, current, mixed, Sector.index, ArrayFacts.entry, Array.make]

theorem decoded_refinement_cannot_resurrect (words : WordPartition.Words) (sector : Sector) :
    spatial sector (decoded (WordPartition.retained
      (WordPartition.retained words 8#usize 2#usize) 2#usize 8#usize)) =
      spatial sector (decoded (WordPartition.retained words 8#usize 2#usize)) := by
  rw [MaskComposition.refine_after_coarsen words 8#usize 2#usize 8#usize (by decide)]

theorem identity_tail_polynomial (words : WordPartition.Words) (count : Usize) (sector : Sector) :
    spatial sector (decoded (WordPartition.discarded words count count)) = 0 := by
  rw [MaskComposition.identity_discards_zero]
  simp [spatial, decoded]

theorem changed_clocks_keep_original_rate (row : RowWords) (start : U64)
    (clocks : Array U64 2#usize) (sector : Sector) (i : Fin 8) (theta : ℝ) :
    cellRate {row with start := start, stage_times := clocks} sector i theta =
      cellRate row sector i theta := rfl

def one : U64 := 4607182418800017408#u64
def two : U64 := 4611686018427387904#u64

theorem one_value : wordValue one.val = 1 := by
  have decoded_one : BinaryEncoding.decode .binary64 (one.val % 2^63) = some (2^1074) := by decide
  rw [wordValue, decoded_one]
  norm_num [one]

theorem two_value : wordValue two.val = 2 := by
  have decoded_two : BinaryEncoding.decode .binary64 (two.val % 2^63) = some (2^1075) := by decide
  rw [wordValue, decoded_two]
  norm_num [two]

def history (row : RowWords) (method : free_surface.response.Method) : RowWords :=
  {row with
    temporal := FreeSurfaceResponseSource.Capture.descriptor method
    duration := two
    source_poloidal := Array.repeat 8#usize 0#u64
    source_transverse := Array.repeat 8#usize 0#u64
    stage_poloidal := Array.make 2#usize [Array.repeat 8#usize one, Array.repeat 8#usize two]
    stage_transverse := Array.make 2#usize [Array.repeat 8#usize two, Array.repeat 8#usize one]}

@[simp] theorem euler_count :
    (FreeSurfaceResponseSource.Capture.descriptor .BackwardEuler).stages.val = 1 := rfl

@[simp] theorem radau_count :
    (FreeSurfaceResponseSource.Capture.descriptor .RadauIIA).stages.val = 2 := rfl

theorem euler_original_duration (row : RowWords) (i : Fin 8) :
    duration (history row .BackwardEuler) = 2 ∧
      cellRate (history row .BackwardEuler) .poloidal i 0 = 1/2 ∧
      cellRate (history row .BackwardEuler) .transverse i 1 = 1 := by
  norm_num [duration, history, cellRate, sectorCoefficients, temporalCoefficients,
    sectorSource, sectorStage, decoded, ArrayFacts.entry, Array.make,
    ResidualMoments.path, ResidualMoments.rateCoefficients, ResidualMoments.eulerCoefficients,
    Fin.sum_univ_three, Matrix.cons_val_two, one_value, two_value]

theorem radau_original_duration (row : RowWords) (i : Fin 8) :
    cellValue (history row .RadauIIA) .poloidal i (1/3) = 1 ∧
      cellRate (history row .RadauIIA) .poloidal i 0 = 7/4 ∧
      cellRate (history row .RadauIIA) .poloidal i 1 = 1/4 ∧
      cellRate (history row .RadauIIA) .transverse i 0 = 17/4 := by
  norm_num [history, cellValue, cellRate, sectorCoefficients, temporalCoefficients, duration,
    sectorSource, sectorStage, decoded, ArrayFacts.entry, Array.make,
    ResidualMoments.path, ResidualMoments.rateCoefficients, ResidualMoments.radauCoefficients,
    Fin.sum_univ_three, Matrix.cons_val_two, one_value, two_value]

def onlyFirst (a : ℝ) : CommonState := state (fun i => if i = 0 then a else 0) 0

/-- Both phases retain the same state. A changed right derivative still changes
pressure, and its normal-stress contribution has the opposite sign.
-/
theorem equal_state_nonzero_pressure (phase : Fin 2) :
    (StoredPressureObservation.rawPressure PhysicalScaling.Examples.parameters
      PhysicalScaling.Examples.direction (1/2) (fun _ => onlyFirst 0) (fun _ => onlyFirst 1)) phase -
      (StoredPressureObservation.rawPressure PhysicalScaling.Examples.parameters
        PhysicalScaling.Examples.direction (1/2) (fun _ => onlyFirst 0) (fun _ => onlyFirst 0)) phase = -3/200 ∧
    (StoredPressureObservation.rawNormalStress PhysicalScaling.Examples.parameters
      PhysicalScaling.Examples.direction (1/2) (fun _ => onlyFirst 0) (fun _ => onlyFirst 1)) phase -
      (StoredPressureObservation.rawNormalStress PhysicalScaling.Examples.parameters
        PhysicalScaling.Examples.direction (1/2) (fun _ => onlyFirst 0) (fun _ => onlyFirst 0)) phase = 3/200 := by
  obtain ⟨pressure, stress⟩ := StoredPressureObservation.same_state_unequal_rates
    PhysicalScaling.Examples.parameters PhysicalScaling.Examples.direction (1/2)
    (fun _ => onlyFirst 0) (fun _ => onlyFirst 0) (fun _ => onlyFirst 1)
  have pressure_value := congrArg (fun v : PhaseVector => v phase) pressure
  have stress_value := congrArg (fun v : PhaseVector => v phase) stress
  simp only [PiLp.sub_apply, PiLp.neg_apply] at pressure_value stress_value
  have value : (StoredPressureObservation.rawPressure PhysicalScaling.Examples.parameters
      PhysicalScaling.Examples.direction (1/2) (fun _ => onlyFirst 0) (fun _ => onlyFirst 1)) phase -
      (StoredPressureObservation.rawPressure PhysicalScaling.Examples.parameters
        PhysicalScaling.Examples.direction (1/2) (fun _ => onlyFirst 0) (fun _ => onlyFirst 0)) phase = -3/200 := by
    rw [pressure_value]
    norm_num [FiniteObservation.slopeRow, FiniteObservation.row, FiniteObservation.slopeCoefficients,
      FiniteObservation.slope, dotProduct, Fintype.sum_sum_type, onlyFirst, state,
      mul_ite, Finset.sum_ite_eq', IntegratedLegendre.basis, IntegratedLegendre.poloidal, beta0,
      realPolynomial, PhysicalScaling.Examples.parameters, PhysicalScaling.Examples.direction,
      Parameters.waveSquare, FreeSurfaceModeFamily.waveSquare]
  exact ⟨value, by rw [stress_value, value]; norm_num⟩

/-- Nonzero, asymmetric component controls exercise the new combined interface.
The hypotheses specify observations, not a fabricated native execution.
-/
theorem asymmetric_combined_switch (transfer : Transfer) (successor : Receipt)
    (handoff : SuccessorMatches transfer successor)
    (admitted : FreeSurfaceResponseSource.Admission.AdmittedPrefix
      transfer.previous.operator.«parameters».bits 6) (mode : Fin 3) (r : ℝ)
    (pressure : discardedPressure transfer (parameters transfer admitted) mode r =
      WithLp.toLp 2 (![2, 5] : Fin 2 → ℝ))
    (stress : discardedStress transfer (parameters transfer admitted) mode r =
      WithLp.toLp 2 (![7, 11] : Fin 2 → ℝ))
    (rate : signedRateJump transfer successor (parameters transfer admitted) mode r =
      WithLp.toLp 2 (![3, 13] : Fin 2 → ℝ)) :
    pressureJump transfer successor (parameters transfer admitted) mode r =
        WithLp.toLp 2 (![-5, -18] : Fin 2 → ℝ) ∧
      stressJump transfer successor (parameters transfer admitted) mode r =
        WithLp.toLp 2 (![-4, 2] : Fin 2 → ℝ) := by
  obtain ⟨pressureEq, stressEq⟩ := switch_identity transfer successor handoff admitted mode r
  rw [pressure, rate] at pressureEq
  rw [stress, rate] at stressEq
  constructor
  · rw [pressureEq]
    apply PiLp.ext
    intro phase
    fin_cases phase <;> norm_num
  · rw [stressEq]
    apply PiLp.ext
    intro phase
    fin_cases phase <;> norm_num

end
end Navier.FreeSurfaceResponseDetail.Regressions

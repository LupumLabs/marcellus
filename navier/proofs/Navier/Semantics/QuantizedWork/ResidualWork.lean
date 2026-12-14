import Navier.Semantics.RadauTank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A recorded scalar Radau step can be checked without trusting the solver's
convergence flag. Stage and endpoint defects enter the actual storage balance
with their signs. The endpoint here is the ordinary result, before any repair. -/

namespace Navier.Semantics.QuantizedWork

set_option autoImplicit false

open RadauTank (StageWaves energy)

structure RecordedStep where
  duration : ℚ
  positive : 0 < duration
  start : ℚ
  inputs : StageWaves
  stages : StageWaves
  finish : ℚ

namespace RecordedStep

def slopes (step : RecordedStep) : StageWaves :=
  fun i => step.inputs i - step.stages i

def tableauStages (step : RecordedStep) : StageWaves :=
  ![step.start + step.duration * (5 / 12 * step.slopes 0 - 1 / 12 * step.slopes 1),
    step.start + step.duration * (3 / 4 * step.slopes 0 + 1 / 4 * step.slopes 1)]

def stageResidual (step : RecordedStep) (i : Fin 2) : ℚ :=
  step.stages i - step.tableauStages i

def endpointResidual (step : RecordedStep) : ℚ :=
  step.finish - step.tableauStages 1

def signedWork (step : RecordedStep) : ℚ :=
  energy step.duration step.stages - energy step.duration step.inputs

def dissipation (step : RecordedStep) : ℚ :=
  energy step.duration step.slopes +
    step.duration ^ 2 / 16 * (step.slopes 0 - step.slopes 1) ^ 2

def residualWork (step : RecordedStep) : ℚ :=
  -2 * step.duration *
    (3 / 4 * (step.stageResidual 0 * step.slopes 0) +
      1 / 4 * (step.stageResidual 1 * step.slopes 1)) +
    2 * step.tableauStages 1 * step.endpointResidual + step.endpointResidual ^ 2

private theorem energy_eq (s : ℚ) (waves : StageWaves) :
    energy s waves = s * (3 / 4 * waves 0 ^ 2 + 1 / 4 * waves 1 ^ 2) := rfl

theorem storage_work_eq (step : RecordedStep) :
    step.finish ^ 2 - step.start ^ 2 + step.signedWork =
      step.residualWork - step.dissipation := by
  simp only [signedWork, residualWork, dissipation, endpointResidual, stageResidual,
    tableauStages, slopes, energy_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The actual residual must be covered by actual ordinary dissipation. -/
theorem passive_iff (step : RecordedStep) :
    step.finish ^ 2 - step.start ^ 2 + step.signedWork ≤ 0 ↔
      step.residualWork ≤ step.dissipation := by
  rw [step.storage_work_eq, sub_nonpos]

theorem dissipation_nonneg (step : RecordedStep) : 0 ≤ step.dissipation :=
  add_nonneg (RadauTank.energy_nonneg step.positive.le _)
    (mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (sq_nonneg _))

theorem passive_of_directional_stage_residuals (step : RecordedStep)
    (end_exact : step.endpointResidual = 0)
    (first : 0 ≤ step.stageResidual 0 * step.slopes 0)
    (last : 0 ≤ step.stageResidual 1 * step.slopes 1) :
    step.finish ^ 2 - step.start ^ 2 + step.signedWork ≤ 0 := by
  refine step.passive_iff.mpr (le_trans ?_ step.dissipation_nonneg)
  have product := mul_nonneg step.positive.le (add_nonneg
    (mul_nonneg (by norm_num : (0 : ℚ) ≤ 3 / 4) first)
    (mul_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 4) last))
  unfold residualWork
  rw [end_exact]
  linarith only [product]

end RecordedStep

/-- A recorded endpoint defect can add storage even with stationary stages. -/
def stationaryStagesWithEndpointDefect (error : ℚ) : RecordedStep :=
  ⟨1 / 8, by norm_num, 1, ![1, 1], ![1, 1], 1 + error⟩

theorem endpoint_defect_controls {error : ℚ} (positive : 0 < error) :
    let step := stationaryStagesWithEndpointDefect error
    (∀ i, step.stageResidual i = 0) ∧ step.endpointResidual = error ∧
      step.signedWork = 0 ∧ 0 < step.finish ^ 2 - step.start ^ 2 + step.signedWork := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [stationaryStagesWithEndpointDefect, RecordedStep.stageResidual,
      RecordedStep.tableauStages, RecordedStep.slopes]
  · norm_num [stationaryStagesWithEndpointDefect, RecordedStep.endpointResidual,
      RecordedStep.tableauStages, RecordedStep.slopes]
  · simp [stationaryStagesWithEndpointDefect, RecordedStep.signedWork]
  · simp only [stationaryStagesWithEndpointDefect, RecordedStep.signedWork, sub_self, add_zero]
    nlinarith only [positive, sq_nonneg error]

end Navier.Semantics.QuantizedWork

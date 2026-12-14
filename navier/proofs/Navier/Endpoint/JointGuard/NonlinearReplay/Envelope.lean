import Navier.Endpoint.JointGuard.NonlinearReplay.Forcing
import Navier.Endpoint.JointGuard.NonlinearReplay.Stopping

/-! The time budget follows the same accepted forcing and remap route. -/

noncomputable section

namespace Navier.Endpoint.JointGuard.NonlinearReplay.ForcingRun

/-- Only Euler intervals advance physical time. A remap records another
representation at the same elapsed time. -/
def elapsed : {mesh : VolumeMesh} → ForcingRun mesh → ℝ
  | _, .start _ => 0
  | _, .step prior data => prior.elapsed + data.duration
  | _, .remap prior _ => prior.elapsed

theorem elapsed_nonneg {mesh : VolumeMesh} (run : ForcingRun mesh) : 0 ≤ run.elapsed := by
  induction run with
  | start => exact le_refl _
  | step _ data ih => exact add_nonneg ih data.duration_nonneg
  | remap _ _ ih => exact ih

/-- Each admitted Euler face bound uses the numerical tube at the beginning of
its actual elapsed interval. At a remap, this contract follows the predecessor. -/
def RespectsTube : {mesh : VolumeMesh} → ForcingRun mesh → Prop
  | _, .start _ => True
  | _, .step prior data => prior.RespectsTube ∧
    data.faceBound ≤ (1 / 20) * faceRate (tubeRadius prior.elapsed) + fluxRounding
  | _, .remap prior _ => prior.RespectsTube

theorem scaled_budget_le {mesh : VolumeMesh} (run : ForcingRun mesh) (accept : run.RespectsTube) :
    (3 / 16 : ℝ) * run.budget ≤ differenceForcingBudget run.elapsed := by
  induction run with
  | start => norm_num [budget, elapsed]
  | step prior data ih =>
    have recorded : prior.RespectsTube ∧
        data.faceBound ≤ (1 / 20) * faceRate (tubeRadius prior.elapsed) + fluxRounding := accept
    have thisStep := mul_le_mul_of_nonneg_left recorded.2
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 16) data.duration_nonneg)
    have increment := forcing_step_le_budget_increment prior.elapsed_nonneg data.duration_nonneg
    change (3 / 16 : ℝ) * (prior.budget + data.duration * data.faceBound) ≤
      differenceForcingBudget (prior.elapsed + data.duration)
    linarith only [ih recorded.1, thisStep, increment]
  | remap prior _ ih => exact ih accept

/-- Every prefix, including a truncated final Euler interval and either remesh
trace, has a budget at its own physical query time. -/
theorem abs_observed_difference_le {mesh : VolumeMesh} (run : ForcingRun mesh)
    (accepted : run.RespectsTube) (density : mesh.Cell → ℝ)
    (variation : interiorVariation density ≤ 3 / 16) :
    |observeDensity mesh.volume density run.error| ≤ differenceForcingBudget run.elapsed :=
  (run.abs_observe_error_le density).trans
    ((mul_le_mul_of_nonneg_right variation run.budget_nonneg).trans (run.scaled_budget_le accepted))

theorem abs_observed_leading_le {mesh : VolumeMesh} (run : ForcingRun mesh)
    (accepted : run.RespectsTube) (density : mesh.Cell → ℝ)
    (variation : interiorVariation density ≤ 1) :
    |observeDensity mesh.volume density run.error| ≤ (16 / 3) * differenceForcingBudget run.elapsed := by
  have normalized : run.budget ≤ (16 / 3) * differenceForcingBudget run.elapsed := by
    linarith only [run.scaled_budget_le accepted]
  have bound := mul_le_mul_of_nonneg_right variation run.budget_nonneg
  rw [one_mul] at bound
  exact (run.abs_observe_error_le density).trans (bound.trans normalized)

theorem abs_bracket_difference_le {mesh : VolumeMesh} (run : ForcingRun mesh)
    (accepted : run.RespectsTube) (density : mesh.Cell → ℝ)
    (variation : interiorVariation density ≤ 3 / 16) (before : run.elapsed ≤ 5 / 8) :
    |observeDensity mesh.volume density run.error| ≤ differenceForcingBudget (5 / 8) :=
  (run.abs_observed_difference_le accepted density variation).trans
    (differenceForcingBudget_monotoneOn run.elapsed_nonneg (by norm_num [Set.mem_Ici]) before)

end Navier.Endpoint.JointGuard.NonlinearReplay.ForcingRun

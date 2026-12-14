import Navier.FreeSurfaceResponseDetail.Polynomial

/-! Exact continuous-time height semantics of an original captured row.

The normalized coordinate is an exact real value, including an admitted dyadic
binary64 time word. It is not snapped to a rational collocation node. Physical
elapsed time uses the row's original duration, independently of stored clocks.
-/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponse.CatalogueObservation.Temporal

open Navier.FreeSurfaceResponseDetail
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

local instance : NeZero (2#usize).val := ⟨by decide⟩

def eulerHeight (a₀ a₁ theta : ℝ) : ℝ := (1 - theta) * a₀ + theta * a₁

def radauHeight (a₀ a₁ a₂ theta : ℝ) : ℝ :=
  (1 - 4 * theta + 3 * theta ^ 2) * a₀ +
    (9 / 2) * theta * (1 - theta) * a₁ +
    (1 / 2) * theta * (3 * theta - 1) * a₂

theorem height_euler (row : RowWords) (theta : ℝ) (method : row.temporal.stages.val = 1) :
    heightValue row theta = eulerHeight (wordValue row.source_height.val)
      (wordValue (entry row.stage_height 0).val) theta := by
  simp [heightValue, heightCoefficients, temporalCoefficients, method,
    ResidualMoments.path, ResidualMoments.eulerCoefficients, Fin.sum_univ_three, eulerHeight]
  ring

theorem height_radau (row : RowWords) (theta : ℝ) (method : row.temporal.stages.val ≠ 1) :
    heightValue row theta = radauHeight (wordValue row.source_height.val)
      (wordValue (entry row.stage_height 0).val) (wordValue (entry row.stage_height 1).val) theta := by
  simp [heightValue, heightCoefficients, temporalCoefficients, method,
    ResidualMoments.path, ResidualMoments.radauCoefficients, Fin.sum_univ_three, radauHeight]
  ring

theorem height_formula (row : RowWords) (theta : ℝ) :
    heightValue row theta =
      if row.temporal.stages.val = 1 then
        eulerHeight (wordValue row.source_height.val) (wordValue (entry row.stage_height 0).val) theta
      else radauHeight (wordValue row.source_height.val)
        (wordValue (entry row.stage_height 0).val) (wordValue (entry row.stage_height 1).val) theta := by
  by_cases method : row.temporal.stages.val = 1
  · rw [if_pos method]
    exact height_euler row theta method
  · rw [if_neg method]
    exact height_radau row theta method

def elapsed (row : RowWords) (theta : ℝ) : ℝ := duration row * theta
def chart (row : RowWords) (time : ℝ) : ℝ := time / duration row
def physicalHeight (row : RowWords) (time : ℝ) : ℝ := heightValue row (chart row time)

theorem elapsed_original (row : RowWords) (theta : ℝ) :
    elapsed row theta = wordValue row.duration.val * theta := rfl

theorem chart_elapsed (row : RowWords) (theta : ℝ) (positive : 0 < duration row) :
    chart row (elapsed row theta) = theta := by
  unfold chart elapsed
  exact mul_div_cancel_left₀ theta positive.ne'

theorem physicalHeight_elapsed (row : RowWords) (theta : ℝ) (positive : 0 < duration row) :
    physicalHeight row (elapsed row theta) = heightValue row theta := by
  unfold physicalHeight
  rw [chart_elapsed row theta positive]

end
end Navier.FreeSurfaceResponse.CatalogueObservation.Temporal

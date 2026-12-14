import Navier.Channel3.Certificate.WallProjection
import Navier.Channel3.Certificate.WallFinite

/-! Independent rational rows, thin walls and a solenoidal noncommutation control. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.WallRegressions

open FaceTable SourceRegressions CenteredRegressionEvaluation PressureEvaluation
open CenteredSelectors CenteredCoordinates CenteredIncidence WallOperators WallFinite
noncomputable section

theorem positive_cast (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (r : Axis3 → ℝ≥0) (words : Axis3 → ℚ) (same : ∀ direction, (r direction : ℝ) = (words direction : ℝ))
    (u : Nat → ℚ) (face : Faces grid) :
    viscousMap grid admitted r (lift grid u) face = (qPositive grid words u face.val : ℝ) := by
  rw [viscous_row, viscous_cast grid admitted r words same]
  exact (Rat.cast_neg _).symm

theorem raw_complete_noncubic (face : Faces noncubicLayout) :
    viscousMap noncubicLayout noncubic_layout_admitted rate (lift noncubicLayout quadratic) face =
      (manualRow noncubicLayout qRate quadratic face.val : ℝ) := by
  rw [positive_cast _ _ _ _ rate_exact, complete_rows.1]

theorem raw_complete_thin :
    (∀ face : Faces thinOne, viscousMap thinOne thin_one_admitted rate (lift thinOne quadratic) face =
      (manualRow thinOne qRate quadratic face.val : ℝ)) ∧
    (∀ face : Faces thinTwo, viscousMap thinTwo thin_two_admitted rate (lift thinTwo quadratic) face =
      (manualRow thinTwo qRate quadratic face.val : ℝ)) := by
  constructor
  · intro face
    rw [positive_cast _ _ _ _ rate_exact, complete_rows.2.1]
  · intro face
    rw [positive_cast _ _ _ _ rate_exact, complete_rows.2.2]

theorem pressure_cast (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (r : Axis3 → ℝ≥0) (words : Axis3 → ℚ) (same : ∀ direction, (r direction : ℝ) = (words direction : ℝ))
    (q : Nat → ℚ) (cell : Cells grid) :
    pressureRateMap grid admitted r (pressureLift grid q) cell = (qPressure grid words q cell.val : ℝ) := by
  have unit_exact (direction : Axis3) : (unit direction : ℝ) = (qUnit direction : ℝ) := by
    simp only [unit, qUnit, NNReal.coe_one, Rat.cast_one]
  have gradient : faceRateMap grid admitted r (PressureGraph.gradientMap grid admitted unit (pressureLift grid q)) =
      lift grid (fun face => words (componentAt grid face) * qGradient grid qUnit q face) := by
    funext face
    change (r (axis grid admitted face) : ℝ) * (FaceTable.model grid admitted unit).gradient (pressureLift grid q) face = _
    rw [gradient_cast grid admitted unit qUnit unit_exact, (block_description grid admitted face).1, same]
    simp only [CenteredRegressionEvaluation.lift, Rat.cast_mul]
  change -(PressureGraph.divergenceMap grid admitted unit
    (faceRateMap grid admitted r (PressureGraph.gradientMap grid admitted unit (pressureLift grid q))) cell) = _
  rw [gradient]
  change -(FaceTable.model grid admitted unit).divergence (lift grid _) cell = _
  rw [divergence_cast grid admitted unit qUnit unit_exact]
  exact (Rat.cast_neg _).symm

theorem all_nine_source (component direction : Fin 3) :
    Gather.jump noncubicLayout (lift noncubicLayout quadratic) (origin component)
        (Viscosity.neighbor noncubicLayout noncubic_layout_admitted (origin component) (SourceBridge.axisOf direction)) =
      (forwardNumber component direction : ℝ) ∧
    Gather.jump noncubicLayout (lift noncubicLayout quadratic) (origin component)
        (Gather.backward noncubicLayout noncubic_layout_admitted (origin component) (SourceBridge.axisOf direction)) =
      (backwardNumber component direction : ℝ) := by
  rw [forward_jump_cast, backward_jump_cast,
    (all_nine_numbers component direction).1, (all_nine_numbers component direction).2]
  exact ⟨rfl, rfl⟩

theorem raw_pressure_weight_control :
    pressureRateMap thinTwo thin_two_admitted rate (pressureLift thinTwo (normalD thinTwo)) ⟨0, by decide⟩ = 42 := by
  rw [pressure_cast _ _ _ _ rate_exact, thin_two_rows.2.2.2.2.1]
  norm_num

theorem counter_viscous :
    viscousMap PressureFinite.grid PressureFinite.admitted rate (lift PressureFinite.grid counter) =
      lift PressureFinite.grid counterB := by
  funext face
  rw [positive_cast _ _ _ _ rate_exact, counter_rows.1]
  rfl

theorem counter_source_solenoidal :
    PressureGraph.SourceSolenoidal PressureFinite.grid PressureFinite.admitted spacings (lift PressureFinite.grid counter) := by
  intro cell
  rw [divergence_cast _ _ _ _ coefficients_exact, counter_rows.2]
  norm_num

theorem source_noncommutation :
    PressureGraph.divergenceMap PressureFinite.grid PressureFinite.admitted spacings
      (viscousMap PressureFinite.grid PressureFinite.admitted rate (lift PressureFinite.grid counter)) ⟨0, by decide⟩ = 84 := by
  rw [counter_viscous]
  change (FaceTable.model _ _ _).divergence (lift _ counterB) _ = _
  rw [divergence_cast _ _ _ _ coefficients_exact, counter_numbers.1]
  norm_num

theorem independent_work :
    pair PressureFinite.grid (lift PressureFinite.grid counter)
        (viscousMap PressureFinite.grid PressureFinite.admitted rate (lift PressureFinite.grid counter)) = 2028 ∧
    squaredNorm PressureFinite.grid (lift PressureFinite.grid counter) = 78 ∧
    squaredNorm PressureFinite.grid (viscousMap PressureFinite.grid PressureFinite.admitted rate (lift PressureFinite.grid counter)) = 55644 := by
  rw [counter_viscous]
  change (∑ face, lift PressureFinite.grid counter face * lift PressureFinite.grid counterB face) = _ ∧
    (∑ face, lift PressureFinite.grid counter face ^ 2) = _ ∧ (∑ face, lift PressureFinite.grid counterB face ^ 2) = _
  rw [PressureEvaluation.pair_cast, face_squared_cast, face_squared_cast,
    counter_numbers.2.2.2.1, counter_numbers.2.2.1, counter_numbers.2.2.2.2]
  norm_num

theorem exact_bound_constants :
    WallGap.lambdaL thinOne rate = 28 ∧ WallGap.delta thinOne rate = 0 ∧
    WallGap.lambdaL thinTwo rate = 7 ∧ WallGap.delta thinTwo rate = 21 / 2 ∧
    WallGap.Lambda rate = 40 := by
  norm_num [WallGap.lambdaL, WallGap.delta, WallGap.Lambda, rate, thinOne, thinTwo,
    triple, ny, component, Std.Array.make]

end
end Navier.Channel3.Certificate.WallRegressions

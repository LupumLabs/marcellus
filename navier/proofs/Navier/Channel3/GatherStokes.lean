import Navier.Channel3.Gather
import Navier.Channel3.RadauStokes

/-! Full BE/Radau accounts whose residuals use the actual source two-query
real gather. This bridge uses the proved neighbor inverse/gather identity;
native floating evaluations and coupled LU/FFT solves remain separate. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

namespace Navier.Channel3.GatherStokes

open FaceTable Semantics
noncomputable section

def backwardResidual (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old u force : Stokes.Velocity grid) (pressure : Stokes.Pressure grid) : Stokes.Velocity grid :=
  fun face => (u face - old face) / dt - Gather.gather grid admitted rate u face +
    (FaceTable.model grid admitted c).gradient pressure face - force face

def backwardResidualWork (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (old u force : Stokes.Velocity grid) (pressure : Stokes.Pressure grid) : ℝ :=
  volume * dt * TransientStokes.dot u (backwardResidual grid admitted c rate dt old u force pressure)

theorem backward_residual_eq (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old u force : Stokes.Velocity grid) (pressure : Stokes.Pressure grid) :
    backwardResidual grid admitted c rate dt old u force pressure = Stokes.residual grid admitted c rate dt old u force pressure := by
  funext face
  rw [Stokes.original_residual]
  simp only [backwardResidual, Gather.gather_eq_scatter]

/-- Exact signed account for the source-query gather, retaining both walls. -/
theorem backwardEuler_account (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (nonzero : dt ≠ 0)
    (old u force : Stokes.Velocity grid) (pressure : Stokes.Pressure grid) :
    Stokes.energy grid volume u - Stokes.energy grid volume old + Stokes.temporalLoss grid volume old u +
      Stokes.interiorLoss grid admitted rate volume dt u + Stokes.wallLoss grid admitted rate volume dt u true +
      Stokes.wallLoss grid admitted rate volume dt u false - Stokes.externalWork grid volume dt u force -
      backwardResidualWork grid admitted c rate volume dt old u force pressure -
      Stokes.pressureWork grid admitted c volume dt u pressure = 0 := by
  simpa only [backwardResidualWork, backward_residual_eq, Stokes.residualWork] using
    Stokes.backwardEuler_account grid admitted c rate volume dt nonzero old u force pressure

def radauResidual (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Stokes.Velocity grid)
    (stages forces : RadauStokes.Stages grid) (pressures : RadauStokes.Pressures grid) (stage : Fin 2) : Stokes.Velocity grid :=
  fun face => RadauWork.derivative dt old stages stage face - Gather.gather grid admitted rate (stages stage) face +
    (FaceTable.model grid admitted c).gradient (pressures stage) face - forces stage face

def radauScaledResidual (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Stokes.Velocity grid)
    (stages forces : RadauStokes.Stages grid) (pressures : RadauStokes.Pressures grid) (stage : Fin 2) : Stokes.Velocity grid :=
  fun face => RadauWork.numerator old stages stage face + 2 * dt *
    (-Gather.gather grid admitted rate (stages stage) face +
      (FaceTable.model grid admitted c).gradient (pressures stage) face - forces stage face)

def radauResidualWork (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (old : Stokes.Velocity grid)
    (stages forces : RadauStokes.Stages grid) (pressures : RadauStokes.Pressures grid) : ℝ :=
  volume / 2 * RadauWork.weighted (fun stage => ∑ face,
    stages stage face * radauScaledResidual grid admitted c rate dt old stages forces pressures stage face)

theorem radau_residual_eq (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Stokes.Velocity grid)
    (stages forces : RadauStokes.Stages grid) (pressures : RadauStokes.Pressures grid) (stage : Fin 2) :
    radauResidual grid admitted c rate dt old stages forces pressures stage =
      RadauStokes.residual grid admitted c rate dt old stages forces pressures stage := by
  funext face
  simp only [radauResidual, RadauStokes.residual, RadauWork.residual, Gather.gather_eq_scatter]

theorem radau_scaled_residual_eq (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Stokes.Velocity grid)
    (stages forces : RadauStokes.Stages grid) (pressures : RadauStokes.Pressures grid) (stage : Fin 2) :
    radauScaledResidual grid admitted c rate dt old stages forces pressures stage =
      RadauStokes.scaledResidual grid admitted c rate dt old stages forces pressures stage := by
  funext face
  simp only [radauScaledResidual, RadauStokes.scaledResidual, RadauWork.scaledResidual, Gather.gather_eq_scatter]

theorem radau_work_eq (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (old : Stokes.Velocity grid)
    (stages forces : RadauStokes.Stages grid) (pressures : RadauStokes.Pressures grid) :
    radauResidualWork grid admitted c rate volume dt old stages forces pressures =
      RadauStokes.residualWork grid admitted c rate volume dt old stages forces pressures := by
  simp only [radauResidualWork, radau_scaled_residual_eq, RadauStokes.scaledResidual,
    RadauStokes.residualWork, RadauWork.residualWork]

/-- The exact real source gather account uses original u0, two distinct forces,
and two distinct physical pressures. No solve or continuity premise supplies it. -/
theorem radau_account (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (old : Stokes.Velocity grid)
    (stages forces : RadauStokes.Stages grid) (pressures : RadauStokes.Pressures grid) :
    RadauWork.energy volume (stages 1) - RadauWork.energy volume old + RadauWork.temporalLoss volume old stages +
      RadauStokes.interiorLoss grid admitted rate volume dt stages + RadauStokes.wallLoss grid admitted rate volume dt stages true +
      RadauStokes.wallLoss grid admitted rate volume dt stages false - RadauStokes.externalWork grid volume dt stages forces -
      radauResidualWork grid admitted c rate volume dt old stages forces pressures -
      RadauStokes.pressureWork grid admitted c volume dt stages pressures = 0 := by
  rw [radau_work_eq]
  exact RadauStokes.radau_account grid admitted c rate volume dt old stages forces pressures

theorem radau_unscaled_work (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (nonzero : dt ≠ 0) (old : Stokes.Velocity grid)
    (stages forces : RadauStokes.Stages grid) (pressures : RadauStokes.Pressures grid) :
    radauResidualWork grid admitted c rate volume dt old stages forces pressures = volume * dt * RadauWork.weighted
      (fun stage => ∑ face, stages stage face * radauResidual grid admitted c rate dt old stages forces pressures stage face) := by
  simp only [radau_work_eq, radau_residual_eq]
  exact RadauStokes.residual_work_eq grid admitted c rate volume dt nonzero old stages forces pressures

end
end Navier.Channel3.GatherStokes

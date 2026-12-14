import Navier.Channel3.Stokes
import Navier.Channel3.RadauWork

/-! The inverse-stage Radau identities instantiated on the actual compact
source incidence, neighbor and separately tagged wall tables. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

namespace Navier.Channel3.RadauStokes

open FaceTable Semantics
noncomputable section

abbrev Stages (grid : ChannelLayout3) := RadauWork.Stages grid.faces.val
abbrev Pressures (grid : ChannelLayout3) := RadauWork.Pressures grid.cells.val

def residual (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Stokes.Velocity grid)
    (stages forces : Stages grid) (pressures : Pressures grid) (stage : Fin 2) : Stokes.Velocity grid :=
  RadauWork.residual (Viscosity.model grid admitted rate) (FaceTable.model grid admitted c)
    dt old stages forces pressures stage

def scaledResidual (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Stokes.Velocity grid)
    (stages forces : Stages grid) (pressures : Pressures grid) (stage : Fin 2) : Stokes.Velocity grid :=
  RadauWork.scaledResidual (Viscosity.model grid admitted rate) (FaceTable.model grid admitted c)
    dt old stages forces pressures stage

def interiorLoss (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (volume dt : ℝ) (stages : Stages grid) : ℝ :=
  RadauWork.interiorLoss (Viscosity.model grid admitted rate) volume dt stages

def wallLoss (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (volume dt : ℝ) (stages : Stages grid) (lower : Bool) : ℝ :=
  volume * dt * RadauWork.weighted (fun stage => Viscosity.wallDissipation grid admitted rate (stages stage) lower)

def externalWork (grid : ChannelLayout3) (volume dt : ℝ) (stages forces : Stages grid) : ℝ :=
  RadauWork.externalWork volume dt stages forces

def residualWork (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (old : Stokes.Velocity grid)
    (stages forces : Stages grid) (pressures : Pressures grid) : ℝ :=
  RadauWork.residualWork (Viscosity.model grid admitted rate) (FaceTable.model grid admitted c)
    volume dt old stages forces pressures

def pressureWork (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (volume dt : ℝ) (stages : Stages grid) (pressures : Pressures grid) : ℝ :=
  RadauWork.pressureWork (FaceTable.model grid admitted c) volume dt stages pressures

theorem scaled_residual_eq (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (nonzero : dt ≠ 0) (old : Stokes.Velocity grid)
    (stages forces : Stages grid) (pressures : Pressures grid) (stage : Fin 2) :
    scaledResidual grid admitted c rate dt old stages forces pressures stage =
      fun face => 2 * dt * residual grid admitted c rate dt old stages forces pressures stage face :=
  RadauWork.scaledResidual_eq _ _ dt nonzero old stages forces pressures stage

/-- H-work equals dt times the full unscaled residual work in exact arithmetic. -/
theorem residual_work_eq (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (nonzero : dt ≠ 0) (old : Stokes.Velocity grid)
    (stages forces : Stages grid) (pressures : Pressures grid) :
    residualWork grid admitted c rate volume dt old stages forces pressures =
      volume * dt * RadauWork.weighted (fun stage => ∑ face,
        stages stage face * residual grid admitted c rate dt old stages forces pressures stage face) := by
  unfold residualWork RadauWork.residualWork
  simp_rw [RadauWork.scaledResidual_eq _ _ dt nonzero]
  have factor (stage : Fin 2) :
      (∑ face, stages stage face * (2 * dt * RadauWork.residual
        (Viscosity.model grid admitted rate) (FaceTable.model grid admitted c) dt old stages forces pressures stage face)) =
        2 * dt * (∑ face, stages stage face * RadauWork.residual
          (Viscosity.model grid admitted rate) (FaceTable.model grid admitted c) dt old stages forces pressures stage face) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro face _
    ring
  simp_rw [factor]
  simp only [RadauWork.weighted, residual]
  ring

/-- All wall and pressure terms survive unless the actual relevant hypotheses
vanish; the two stages retain distinct forces and physical pressures. -/
theorem radau_account (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (old : Stokes.Velocity grid)
    (stages forces : Stages grid) (pressures : Pressures grid) :
    RadauWork.energy volume (stages 1) - RadauWork.energy volume old +
      RadauWork.temporalLoss volume old stages + interiorLoss grid admitted rate volume dt stages +
      wallLoss grid admitted rate volume dt stages true + wallLoss grid admitted rate volume dt stages false -
      externalWork grid volume dt stages forces - residualWork grid admitted c rate volume dt old stages forces pressures -
      pressureWork grid admitted c volume dt stages pressures = 0 := by
  have account := RadauWork.radau_account (Viscosity.model grid admitted rate)
    (FaceTable.model grid admitted c) volume dt old stages forces pressures
  have split : RadauWork.viscousLoss (Viscosity.model grid admitted rate) volume dt stages =
      interiorLoss grid admitted rate volume dt stages + wallLoss grid admitted rate volume dt stages true +
        wallLoss grid admitted rate volume dt stages false := by
    simp only [RadauWork.viscousLoss, interiorLoss, RadauWork.interiorLoss, wallLoss,
      RadauWork.weighted, Viscosity.dissipation_split]
    ring
  simpa only [split, externalWork, residualWork, pressureWork, add_assoc] using account

theorem unforced_decay (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (positive_volume : 0 ≤ volume) (positive_dt : 0 ≤ dt)
    (old : Stokes.Velocity grid) (stages : Stages grid) (pressures : Pressures grid)
    (solved : ∀ stage face, scaledResidual grid admitted c rate dt old stages 0 pressures stage face = 0)
    (closed : ∀ stage cell, (FaceTable.model grid admitted c).divergence (stages stage) cell = 0) :
    RadauWork.energy volume (stages 1) ≤ RadauWork.energy volume old :=
  RadauWork.unforced_decay (Viscosity.model grid admitted rate) (FaceTable.model grid admitted c)
    volume dt positive_volume positive_dt old stages pressures
    (by intro stage; funext cell; exact closed stage cell)
    (by intro stage; funext face; exact solved stage face)

end
end Navier.Channel3.RadauStokes

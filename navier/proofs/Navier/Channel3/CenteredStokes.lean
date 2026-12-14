import Navier.Channel3.CenteredMomentum
import Navier.Channel3.GatherStokes

/-! Full original-source centered BE/Radau accounts. Effective-force
substitution is only algebra: residuals retain candidate C, old, original f/p. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.CenteredStokes

open FaceTable CenteredTransport
noncomputable section

def effectiveForce (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u force : Stokes.Velocity grid) : Stokes.Velocity grid :=
  fun face => force face - convection grid admitted c u face

def residual (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old u force : Stokes.Velocity grid) (pressure : Stokes.Pressure grid) : Stokes.Velocity grid :=
  fun face => (u face - old face) / dt + convection grid admitted c u face -
    Gather.gather grid admitted rate u face + (FaceTable.model grid admitted c).gradient pressure face - force face

def residualWork (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (old u force : Stokes.Velocity grid) (pressure : Stokes.Pressure grid) : ℝ :=
  volume * dt * ∑ face, u face * residual grid admitted c rate dt old u force pressure face

def divergenceWork (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (volume dt : ℝ) (u : Stokes.Velocity grid) : ℝ :=
  volume * dt / 2 * ∑ face, u face ^ 2 *
    (((FaceTable.model grid admitted c).divergence u (tail grid admitted face) +
      (FaceTable.model grid admitted c).divergence u (head grid admitted face)) / 2)

theorem linear_residual (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old u force : Stokes.Velocity grid) (pressure : Stokes.Pressure grid) :
    GatherStokes.backwardResidual grid admitted c rate dt old u (effectiveForce grid admitted c u force) pressure =
      residual grid admitted c rate dt old u force pressure := by
  funext face
  simp only [GatherStokes.backwardResidual, effectiveForce, residual]
  ring

theorem linear_residual_work (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (old u force : Stokes.Velocity grid) (pressure : Stokes.Pressure grid) :
    GatherStokes.backwardResidualWork grid admitted c rate volume dt old u (effectiveForce grid admitted c u force) pressure =
      residualWork grid admitted c rate volume dt old u force pressure := by
  simp only [GatherStokes.backwardResidualWork, residualWork, linear_residual, Semantics.TransientStokes.dot]

theorem divergence_work_eq (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (volume dt : ℝ) (u : Stokes.Velocity grid) :
    divergenceWork grid admitted c volume dt u = volume * dt * ∑ face, u face * convection grid admitted c u face := by
  unfold divergenceWork
  rw [← CenteredDivergence.energy_work grid admitted c u]
  ring

theorem effective_work (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (volume dt : ℝ) (u force : Stokes.Velocity grid) :
    Stokes.externalWork grid volume dt u (effectiveForce grid admitted c u force) =
      Stokes.externalWork grid volume dt u force - divergenceWork grid admitted c volume dt u := by
  rw [divergence_work_eq]
  simp only [Stokes.externalWork, Semantics.TransientStokes.dot, effectiveForce, mul_sub, sum_sub_distrib]

/-- Signed arbitrary-candidate BE account with actual nonlinear gather,
independent rates, both viscous walls and nonzero divergence/residual work. -/
theorem backwardEuler_account (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (nonzero : dt ≠ 0)
    (old u force : Stokes.Velocity grid) (pressure : Stokes.Pressure grid) :
    Stokes.energy grid volume u - Stokes.energy grid volume old + Stokes.temporalLoss grid volume old u +
      Stokes.interiorLoss grid admitted rate volume dt u + Stokes.wallLoss grid admitted rate volume dt u true +
      Stokes.wallLoss grid admitted rate volume dt u false + divergenceWork grid admitted c volume dt u -
      Stokes.externalWork grid volume dt u force - residualWork grid admitted c rate volume dt old u force pressure -
      Stokes.pressureWork grid admitted c volume dt u pressure = 0 := by
  have account := GatherStokes.backwardEuler_account grid admitted c rate volume dt nonzero old u
    (effectiveForce grid admitted c u force) pressure
  rw [linear_residual_work, effective_work] at account
  linarith

def effectiveStages (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (stages forces : RadauStokes.Stages grid) : RadauStokes.Stages grid :=
  fun stage => effectiveForce grid admitted c (stages stage) (forces stage)

def radauResidual (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Stokes.Velocity grid)
    (stages forces : RadauStokes.Stages grid) (pressures : RadauStokes.Pressures grid) (stage : Fin 2) : Stokes.Velocity grid :=
  fun face => RadauWork.derivative dt old stages stage face + convection grid admitted c (stages stage) face -
    Gather.gather grid admitted rate (stages stage) face +
      (FaceTable.model grid admitted c).gradient (pressures stage) face - forces stage face

def radauScaledResidual (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Stokes.Velocity grid)
    (stages forces : RadauStokes.Stages grid) (pressures : RadauStokes.Pressures grid) (stage : Fin 2) : Stokes.Velocity grid :=
  fun face => RadauWork.numerator old stages stage face + 2 * dt *
    (convection grid admitted c (stages stage) face - Gather.gather grid admitted rate (stages stage) face +
      (FaceTable.model grid admitted c).gradient (pressures stage) face - forces stage face)

def radauResidualWork (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (old : Stokes.Velocity grid)
    (stages forces : RadauStokes.Stages grid) (pressures : RadauStokes.Pressures grid) : ℝ :=
  volume / 2 * RadauWork.weighted (fun stage => ∑ face,
    stages stage face * radauScaledResidual grid admitted c rate dt old stages forces pressures stage face)

def radauDivergenceWork (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (volume dt : ℝ) (stages : RadauStokes.Stages grid) : ℝ :=
  RadauWork.weighted (fun stage => divergenceWork grid admitted c volume dt (stages stage))

theorem radau_linear_residual (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Stokes.Velocity grid)
    (stages forces : RadauStokes.Stages grid) (pressures : RadauStokes.Pressures grid) (stage : Fin 2) :
    GatherStokes.radauResidual grid admitted c rate dt old stages (effectiveStages grid admitted c stages forces) pressures stage =
      radauResidual grid admitted c rate dt old stages forces pressures stage := by
  funext face
  simp only [GatherStokes.radauResidual, effectiveStages, effectiveForce, radauResidual]
  ring

theorem radau_linear_scaled_residual (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Stokes.Velocity grid)
    (stages forces : RadauStokes.Stages grid) (pressures : RadauStokes.Pressures grid) (stage : Fin 2) :
    GatherStokes.radauScaledResidual grid admitted c rate dt old stages (effectiveStages grid admitted c stages forces) pressures stage =
      radauScaledResidual grid admitted c rate dt old stages forces pressures stage := by
  funext face
  simp only [GatherStokes.radauScaledResidual, effectiveStages, effectiveForce, radauScaledResidual]
  ring

theorem radau_linear_residual_work (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (old : Stokes.Velocity grid)
    (stages forces : RadauStokes.Stages grid) (pressures : RadauStokes.Pressures grid) :
    GatherStokes.radauResidualWork grid admitted c rate volume dt old stages (effectiveStages grid admitted c stages forces) pressures =
      radauResidualWork grid admitted c rate volume dt old stages forces pressures := by
  simp only [GatherStokes.radauResidualWork, radauResidualWork, radau_linear_scaled_residual]

theorem radau_divergence_work_eq (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (volume dt : ℝ) (stages : RadauStokes.Stages grid) :
    radauDivergenceWork grid admitted c volume dt stages =
      volume * dt * RadauWork.weighted (fun stage => ∑ face,
        stages stage face * convection grid admitted c (stages stage) face) := by
  simp only [radauDivergenceWork, divergence_work_eq, RadauWork.weighted]
  ring

theorem radau_effective_work (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (volume dt : ℝ) (stages forces : RadauStokes.Stages grid) :
    RadauStokes.externalWork grid volume dt stages (effectiveStages grid admitted c stages forces) =
      RadauStokes.externalWork grid volume dt stages forces - radauDivergenceWork grid admitted c volume dt stages := by
  rw [radau_divergence_work_eq]
  simp only [RadauStokes.externalWork, RadauWork.externalWork, effectiveStages, effectiveForce,
    mul_sub, sum_sub_distrib, RadauWork.weighted]
  ring

/-- The two physical stage pressures and original forces remain independent.
This polynomial scaled account holds for unsolved stages as well. -/
theorem radau_account (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (old : Stokes.Velocity grid)
    (stages forces : RadauStokes.Stages grid) (pressures : RadauStokes.Pressures grid) :
    RadauWork.energy volume (stages 1) - RadauWork.energy volume old + RadauWork.temporalLoss volume old stages +
      RadauStokes.interiorLoss grid admitted rate volume dt stages + RadauStokes.wallLoss grid admitted rate volume dt stages true +
      RadauStokes.wallLoss grid admitted rate volume dt stages false + radauDivergenceWork grid admitted c volume dt stages -
      RadauStokes.externalWork grid volume dt stages forces - radauResidualWork grid admitted c rate volume dt old stages forces pressures -
      RadauStokes.pressureWork grid admitted c volume dt stages pressures = 0 := by
  have account := GatherStokes.radau_account grid admitted c rate volume dt old stages
    (effectiveStages grid admitted c stages forces) pressures
  rw [radau_linear_residual_work, radau_effective_work] at account
  linarith

theorem radau_unscaled_work (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (nonzero : dt ≠ 0) (old : Stokes.Velocity grid)
    (stages forces : RadauStokes.Stages grid) (pressures : RadauStokes.Pressures grid) :
    radauResidualWork grid admitted c rate volume dt old stages forces pressures =
      volume * dt * RadauWork.weighted (fun stage => ∑ face,
        stages stage face * radauResidual grid admitted c rate dt old stages forces pressures stage face) := by
  simpa only [radau_linear_residual_work, radau_linear_residual] using
    GatherStokes.radau_unscaled_work grid admitted c rate volume dt nonzero old stages
      (effectiveStages grid admitted c stages forces) pressures

theorem divergence_work_zero (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (volume dt : ℝ) (u : Stokes.Velocity grid)
    (closed : ∀ cell, (FaceTable.model grid admitted c).divergence u cell = 0) :
    divergenceWork grid admitted c volume dt u = 0 := by
  simp only [divergenceWork, closed, zero_add, zero_div, mul_zero, sum_const_zero]

theorem pressure_work_zero (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (volume dt : ℝ) (u : Stokes.Velocity grid) (pressure : Stokes.Pressure grid)
    (closed : ∀ cell, (FaceTable.model grid admitted c).divergence u cell = 0) :
    Stokes.pressureWork grid admitted c volume dt u pressure = 0 := by
  simp only [Stokes.pressureWork, Semantics.TransientStokes.dot, closed, mul_zero, sum_const_zero]

theorem total_viscous_nonnegative (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (volume dt : ℝ) (volume_nonnegative : 0 ≤ volume) (dt_nonnegative : 0 ≤ dt)
    (u : Stokes.Velocity grid) :
    0 ≤ Stokes.interiorLoss grid admitted rate volume dt u + Stokes.wallLoss grid admitted rate volume dt u true +
      Stokes.wallLoss grid admitted rate volume dt u false := by
  have split : Stokes.interiorLoss grid admitted rate volume dt u + Stokes.wallLoss grid admitted rate volume dt u true +
      Stokes.wallLoss grid admitted rate volume dt u false = volume * dt * (Viscosity.model grid admitted rate).dissipation u := by
    simp only [Stokes.interiorLoss, Stokes.wallLoss, Viscosity.dissipation_split]
    ring
  rw [split]
  exact mul_nonneg (mul_nonneg volume_nonnegative dt_nonnegative) ((Viscosity.model grid admitted rate).dissipation_nonnegative u)

theorem solved_unforced_account (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (nonzero : dt ≠ 0)
    (old u : Stokes.Velocity grid) (pressure : Stokes.Pressure grid)
    (solved : residual grid admitted c rate dt old u 0 pressure = 0)
    (closed : ∀ cell, (FaceTable.model grid admitted c).divergence u cell = 0) :
    Stokes.energy grid volume u + Stokes.temporalLoss grid volume old u +
      Stokes.interiorLoss grid admitted rate volume dt u + Stokes.wallLoss grid admitted rate volume dt u true +
      Stokes.wallLoss grid admitted rate volume dt u false = Stokes.energy grid volume old := by
  have account := backwardEuler_account grid admitted c rate volume dt nonzero old u 0 pressure
  rw [divergence_work_zero grid admitted c volume dt u closed,
    pressure_work_zero grid admitted c volume dt u pressure closed] at account
  simp only [Stokes.externalWork, residualWork, Semantics.TransientStokes.dot,
    solved, Pi.zero_apply, mul_zero, sum_const_zero, sub_zero, add_zero] at account
  linarith

/-- Decay is conditional on exact solved original equations and exact D=0;
measured residual halving or a finite tolerance supplies neither hypothesis. -/
theorem unforced_decay (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (volume_nonnegative : 0 ≤ volume) (dt_positive : 0 < dt)
    (old u : Stokes.Velocity grid) (pressure : Stokes.Pressure grid)
    (solved : residual grid admitted c rate dt old u 0 pressure = 0)
    (closed : ∀ cell, (FaceTable.model grid admitted c).divergence u cell = 0) :
    Stokes.energy grid volume u ≤ Stokes.energy grid volume old := by
  have account := solved_unforced_account grid admitted c rate volume dt (ne_of_gt dt_positive) old u pressure solved closed
  have temporal := Stokes.temporal_nonnegative grid volume volume_nonnegative old u
  have viscous := total_viscous_nonnegative grid admitted rate volume dt volume_nonnegative (le_of_lt dt_positive) u
  linarith

theorem radau_divergence_work_zero (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (volume dt : ℝ) (stages : RadauStokes.Stages grid)
    (closed : ∀ stage cell, (FaceTable.model grid admitted c).divergence (stages stage) cell = 0) :
    radauDivergenceWork grid admitted c volume dt stages = 0 := by
  have zero (stage : Fin 2) := divergence_work_zero grid admitted c volume dt (stages stage) (closed stage)
  simp only [radauDivergenceWork, zero, RadauWork.weighted, mul_zero, add_zero]

theorem radau_total_viscous_nonnegative (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (volume dt : ℝ) (volume_nonnegative : 0 ≤ volume) (dt_nonnegative : 0 ≤ dt)
    (stages : RadauStokes.Stages grid) :
    0 ≤ RadauStokes.interiorLoss grid admitted rate volume dt stages +
      RadauStokes.wallLoss grid admitted rate volume dt stages true + RadauStokes.wallLoss grid admitted rate volume dt stages false := by
  have first := total_viscous_nonnegative grid admitted rate volume dt volume_nonnegative dt_nonnegative (stages 0)
  have second := total_viscous_nonnegative grid admitted rate volume dt volume_nonnegative dt_nonnegative (stages 1)
  simp only [RadauStokes.interiorLoss, RadauWork.interiorLoss, RadauStokes.wallLoss,
    RadauWork.weighted, Stokes.interiorLoss, Stokes.wallLoss] at *
  linarith

theorem radau_solved_unforced_account (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (old : Stokes.Velocity grid)
    (stages : RadauStokes.Stages grid) (pressures : RadauStokes.Pressures grid)
    (solved : ∀ stage face, radauScaledResidual grid admitted c rate dt old stages 0 pressures stage face = 0)
    (closed : ∀ stage cell, (FaceTable.model grid admitted c).divergence (stages stage) cell = 0) :
    RadauWork.energy volume (stages 1) + RadauWork.temporalLoss volume old stages +
      RadauStokes.interiorLoss grid admitted rate volume dt stages + RadauStokes.wallLoss grid admitted rate volume dt stages true +
      RadauStokes.wallLoss grid admitted rate volume dt stages false = RadauWork.energy volume old := by
  have account := radau_account grid admitted c rate volume dt old stages 0 pressures
  rw [radau_divergence_work_zero grid admitted c volume dt stages closed] at account
  simp only [radauResidualWork, solved, RadauStokes.externalWork, RadauWork.externalWork,
    RadauStokes.pressureWork, RadauWork.pressureWork, closed, Pi.zero_apply,
    mul_zero, sum_const_zero, RadauWork.weighted, add_zero, sub_zero] at account
  linarith

theorem radau_unforced_decay (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (volume_nonnegative : 0 ≤ volume) (dt_nonnegative : 0 ≤ dt)
    (old : Stokes.Velocity grid) (stages : RadauStokes.Stages grid) (pressures : RadauStokes.Pressures grid)
    (solved : ∀ stage face, radauScaledResidual grid admitted c rate dt old stages 0 pressures stage face = 0)
    (closed : ∀ stage cell, (FaceTable.model grid admitted c).divergence (stages stage) cell = 0) :
    RadauWork.energy volume (stages 1) ≤ RadauWork.energy volume old := by
  have account := radau_solved_unforced_account grid admitted c rate volume dt old stages pressures solved closed
  have temporal := RadauWork.temporalLoss_nonnegative volume volume_nonnegative old stages
  have viscous := radau_total_viscous_nonnegative grid admitted rate volume dt volume_nonnegative dt_nonnegative stages
  linarith

end
end Navier.Channel3.CenteredStokes
